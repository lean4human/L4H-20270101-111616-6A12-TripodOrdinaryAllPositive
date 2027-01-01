import Tripod.Stability
import Mathlib.Combinatorics.Enumerative.Partition.GenFun

open scoped BigOperators PowerSeries.WithPiTopology

noncomputable def char (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ → ℤ :=
  fun i _ => if p i then 1 else 0

noncomputable def partFactor (p : ℕ → Prop) [DecidablePred p] (i : ℕ) : PowerSeries ℤ :=
  if p (i + 1) then geom 1 (i + 1) else 1

theorem coeff_genFun_restricted (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (Nat.Partition.genFun (char p)).coeff n = ((Nat.Partition.restricted n p).card : ℤ) := by
  classical
  rw [Nat.Partition.coeff_genFun]
  have prod_char : ∀ part : Nat.Partition n,
      part.parts.toFinsupp.prod (char p) = if ∀ i ∈ part.parts, p i then 1 else 0 := by
    intro part
    unfold char
    by_cases h : ∀ i ∈ part.parts, p i
    · rw [ite_eq_left h]
      apply Finset.prod_eq_one
      intro i hi
      have : i ∈ part.parts := by simpa using hi
      simp [h i this]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hp⟩ := h
      apply Finset.prod_eq_zero (i := i)
      · simpa using hi
      · simp [hp]
  simp_rw [prod_char]
  rw [Nat.Partition.restricted, Finset.card_filter]
  simp

theorem geom_one_factor (step : ℕ) (hstep : 0 < step) :
    (1 + ∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (step * (j + 1))) = geom 1 step := by
  let := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  ext t
  rw [map_add]
  have hsummable : Summable fun j : ℕ => (PowerSeries.X : PowerSeries ℤ) ^ (step * (j + 1)) := by
    apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩)
    intro m hm
    rw [PowerSeries.order_X_pow]
    norm_cast
    have : m + 1 ≤ step * (m + 1) := Nat.le_mul_of_pos_left _ hstep
    omega
  have hsum : PowerSeries.coeff t (∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (step * (j + 1))) =
      ∑' j : ℕ, PowerSeries.coeff t ((PowerSeries.X : PowerSeries ℤ) ^ (step * (j + 1))) := by
    exact hsummable.map_tsum (PowerSeries.coeff t) (PowerSeries.WithPiTopology.continuous_coeff ℤ t)
  rw [hsum]
  simp only [PowerSeries.coeff_X_pow]
  by_cases ht : t = 0
  · subst ht
    have hz : (∑' j : ℕ, if (0:ℕ) = step * (j + 1) then (1:ℤ) else 0) = 0 := by
      have : (fun j : ℕ => if (0:ℕ) = step * (j + 1) then (1:ℤ) else 0) = fun _ => 0 := by
        funext j
        have hne : step * (j + 1) ≠ 0 := Nat.mul_ne_zero hstep.ne' (Nat.succ_ne_zero j)
        simp [Ne.symm hne]
      rw [this]
      simp
    rw [hz, add_zero]
    simp [geom, PowerSeries.coeff_one]
  · have hone : PowerSeries.coeff t (1 : PowerSeries ℤ) = 0 := by
      simp [PowerSeries.coeff_one, ht]
    rw [hone, zero_add]
    by_cases hd : step ∣ t
    · have hpos : 0 < t / step := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hd) hstep
      have ht_eq : t = step * ((t / step - 1) + 1) := by
        have : (t / step - 1) + 1 = t / step := Nat.sub_add_cancel hpos
        rw [this, Nat.mul_div_cancel' hd]
      have hsingle :
          (∑' j : ℕ, if t = step * (j + 1) then (1 : ℤ) else 0) =
            (if t = step * ((t / step - 1) + 1) then (1 : ℤ) else 0) := by
        refine tsum_eq_single (t / step - 1) ?_
        intro j hj
        have hne : t ≠ step * (j + 1) := by
          intro he
          apply hj
          have : t / step = j + 1 := by
            rw [he, Nat.mul_div_cancel_left _ hstep]
          omega
        simp [hne]
      rw [hsingle]
      have hcoeff : PowerSeries.coeff t (geom 1 step) = 1 := by simp [geom, hd]
      rw [hcoeff, ← ht_eq]
      simp
    · have hnone : ∀ j, t ≠ step * (j + 1) := by
        intro j he
        apply hd
        exact ⟨j + 1, he⟩
      have hcoeff : PowerSeries.coeff t (geom 1 step) = 0 := by simp [geom, hd]
      rw [hcoeff]
      have : (fun j : ℕ => if t = step * (j + 1) then (1:ℤ) else 0) = fun _ => 0 := by
        funext j
        simp [hnone j]
      rw [this]
      simp

theorem factor_eq (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    (1 + ∑' j : ℕ, char p (i + 1) (j + 1) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
      partFactor p i := by
  let := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  unfold partFactor
  by_cases hp : p (i + 1)
  · rw [ite_eq_left hp]
    have hfun : (fun j : ℕ => char p (i + 1) (j + 1) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
        fun j => (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)) := by
      funext j
      simp [char, hp]
    rw [hfun]
    exact geom_one_factor (i + 1) (Nat.succ_pos i)
  · rw [ite_eq_right hp]
    have hfun : (fun j : ℕ => char p (i + 1) (j + 1) • (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))) =
        fun _ => 0 := by
      funext j
      simp [char, hp]
    rw [hfun]
    simp

theorem coeff_partFactor_eq_one (p : ℕ → Prop) [DecidablePred p] (i t : ℕ)
    (ht : t ≤ i) :
    PowerSeries.coeff t (partFactor p i) = PowerSeries.coeff t (1 : PowerSeries ℤ) := by
  unfold partFactor
  by_cases hp : p (i + 1)
  · rw [ite_eq_left hp, geom_coeff]
    by_cases ht0 : t = 0
    · subst ht0
      simp [PowerSeries.coeff_one]
    · have hnd : ¬ (i + 1) ∣ t := by
        intro hd
        have : i + 1 ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
        omega
      simp [hnd, PowerSeries.coeff_one, ht0]
  · rw [ite_eq_right hp]

theorem coeff_prod_partFactor_stable (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    ∀ K, d + 1 ≤ K →
      PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor p i) =
        PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor p i) := by
  intro K hK
  have hsplit :
      ∏ i ∈ Finset.range K, partFactor p i =
        (∏ i ∈ Finset.range (d + 1), partFactor p i) *
          ∏ i ∈ Finset.Ico (d + 1) K, partFactor p i := by
    rw [← Finset.prod_union]
    · congr 1
      ext i
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    · refine Finset.disjoint_left.2 ?_
      intro i hi1 hi2
      simp [Finset.mem_range] at hi1
      simp [Finset.mem_Ico] at hi2
      omega
  rw [hsplit]
  apply coeff_mul_eq_of_right_eq_one
  intro u hu
  -- product of later factors is 1 through degree d
  have hprod : ∀ s : Finset ℕ, (∀ i ∈ s, d ≤ i) →
      ∀ u ≤ d, PowerSeries.coeff u (∏ i ∈ s, partFactor p i) =
        PowerSeries.coeff u (1 : PowerSeries ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ u hu
      simp
    | insert a s ha ih =>
      intro hs u hu
      rw [Finset.prod_insert ha]
      have ha' : d ≤ a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, d ≤ i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
      have := coeff_mul_congr (partFactor p a) (1 : PowerSeries ℤ)
        (∏ i ∈ s, partFactor p i) (1 : PowerSeries ℤ) d
        (fun t ht => coeff_partFactor_eq_one p a t (ht.trans ha'))
        (ih hs') u hu
      simpa using this
  exact hprod (Finset.Ico (d + 1) K) (by
    intro i hi
    simp [Finset.mem_Ico] at hi
    omega) u (hu.trans le_rfl)

theorem coeff_genFun_eq_partial (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    (Nat.Partition.genFun (char p)).coeff d =
      PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor p i) := by
  let := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  have hprod : HasProd (partFactor p) (Nat.Partition.genFun (char p)) := by
    have h := Nat.Partition.hasProd_genFun (char p)
    convert h using 1
    funext i
    exact (factor_eq p i).symm
  have hmul : Multipliable (partFactor p) := hprod.multipliable
  have htend := hmul.tendsto_prod_tprod_nat
  have htprod : ∏' i : ℕ, partFactor p i = Nat.Partition.genFun (char p) := hprod.tprod_eq
  have hcoeff : Filter.Tendsto
      (fun K => PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor p i))
      Filter.atTop
      (nhds (PowerSeries.coeff d (Nat.Partition.genFun (char p)))) := by
    rw [← htprod]
    exact ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) d).tendsto _).comp htend
  have hevent : ∀ᶠ K in Filter.atTop,
      PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor p i) =
        PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor p i) := by
    refine Filter.eventually_atTop.2 ⟨d + 1, ?_⟩
    intro K hK
    exact coeff_prod_partFactor_stable p d K hK
  have hconst : Filter.Tendsto
      (fun K => PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor p i))
      Filter.atTop
      (nhds (PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor p i))) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hcoeff hconst

theorem coeff_partial_eq_restricted (p : ℕ → Prop) [DecidablePred p] (d : ℕ) :
    PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor p i) =
      ((Nat.Partition.restricted d p).card : ℤ) := by
  rw [← coeff_genFun_eq_partial, coeff_genFun_restricted]

theorem partFactor_le (m i : ℕ) :
    partFactor (fun k => k ≤ m) i = if i < m then geom 1 (i + 1) else 1 := by
  unfold partFactor
  by_cases h : i < m
  · have : i + 1 ≤ m := by omega
    simp [h, this]
  · have : ¬ i + 1 ≤ m := by omega
    simp [h, this]

theorem coeff_side_prod_eq_restricted (m d : ℕ) :
    PowerSeries.coeff d (∏ j ∈ Finset.range m, geom 1 (j + 1)) =
      ((Nat.Partition.restricted d (fun k => k ≤ m)).card : ℤ) := by
  rw [← coeff_partial_eq_restricted (fun k => k ≤ m) d]
  let K := max (d + 1) m
  have hK1 : d + 1 ≤ K := le_max_left _ _
  have hKm : m ≤ K := le_max_right _ _
  have hleft :
      PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor (fun k => k ≤ m) i) =
        PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor (fun k => k ≤ m) i) :=
    coeff_prod_partFactor_stable (fun k => k ≤ m) d K hK1
  rw [← hleft]
  have hprod :
      ∏ i ∈ Finset.range K, partFactor (fun k => k ≤ m) i =
        ∏ j ∈ Finset.range m, geom 1 (j + 1) := by
    have hsplit :
        ∏ i ∈ Finset.range K, partFactor (fun k => k ≤ m) i =
          (∏ i ∈ Finset.range m, partFactor (fun k => k ≤ m) i) *
            ∏ i ∈ Finset.Ico m K, partFactor (fun k => k ≤ m) i := by
      rw [← Finset.prod_union]
      · congr 1
        ext i
        simp [Finset.mem_range, Finset.mem_Ico]
        omega
      · refine Finset.disjoint_left.2 ?_
        intro i hi1 hi2
        simp [Finset.mem_range] at hi1
        simp [Finset.mem_Ico] at hi2
        omega
    rw [hsplit]
    have h1 : ∏ i ∈ Finset.range m, partFactor (fun k => k ≤ m) i =
        ∏ j ∈ Finset.range m, geom 1 (j + 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have : i < m := Finset.mem_range.mp hi
      simp [partFactor_le, this]
    have h2 : ∏ i ∈ Finset.Ico m K, partFactor (fun k => k ≤ m) i = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have : ¬ i < m := by
        simp [Finset.mem_Ico] at hi
        omega
      simp [partFactor_le, this]
    rw [h1, h2, mul_one]
  rw [hprod]

theorem partFactor_gt (b i : ℕ) :
    partFactor (fun k => b < k) i = if b ≤ i then geom 1 (i + 1) else 1 := by
  unfold partFactor
  by_cases h : b ≤ i
  · have : b < i + 1 := by omega
    simp [h, this]
  · have : ¬ b < i + 1 := by omega
    simp [h, this]

theorem coeff_tower_prod_eq_restricted (b d : ℕ) :
    PowerSeries.coeff d (∏ j ∈ Finset.range (d + 1), geom 1 (b + j + 1)) =
      ((Nat.Partition.restricted d (fun k => b < k)).card : ℤ) := by
  rw [← coeff_partial_eq_restricted (fun k => b < k) d]
  let K := d + 1 + b
  have hK : d + 1 ≤ K := by omega
  have hstab :
      PowerSeries.coeff d (∏ i ∈ Finset.range K, partFactor (fun k => b < k) i) =
        PowerSeries.coeff d (∏ i ∈ Finset.range (d + 1), partFactor (fun k => b < k) i) :=
    coeff_prod_partFactor_stable (fun k => b < k) d K hK
  rw [← hstab]
  have hsplit :
      ∏ i ∈ Finset.range K, partFactor (fun k => b < k) i =
        (∏ i ∈ Finset.range b, partFactor (fun k => b < k) i) *
          ∏ i ∈ Finset.Ico b K, partFactor (fun k => b < k) i := by
    rw [← Finset.prod_union]
    · congr 1
      ext i
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    · refine Finset.disjoint_left.2 ?_
      intro i hi1 hi2
      simp [Finset.mem_range] at hi1
      simp [Finset.mem_Ico] at hi2
      omega
  rw [hsplit]
  have h1 : ∏ i ∈ Finset.range b, partFactor (fun k => b < k) i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have : ¬ b ≤ i := by
      simp [Finset.mem_range] at hi
      omega
    simp [partFactor_gt, this]
  have h2 : ∏ i ∈ Finset.Ico b K, partFactor (fun k => b < k) i =
      ∏ j ∈ Finset.range (d + 1), geom 1 (b + j + 1) := by
    have hcard : K - b = d + 1 := by omega
    -- reindex i = b + j
    refine Finset.prod_bij (fun i _ => i - b) ?_ ?_ ?_ ?_
    · intro i hi
      simp [Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi j hj hij
      simp [Finset.mem_Ico] at hi hj
      omega
    · intro j hj
      refine ⟨b + j, ?_, ?_⟩
      · simp [Finset.mem_range] at hj
        simp [Finset.mem_Ico]
        omega
      · omega
    · intro i hi
      have hb : b ≤ i := by
        simp [Finset.mem_Ico] at hi
        omega
      simp [partFactor_gt, hb]
  rw [h1, h2, one_mul]

def largestPart {n : ℕ} (p : Nat.Partition n) : ℕ := p.parts.toFinset.sup id

theorem largestPart_le_iff {n : ℕ} (p : Nat.Partition n) (m : ℕ) :
    largestPart p ≤ m ↔ ∀ k ∈ p.parts, k ≤ m := by
  constructor
  · intro h k hk
    have : k ≤ largestPart p := Finset.le_sup (f := id) (by simpa using hk)
    exact this.trans h
  · intro h
    apply Finset.sup_le
    intro k hk
    exact h k (by simpa using hk)

theorem mem_of_largestPart {n m : ℕ} (p : Nat.Partition n) (hm : 1 ≤ m)
    (h : largestPart p = m) : m ∈ p.parts := by
  have hne : p.parts.toFinset.Nonempty := by
    by_contra hempty
    have : largestPart p = 0 := by
      simp [largestPart, Finset.not_nonempty_iff_eq_empty.mp hempty]
    omega
  obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup p.parts.toFinset hne id
  have : k = m := by
    simpa [largestPart] using hsup.symm.trans h
  subst this
  simpa using hk

theorem largest_exact_iff {n m : ℕ} (p : Nat.Partition n) (hm : 1 ≤ m) :
    largestPart p = m ↔ m ∈ p.parts ∧ ∀ k ∈ p.parts, k ≤ m := by
  constructor
  · intro h
    exact ⟨mem_of_largestPart p hm h, (largestPart_le_iff p m).mp (le_of_eq h)⟩
  · intro h
    apply le_antisymm
    · exact (largestPart_le_iff p m).mpr h.2
    · exact Finset.le_sup (f := id) (by simpa using h.1)

theorem card_largest_eq (m n : ℕ) (hm : 1 ≤ m) :
    ((Finset.univ.filter fun p : Nat.Partition n => largestPart p = m).card : ℤ) =
      if m ≤ n then ((Nat.Partition.restricted (n - m) (fun k => k ≤ m)).card : ℤ) else 0 := by
  classical
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn]
    let e := Nat.Partition.partitionWithPartEquiv (n := n) (a := m) hm hmn
    have mem_add (q : Nat.Partition (n - m)) : m ∈ (e.symm q).1.parts := (e.symm q).2
    let left := {p : Nat.Partition n // largestPart p = m}
    let right := {q : Nat.Partition (n - m) // ∀ k ∈ q.parts, k ≤ m}
    let f : left ≃ right :=
      { toFun := fun p =>
          ⟨e (Subtype.mk p.1 ((largest_exact_iff p.1 hm).mp p.2).1), by
            intro k hk
            have hall := ((largest_exact_iff p.1 hm).mp p.2).2
            have hk' : k ∈ p.1.parts :=
              Multiset.mem_of_mem_erase (by simpa [e] using hk)
            exact hall k hk'⟩
        invFun := fun q =>
          ⟨(e.symm q.1).1, by
            apply (largest_exact_iff _ hm).mpr
            constructor
            · exact (e.symm q.1).2
            · intro k hk
              by_cases hkm : k = m
              · omega
              · have hparts : (e.symm q.1).1.parts = m ::ₘ q.1.parts := by simp [e]
                rw [hparts] at hk
                have : k ∈ q.1.parts := by simpa [hkm] using hk
                exact q.2 k this⟩
        left_inv := by
          intro p
          apply Subtype.ext
          have hmem : m ∈ p.1.parts := ((largest_exact_iff p.1 hm).mp p.2).1
          have : e.symm (e (Subtype.mk p.1 hmem)) = Subtype.mk p.1 hmem := e.symm_apply_apply _
          exact congrArg (fun z : {q : Nat.Partition n // m ∈ q.parts} => z.1) this
        right_inv := by
          intro q
          apply Subtype.ext
          exact e.apply_symm_apply q.1 }
    have hcard : Fintype.card left = Fintype.card right := Fintype.card_congr f
    have hleft : Fintype.card left =
        (Finset.univ.filter fun p : Nat.Partition n => largestPart p = m).card := by
      simp [left, Fintype.card_subtype]
    have hright : Fintype.card right =
        (Nat.Partition.restricted (n - m) (fun k => k ≤ m)).card := by
      simp [right, Fintype.card_subtype, Nat.Partition.restricted]
    rw [← hleft, hcard, hright]
  · rw [ite_eq_right hmn]
    have : (Finset.univ.filter fun p : Nat.Partition n => largestPart p = m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p hp hlarge
      have hmem := mem_of_largestPart p hm hlarge
      have := Nat.Partition.le_of_mem_parts hmem
      omega
    simp [this]

theorem largestPart_eq_zero_iff {n : ℕ} (p : Nat.Partition n) :
    largestPart p = 0 ↔ n = 0 := by
  constructor
  · intro h
    have hall : ∀ k ∈ p.parts, k ≤ 0 := (largestPart_le_iff p 0).mp (le_of_eq h)
    have : p.parts = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro k hk
      have := p.parts_pos hk
      have := hall k hk
      omega
    have hs := p.parts_sum
    simpa [this] using hs.symm
  · intro hn
    subst hn
    have : p.parts = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro k hk
      have := Nat.Partition.le_of_mem_parts hk
      have := p.parts_pos hk
      omega
    simp [largestPart, this]

theorem coeff_side_eq_largest (m d : ℕ) :
    PowerSeries.coeff d
      ((PowerSeries.X : PowerSeries ℤ) ^ m * ∏ j ∈ Finset.range m, geom 1 (j + 1)) =
      ((Finset.univ.filter fun p : Nat.Partition d => largestPart p = m).card : ℤ) := by
  classical
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.prod_empty]
    by_cases hd : d = 0
    · subst hd
      have hset : (Finset.univ.filter fun p : Nat.Partition 0 => largestPart p = 0) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro p hp
        exact (largestPart_eq_zero_iff p).mpr rfl
      rw [hset]
      simp [PowerSeries.coeff_one]
    · have hset : (Finset.univ.filter fun p : Nat.Partition d => largestPart p = 0) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro p hp h
        exact hd ((largestPart_eq_zero_iff p).mp h)
      rw [hset]
      simp [PowerSeries.coeff_one, hd]
  · have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm)
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hmd : m ≤ d
    · rw [ite_eq_left hmd, coeff_side_prod_eq_restricted, card_largest_eq m d hm1, ite_eq_left hmd]
    · rw [ite_eq_right hmd, card_largest_eq m d hm1, ite_eq_right hmd]

theorem coeff_mul_eq_sum_antidiagonal (A B : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (A * B) =
      ∑ k ∈ Finset.range (d + 1), PowerSeries.coeff k A * PowerSeries.coeff (d - k) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j B)]

theorem sum_partitions_by_largest (n : ℕ) (f : ℕ → ℤ) :
    ∑ p : Nat.Partition n, f (largestPart p) =
      ∑ m ∈ Finset.range (n + 1),
        ((Finset.univ.filter fun p : Nat.Partition n => largestPart p = m).card : ℤ) * f m := by
  classical
  have hmap : ∀ p : Nat.Partition n, largestPart p ∈ Finset.range (n + 1) := by
    intro p
    simp only [Finset.mem_range]
    have : largestPart p ≤ n := by
      apply (largestPart_le_iff p n).mpr
      intro k hk
      exact Nat.Partition.le_of_mem_parts hk
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (fun p _ => hmap p) (fun p => f (largestPart p))]
  apply Finset.sum_congr rfl
  intro m hm
  have : ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => largestPart p = m), f (largestPart p) =
      ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => largestPart p = m), f m := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [this, Finset.sum_const]
  simp

theorem ordinaryCount_eq_sum (d : ℕ) :
    (tripodOrdinaryCount d : ℤ) =
      ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
        if leftSize + rightSize ≤ d then
          ∑ left : Nat.Partition leftSize, ∑ right : Nat.Partition rightSize,
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part =>
              largestPart left + largestPart right < part).card : ℤ)
        else 0 := by
  classical
  unfold tripodOrdinaryCount
  simp only [largestPart]
  push_cast
  rfl

theorem ordinaryCount_grouped (d : ℕ) :
    (tripodOrdinaryCount d : ℤ) =
      ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
        if leftSize + rightSize ≤ d then
          ∑ m ∈ Finset.range (leftSize + 1), ∑ n ∈ Finset.range (rightSize + 1),
            ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
            ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ)
        else 0 := by
  rw [ordinaryCount_eq_sum]
  apply Finset.sum_congr rfl
  intro leftSize hl
  apply Finset.sum_congr rfl
  intro rightSize hr
  by_cases hsum : leftSize + rightSize ≤ d
  · rw [ite_eq_left hsum, ite_eq_left hsum]
    have hinner : ∀ left : Nat.Partition leftSize,
        ∑ right : Nat.Partition rightSize,
          ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part =>
            largestPart left + largestPart right < part).card : ℤ) =
        ∑ n ∈ Finset.range (rightSize + 1),
          ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part =>
              largestPart left + n < part).card : ℤ) := by
      intro left
      exact sum_partitions_by_largest rightSize
        (fun n => ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part =>
          largestPart left + n < part).card : ℤ))
    simp_rw [hinner]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hleft := sum_partitions_by_largest leftSize
      (fun m => ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
        ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ))
    -- the sum over left of cardRight * restricted
    have hrew :
        ∑ left : Nat.Partition leftSize,
          ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part =>
              largestPart left + n < part).card : ℤ) =
        ∑ left : Nat.Partition leftSize,
          (fun m => ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ))
            (largestPart left) := rfl
    rw [hrew, hleft]
    apply Finset.sum_congr rfl
    intro m hm
    ring
  · rw [ite_eq_right hsum, ite_eq_right hsum]

noncomputable def sideSeries (m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ m * ∏ j ∈ Finset.range m, geom 1 (j + 1)

noncomputable def towerSeries (b d : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range (d + 1), geom 1 (b + j + 1)

theorem coeff_sideSeries (m d : ℕ) :
    PowerSeries.coeff d (sideSeries m) =
      ((Finset.univ.filter fun p : Nat.Partition d => largestPart p = m).card : ℤ) :=
  coeff_side_eq_largest m d

theorem coeff_towerSeries (b d t : ℕ) (ht : t ≤ d) :
    PowerSeries.coeff t (towerSeries b d) =
      ((Nat.Partition.restricted t (fun k => b < k)).card : ℤ) := by
  -- finite tower product length d+1 agrees with coefficient t ≤ d
  have hstab := coeff_tower_prod_eq_restricted b t
  -- hstab uses product range (t+1)
  rw [← hstab]
  -- compare products range (d+1) and (t+1)
  let K := d + 1
  have hKt : t + 1 ≤ K := by omega
  have hsplit :
      ∏ j ∈ Finset.range K, geom 1 (b + j + 1) =
        (∏ j ∈ Finset.range (t + 1), geom 1 (b + j + 1)) *
          ∏ j ∈ Finset.Ico (t + 1) K, geom 1 (b + j + 1) := by
    rw [← Finset.prod_union]
    · congr 1
      ext j
      simp [Finset.mem_range, Finset.mem_Ico]
      omega
    · refine Finset.disjoint_left.2 ?_
      intro j hj1 hj2
      simp [Finset.mem_range] at hj1
      simp [Finset.mem_Ico] at hj2
      omega
  unfold towerSeries
  change PowerSeries.coeff t (∏ j ∈ Finset.range (d + 1), geom 1 (b + j + 1)) = _
  rw [hsplit]
  apply coeff_mul_eq_of_right_eq_one
  intro u hu
  have hprod : ∀ s : Finset ℕ, (∀ j ∈ s, t ≤ j) →
      ∀ u ≤ t, PowerSeries.coeff u (∏ j ∈ s, geom 1 (b + j + 1)) =
        PowerSeries.coeff u (1 : PowerSeries ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ u hu
      simp
    | insert a s ha ih =>
      intro hs u hu
      rw [Finset.prod_insert ha]
      have ha' : t ≤ a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ j ∈ s, t ≤ j := fun j hj => hs j (Finset.mem_insert_of_mem hj)
      have hfac : ∀ v ≤ t, PowerSeries.coeff v (geom 1 (b + a + 1)) =
          PowerSeries.coeff v (1 : PowerSeries ℤ) := by
        intro v hv
        rw [geom_coeff]
        by_cases hv0 : v = 0
        · subst hv0
          simp [PowerSeries.coeff_one]
        · have hnd : ¬ (b + a + 1) ∣ v := by
            intro hdvd
            have : b + a + 1 ≤ v := Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hdvd
            omega
          simp [hnd, PowerSeries.coeff_one, hv0]
      have := coeff_mul_congr (geom 1 (b + a + 1)) (1 : PowerSeries ℤ)
        (∏ j ∈ s, geom 1 (b + j + 1)) (1 : PowerSeries ℤ) t hfac (ih hs') u hu
      simpa using this
  exact hprod (Finset.Ico (t + 1) K) (by
    intro j hj
    simp [Finset.mem_Ico] at hj
    omega) u hu

theorem coeff_triple (m n d : ℕ) :
    PowerSeries.coeff d (sideSeries m * sideSeries n * towerSeries (m + n) d) =
      ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
        if leftSize + rightSize ≤ d then
          PowerSeries.coeff leftSize (sideSeries m) *
            PowerSeries.coeff rightSize (sideSeries n) *
            PowerSeries.coeff (d - (leftSize + rightSize)) (towerSeries (m + n) d)
        else 0 := by
  rw [mul_assoc, coeff_mul_eq_sum_antidiagonal]
  apply Finset.sum_congr rfl
  intro leftSize hl
  have hleft : leftSize ≤ d := by
    simp [Finset.mem_range] at hl
    omega
  rw [coeff_mul_eq_sum_antidiagonal]
  rw [Finset.mul_sum]
  -- extend inner sum to range (d+1)
  have hsub : Finset.range (d - leftSize + 1) ⊆ Finset.range (d + 1) := by
    intro x hx
    simp [Finset.mem_range] at hx ⊢
    omega
  have hext :
      ∑ rightSize ∈ Finset.range (d - leftSize + 1),
        PowerSeries.coeff leftSize (sideSeries m) *
          (PowerSeries.coeff rightSize (sideSeries n) *
            PowerSeries.coeff (d - leftSize - rightSize) (towerSeries (m + n) d)) =
      ∑ rightSize ∈ Finset.range (d + 1),
        if leftSize + rightSize ≤ d then
          PowerSeries.coeff leftSize (sideSeries m) *
            PowerSeries.coeff rightSize (sideSeries n) *
            PowerSeries.coeff (d - (leftSize + rightSize)) (towerSeries (m + n) d)
        else 0 := by
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro rightSize hr
      have : leftSize + rightSize ≤ d := by
        simp [Finset.mem_range] at hr
        omega
      rw [ite_eq_left this]
      have : d - leftSize - rightSize = d - (leftSize + rightSize) := by omega
      rw [this]
      ring
    · intro rightSize hr hnot
      have : ¬ leftSize + rightSize ≤ d := by
        simp [Finset.mem_range] at hr hnot
        omega
      rw [ite_eq_right this]
  rw [← hext]

theorem coeff_summand_eq_triple (m n d : ℕ) :
    PowerSeries.coeff d (tripodSourceSummand 1 1 1 1 1 1 (m, n)) =
      PowerSeries.coeff d (sideSeries m * sideSeries n * towerSeries (m + n) d) := by
  have h := coeff_summand_eq_trunc 1 1 1 (by omega) 1 1 1 m n d d le_rfl
  rw [h]
  unfold sideSeries towerSeries
  congr 1
  simp [pow_add, mul_assoc, mul_left_comm, mul_comm, geom, tripodGeometric]


theorem source_coeff_eq_sum_triples (d : ℕ) :
    PowerSeries.coeff d (tripodSourceSeries 1 1 1 1 1 1) =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
          if leftSize + rightSize ≤ d then
            PowerSeries.coeff leftSize (sideSeries m) *
              PowerSeries.coeff rightSize (sideSeries n) *
              PowerSeries.coeff (d - (leftSize + rightSize)) (towerSeries (m + n) d)
          else 0 := by
  rw [coeff_source_eq_sum 1 1 1 (by omega) (by omega) 1 1 1 d]
  rw [← Finset.sum_product']
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_summand_eq_triple, coeff_triple]

theorem card_largest_zero_of_lt {size m : ℕ} (h : size < m) :
    (Finset.univ.filter fun p : Nat.Partition size => largestPart p = m) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro p hp heq
  have : largestPart p ≤ size := (largestPart_le_iff p size).mpr
    (fun k hk => Nat.Partition.le_of_mem_parts hk)
  omega

theorem sum_largest_extend_left (d leftSize rightSize n : ℕ) (hleft : leftSize ≤ d) :
    ∑ m ∈ Finset.range (leftSize + 1),
      ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
      ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
      ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) =
    ∑ m ∈ Finset.range (d + 1),
      ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
      ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
      ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) := by
  refine Finset.sum_subset ?_ ?_
  · intro m hm
    simp [Finset.mem_range] at hm ⊢
    omega
  · intro m hm hnot
    have : leftSize < m := by
      simp [Finset.mem_range] at hm hnot
      omega
    simp [card_largest_zero_of_lt this]

theorem sum_largest_extend_right (d leftSize rightSize m : ℕ) (hright : rightSize ≤ d) :
    ∑ n ∈ Finset.range (rightSize + 1),
      ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
      ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
      ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) =
    ∑ n ∈ Finset.range (d + 1),
      ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
      ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
      ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) := by
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    simp [Finset.mem_range] at hn ⊢
    omega
  · intro n hn hnot
    have : rightSize < n := by
      simp [Finset.mem_range] at hn hnot
      omega
    simp [card_largest_zero_of_lt this]

theorem grouped_extended (d : ℕ) :
    (tripodOrdinaryCount d : ℤ) =
      ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
          if leftSize + rightSize ≤ d then
            ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
            ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
            ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ)
          else 0 := by
  rw [ordinaryCount_grouped]
  apply Finset.sum_congr rfl
  intro leftSize hl
  apply Finset.sum_congr rfl
  intro rightSize hr
  have hleft : leftSize ≤ d := by simp [Finset.mem_range] at hl; omega
  have hright : rightSize ≤ d := by simp [Finset.mem_range] at hr; omega
  by_cases hsum : leftSize + rightSize ≤ d
  · rw [ite_eq_left hsum]
    simp_rw [ite_eq_left hsum]
    have hstep :
        ∑ m ∈ Finset.range (leftSize + 1), ∑ n ∈ Finset.range (rightSize + 1),
          ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
          ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
          ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) =
        ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (rightSize + 1),
          ((Finset.univ.filter fun p : Nat.Partition leftSize => largestPart p = m).card : ℤ) *
          ((Finset.univ.filter fun q : Nat.Partition rightSize => largestPart q = n).card : ℤ) *
          ((Nat.Partition.restricted (d - (leftSize + rightSize)) fun part => m + n < part).card : ℤ) := by
      refine Finset.sum_subset ?_ ?_
      · intro m hm
        simp [Finset.mem_range] at hm ⊢
        omega
      · intro m hm hnot
        have hlt : leftSize < m := by
          simp [Finset.mem_range] at hm hnot
          omega
        simp [card_largest_zero_of_lt hlt]
    rw [hstep]
    apply Finset.sum_congr rfl
    intro m hm
    exact sum_largest_extend_right d leftSize rightSize m hright
  · rw [ite_eq_right hsum]
    simp [hsum]

theorem sum_reorder_four {α : Type*} [AddCommMonoid α]
    (A B C D : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → α) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d
        = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, f a b c d := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, f a b c d := by
          rw [Finset.sum_comm]
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, f a b c d := by
          apply Finset.sum_congr rfl
          intro c hc
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.sum_comm]

theorem ordinaryCount_eq_source (d : ℕ) :
    PowerSeries.coeff d (tripodSourceSeries 1 1 1 1 1 1) = (tripodOrdinaryCount d : ℤ) := by
  rw [source_coeff_eq_sum_triples, grouped_extended]
  rw [sum_reorder_four]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro leftSize hl
  apply Finset.sum_congr rfl
  intro rightSize hr
  split_ifs with hsum
  · rw [coeff_sideSeries, coeff_sideSeries, coeff_towerSeries]
    omega
  · rfl
