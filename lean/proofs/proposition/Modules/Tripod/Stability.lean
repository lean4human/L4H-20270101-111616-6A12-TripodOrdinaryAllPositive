import Target
import Mathlib

open scoped BigOperators PowerSeries.WithPiTopology

/-- In degree t the inverse of 1 - sign * X^step contributes sign^(t/step)
exactly when step divides t. All steps used below are positive. -/
noncomputable def tripodGeometric (sign : ℤ) (step : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0



/-- Truncate the formal series past the requested degree. -/
noncomputable def tripodTrunc (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (degree : ℕ) : PowerSeries ℤ :=
  ∑ m ∈ Finset.range (degree + 1), ∑ n ∈ Finset.range (degree + 1),
    (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * n) *
    (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
    (∏ j ∈ Finset.range n, tripodGeometric b (base * (j + 1))) *
    (∏ j ∈ Finset.range (degree + 1), tripodGeometric c (base * (m + n + j) + 1))

noncomputable def srcInv (sign : ℤ) (exponent : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C sign * PowerSeries.X ^ exponent) 1

noncomputable def geom (sign : ℤ) (step : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0

theorem geom_coeff (sign : ℤ) (step t : ℕ) :
    PowerSeries.coeff t (geom sign step) =
      if step ∣ t then sign ^ (t / step) else 0 := by
  simp [geom]

theorem geom_coeff_zero (sign : ℤ) (step : ℕ) :
    PowerSeries.coeff 0 (geom sign step) = 1 := by
  simp [geom]

theorem geom_mul (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    geom sign step * (1 - PowerSeries.C sign * PowerSeries.X ^ step) = 1 := by
  ext t
  rw [mul_sub, mul_one, map_sub]
  by_cases ht : t < step
  · have hzero : PowerSeries.coeff t
        (geom sign step * (PowerSeries.C sign * PowerSeries.X ^ step)) = 0 := by
      rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
      simp [not_le.mpr ht]
    rw [hzero, sub_zero, geom_coeff]
    by_cases ht0 : t = 0
    · subst ht0
      simp [PowerSeries.coeff_one]
    · have hnd : ¬ step ∣ t := by
        intro hd
        have : step ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
        omega
      simp [hnd, PowerSeries.coeff_one, ht0]
  · have hle : step ≤ t := le_of_not_gt ht
    have hshift : PowerSeries.coeff t
        (geom sign step * (PowerSeries.C sign * PowerSeries.X ^ step)) =
        sign * PowerSeries.coeff (t - step) (geom sign step) := by
      rw [← mul_assoc, PowerSeries.coeff_mul_X_pow', ite_eq_left hle, PowerSeries.coeff_mul_C]
      ring
    rw [hshift, geom_coeff, geom_coeff]
    have hdiv : step ∣ t ↔ step ∣ (t - step) := by
      constructor
      · intro hd
        exact Nat.dvd_sub hd (dvd_refl step)
      · intro hd
        have := Nat.dvd_add hd (dvd_refl step)
        rwa [Nat.sub_add_cancel hle] at this
    by_cases hd : step ∣ t
    · have hd' : step ∣ (t - step) := hdiv.mp hd
      simp [hd, hd']
      have hpos : 0 < t / step := Nat.div_pos hle hstep
      have hsub : (t - step) / step = t / step - 1 := by
        have htmul : step * (t / step) = t := Nat.mul_div_cancel' hd
        have hk : 1 ≤ t / step := Nat.succ_le_of_lt hpos
        have : t - step = step * (t / step - 1) := by
          have h1 : step * (t / step - 1) + step = step * (t / step) := by
            have hs : (t / step - 1).succ = t / step := Nat.succ_pred_eq_of_pos hpos
            calc
              step * (t / step - 1) + step = step * ((t / step - 1) + 1) := by ring
              _ = step * (t / step - 1).succ := by rw [Nat.succ_eq_add_one]
              _ = step * (t / step) := by rw [hs]
          omega
        rw [this, Nat.mul_div_cancel_left _ hstep]
      rw [hsub]
      have : sign ^ (t / step) = sign * sign ^ (t / step - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)]
        rw [pow_succ, mul_comm]
      rw [this]
      simp [PowerSeries.coeff_one]
      omega
    · have hd' : ¬ step ∣ (t - step) := mt hdiv.mpr hd
      simp [hd, hd', PowerSeries.coeff_one]
      omega

theorem constantCoeff_one_sub_C_mul_X_pow (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    PowerSeries.constantCoeff (1 - PowerSeries.C sign * PowerSeries.X ^ step) = 1 := by
  rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C]
  have : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ step) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_X_pow]
    simp [Ne.symm hstep.ne']
  rw [this, mul_zero, sub_zero]

theorem srcInv_eq_geometric (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    srcInv sign step = geom sign step := by
  have hconst := constantCoeff_one_sub_C_mul_X_pow sign step hstep
  have hinv := PowerSeries.invOfUnit_mul
    (1 - PowerSeries.C sign * PowerSeries.X ^ step) 1 hconst
  have hgeo := geom_mul sign step hstep
  have h1 : srcInv sign step *
      (1 - PowerSeries.C sign * PowerSeries.X ^ step) = 1 := hinv
  calc
    srcInv sign step
        = srcInv sign step * 1 := by rw [mul_one]
    _ = srcInv sign step *
        (geom sign step * (1 - PowerSeries.C sign * PowerSeries.X ^ step)) := by
          rw [hgeo]
    _ = (srcInv sign step *
        (1 - PowerSeries.C sign * PowerSeries.X ^ step)) * geom sign step := by
          ring
    _ = geom sign step := by rw [h1, one_mul]

theorem coeff_prod_congr {ι : Type*} (s : Finset ι)
    (f g : ι → PowerSeries ℤ) (N : ℕ)
    (h : ∀ i ∈ s, ∀ t ≤ N, PowerSeries.coeff t (f i) = PowerSeries.coeff t (g i)) :
    ∀ t ≤ N, PowerSeries.coeff t (∏ i ∈ s, f i) = PowerSeries.coeff t (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro t ht
    simp
  | insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 : x.1 ≤ N := by omega
    have h2 : x.2 ≤ N := by omega
    rw [h a (Finset.mem_insert_self a s) x.1 h1]
    rw [ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) x.2 h2]

theorem geometric_coeff_eq_one_of_lt (sign : ℤ) (step t : ℕ) (ht : t ≤ N) (hstep : N < step) :
    PowerSeries.coeff t (geom sign step) = PowerSeries.coeff t (1 : PowerSeries ℤ) := by
  rw [geom_coeff, PowerSeries.coeff_one]
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have hnd : ¬ step ∣ t := by
      intro hd
      have : step ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hd
      omega
    simp [hnd, ht0]

theorem prod_geometric_eq_one_coeff (sign : ℤ) (step : ℕ → ℕ) (s : Finset ℕ) (N : ℕ)
    (hstep : ∀ j ∈ s, N < step j) :
    ∀ t ≤ N,
      PowerSeries.coeff t (∏ j ∈ s, geom sign (step j)) =
        PowerSeries.coeff t (1 : PowerSeries ℤ) := by
  have := coeff_prod_congr s (fun j => geom sign (step j)) (fun _ => (1 : PowerSeries ℤ)) N
    (fun j hj t ht => geometric_coeff_eq_one_of_lt sign (step j) t ht (hstep j hj))
  intro t ht
  simpa using this t ht

theorem geometric_order_lower (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    (step : ℕ∞) ≤ (geom sign step - 1).order := by
  apply PowerSeries.nat_le_order
  intro i hi
  rw [map_sub, geometric_coeff_eq_one_of_lt sign step i (le_refl i) hi]
  simp

theorem multipliable_geometric_shift (sign : ℤ) (base offset : ℕ) (hbase : 1 ≤ base) :
    Multipliable fun j : ℕ => geom sign (base * (offset + j) + 1) := by
  have hmul : Multipliable fun j : ℕ =>
      (1 : PowerSeries ℤ) + (geom sign (base * (offset + j) + 1) - 1) := by
    apply PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro N
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro j hj
    have hstep : 0 < base * (offset + j) + 1 := by omega
    have hN : N < base * (offset + j) + 1 := by
      have : j + 1 ≤ base * (offset + j) + 1 := by
        have : j ≤ base * (offset + j) := by
          have : j ≤ offset + j := Nat.le_add_left _ _
          exact this.trans (Nat.le_mul_of_pos_left _ hbase)
        omega
      omega
    exact lt_of_lt_of_le (by exact_mod_cast hN) (geometric_order_lower sign _ hstep)
  simpa using hmul


theorem coeff_mul_eq_of_right_eq_one (A B : PowerSeries ℤ) (t : ℕ)
    (hB : ∀ u ≤ t, PowerSeries.coeff u B = PowerSeries.coeff u (1 : PowerSeries ℤ)) :
    PowerSeries.coeff t (A * B) = PowerSeries.coeff t A := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (t, 0)]
  · rw [hB 0 (Nat.zero_le _), PowerSeries.coeff_one]
    simp
  · intro x hx hne
    have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2 : x.2 ≤ t := by omega
    have hx20 : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext
      · omega
      · exact h0
    rw [hB x.2 hx2, PowerSeries.coeff_one, if_neg hx20, mul_zero]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp))).elim

theorem tprod_geometric_coeff_eq_partial (sign : ℤ) (base offset N : ℕ) (hbase : 1 ≤ base) :
    ∀ t ≤ N,
      PowerSeries.coeff t (∏' j : ℕ, geom sign (base * (offset + j) + 1)) =
        PowerSeries.coeff t (∏ j ∈ Finset.range (N + 1), geom sign (base * (offset + j) + 1)) := by
  have hmul := multipliable_geometric_shift sign base offset hbase
  have htend := hmul.tendsto_prod_tprod_nat
  intro t ht
  have hcoeff : Filter.Tendsto
      (fun K => PowerSeries.coeff t (∏ j ∈ Finset.range K, geom sign (base * (offset + j) + 1)))
      Filter.atTop
      (nhds (PowerSeries.coeff t (∏' j : ℕ, geom sign (base * (offset + j) + 1)))) :=
    ((PowerSeries.WithPiTopology.continuous_coeff (R := ℤ) t).tendsto _).comp htend
  have hevent : ∀ᶠ K in Filter.atTop,
      PowerSeries.coeff t (∏ j ∈ Finset.range K, geom sign (base * (offset + j) + 1)) =
        PowerSeries.coeff t (∏ j ∈ Finset.range (N + 1), geom sign (base * (offset + j) + 1)) := by
    refine Filter.eventually_atTop.2 ⟨N + 1, ?_⟩
    intro K hK
    have hsplit : ∏ j ∈ Finset.range K, geom sign (base * (offset + j) + 1) =
        (∏ j ∈ Finset.range (N + 1), geom sign (base * (offset + j) + 1)) *
        (∏ j ∈ Finset.Ico (N + 1) K, geom sign (base * (offset + j) + 1)) := by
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
    rw [hsplit]
    apply coeff_mul_eq_of_right_eq_one
    intro u hu
    apply prod_geometric_eq_one_coeff sign (fun j => base * (offset + j) + 1) (Finset.Ico (N + 1) K) N
    · intro j hj
      simp [Finset.mem_Ico] at hj
      have : j + 1 ≤ base * (offset + j) + 1 := by
        have : j ≤ base * (offset + j) := by
          have : j ≤ offset + j := Nat.le_add_left _ _
          exact this.trans (Nat.le_mul_of_pos_left _ hbase)
        omega
      omega
    · exact hu.trans ht
  have hconst : Filter.Tendsto
      (fun K => PowerSeries.coeff t (∏ j ∈ Finset.range K, geom sign (base * (offset + j) + 1)))
      Filter.atTop
      (nhds (PowerSeries.coeff t (∏ j ∈ Finset.range (N + 1), geom sign (base * (offset + j) + 1)))) :=
    tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hcoeff hconst

theorem coeff_mul_congr (A A' B B' : PowerSeries ℤ) (N : ℕ)
    (hA : ∀ t ≤ N, PowerSeries.coeff t A = PowerSeries.coeff t A')
    (hB : ∀ t ≤ N, PowerSeries.coeff t B = PowerSeries.coeff t B') :
    ∀ t ≤ N, PowerSeries.coeff t (A * B) = PowerSeries.coeff t (A' * B') := by
  intro t ht
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hxsum : x.1 + x.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hA x.1 (by omega), hB x.2 (by omega)]

theorem inv_eq_geom (sign : ℤ) (e : ℕ) (he : 0 < e) :
    tripodSourceInverse sign e = tripodGeometric sign e := by
  change srcInv sign e = geom sign e
  exact srcInv_eq_geometric sign e he

theorem base_mul_succ_pos (base j : ℕ) (hbase : 1 ≤ base) : 0 < base * (j + 1) := by
  have h1 : 1 ≤ base * (j + 1) :=
    le_trans hbase (Nat.le_mul_of_pos_right base (Nat.succ_pos j))
  omega

theorem weight_mul_ge (w m d : ℕ) (hw : 1 ≤ w) (hm : d + 1 ≤ m) : d + 1 ≤ w * m := by
  have : m ≤ w * m := Nat.le_mul_of_pos_left m hw
  omega

theorem coeff_leading_zero (k d : ℕ) (g : PowerSeries ℤ) (h : d < k) :
    PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ k * g) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

theorem outside_range (d : ℕ) (p : ℕ × ℕ)
    (hp : p ∉ (Finset.range (d + 1)).product (Finset.range (d + 1))) :
    d + 1 ≤ p.1 ∨ d + 1 ≤ p.2 := by
  by_cases h1 : p.1 < d + 1
  · by_cases h2 : p.2 < d + 1
    · exact (hp (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩)).elim
    · exact Or.inr (le_of_not_gt h2)
  · exact Or.inl (le_of_not_gt h1)

theorem summand_coeff_zero_of_large
    (base leftWeight rightWeight : ℕ) (hleft : 1 ≤ leftWeight) (hright : 1 ≤ rightWeight)
    (a b c : ℤ) (d : ℕ) (p : ℕ × ℕ)
    (hp : p ∉ (Finset.range (d + 1)).product (Finset.range (d + 1))) :
    PowerSeries.coeff d (tripodSourceSummand base leftWeight rightWeight a b c p) = 0 := by
  have hlarge : d < leftWeight * p.1 + rightWeight * p.2 := by
    rcases outside_range d p hp with hm | hn
    · have := weight_mul_ge leftWeight p.1 d hleft hm
      omega
    · have := weight_mul_ge rightWeight p.2 d hright hn
      omega
  unfold tripodSourceSummand
  simpa [mul_assoc] using
    coeff_leading_zero (leftWeight * p.1 + rightWeight * p.2) d _ hlarge

theorem source_summable (base leftWeight rightWeight : ℕ)
    (hleft : 1 ≤ leftWeight) (hright : 1 ≤ rightWeight) (a b c : ℤ) :
    Summable (tripodSourceSummand base leftWeight rightWeight a b c) := by
  letI := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  refine summable_of_hasFiniteSupport ?_
  refine ((Finset.range (d + 1)).product (Finset.range (d + 1))).finite_toSet.subset ?_
  intro p hp
  by_contra hout
  exact hp (summand_coeff_zero_of_large base leftWeight rightWeight hleft hright a b c d p hout)

theorem coeff_source_eq_sum (base leftWeight rightWeight : ℕ)
    (hleft : 1 ≤ leftWeight) (hright : 1 ≤ rightWeight) (a b c : ℤ) (d : ℕ) :
    PowerSeries.coeff d (tripodSourceSeries base leftWeight rightWeight a b c) =
      ∑ p ∈ (Finset.range (d + 1)).product (Finset.range (d + 1)),
        PowerSeries.coeff d (tripodSourceSummand base leftWeight rightWeight a b c p) := by
  letI := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  have hs := source_summable base leftWeight rightWeight hleft hright a b c
  have hcoeff :=
    (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff (R := ℤ)).mp hs.hasSum d
  unfold tripodSourceSeries
  rw [← hcoeff.tsum_eq]
  exact tsum_eq_sum fun p hp =>
    summand_coeff_zero_of_large base leftWeight rightWeight hleft hright a b c d p hp

theorem prod_inv_eq_prod_geom (sign : ℤ) (base : ℕ) (hbase : 1 ≤ base) (m : ℕ) :
    (∏ j ∈ Finset.range m, tripodSourceInverse sign (base * (j + 1))) =
      ∏ j ∈ Finset.range m, tripodGeometric sign (base * (j + 1)) := by
  apply Finset.prod_congr rfl
  intro j hj
  exact inv_eq_geom sign _ (base_mul_succ_pos base j hbase)

theorem tprod_inv_eq_tprod_geom (sign : ℤ) (base offset : ℕ) :
    (∏' j : ℕ, tripodSourceInverse sign (base * (offset + j) + 1)) =
      ∏' j : ℕ, tripodGeometric sign (base * (offset + j) + 1) := by
  letI := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  apply tprod_congr
  intro j
  apply inv_eq_geom
  omega

theorem coeff_summand_eq_trunc
    (base leftWeight rightWeight : ℕ) (hbase : 1 ≤ base)
    (a b c : ℤ) (m q n cutoff : ℕ) (hn : n ≤ cutoff) :
    PowerSeries.coeff n (tripodSourceSummand base leftWeight rightWeight a b c (m, q)) =
      PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
          (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
          (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
          (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) := by
  letI := PowerSeries.WithPiTopology.instTopologicalSpace ℤ
  unfold tripodSourceSummand
  rw [prod_inv_eq_prod_geom a base hbase m, prod_inv_eq_prod_geom b base hbase q,
    tprod_inv_eq_tprod_geom c base (m + q)]
  set w := leftWeight * m + rightWeight * q
  set L := ∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))
  set R := ∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))
  set Inf := ∏' j : ℕ, tripodGeometric c (base * (m + q + j) + 1)
  set FinP := ∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1)
  have hassocL :
      (PowerSeries.X : PowerSeries ℤ) ^ w * L * R * Inf =
        (PowerSeries.X : PowerSeries ℤ) ^ w * (L * R * Inf) := by ring
  have hassocR :
      (PowerSeries.X : PowerSeries ℤ) ^ w * L * R * FinP =
        (PowerSeries.X : PowerSeries ℤ) ^ w * (L * R * FinP) := by ring
  rw [hassocL, hassocR]
  by_cases hw : w ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left hw, ite_eq_left hw]
    have hdeg : n - w ≤ cutoff := by omega
    have hinf : ∀ t ≤ cutoff, PowerSeries.coeff t Inf = PowerSeries.coeff t FinP := by
      intro t ht
      have h := tprod_geometric_coeff_eq_partial c base (m + q) cutoff hbase t ht
      change PowerSeries.coeff t Inf = PowerSeries.coeff t FinP at h
      exact h
    have hLR : ∀ t ≤ cutoff, PowerSeries.coeff t (L * R) = PowerSeries.coeff t (L * R) :=
      fun _ _ => rfl
    exact coeff_mul_congr (L * R) (L * R) Inf FinP cutoff hLR hinf (n - w) hdeg
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      ite_eq_right hw, ite_eq_right hw]

theorem coeff_trunc_eq_sum
    (base leftWeight rightWeight : ℕ) (a b c : ℤ) (cutoff : ℕ) (n : ℕ) :
    PowerSeries.coeff n (tripodTrunc base leftWeight rightWeight a b c cutoff) =
      ∑ m ∈ Finset.range (cutoff + 1), ∑ q ∈ Finset.range (cutoff + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) := by
  unfold tripodTrunc
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_sum]

theorem solution_generic (base leftWeight rightWeight : ℕ)
    (hbase : 1 ≤ base) (hleft : 1 ≤ leftWeight) (hright : 1 ≤ rightWeight)
    (a b c : ℤ) (n cutoff : ℕ) (hn : n ≤ cutoff) :
    PowerSeries.coeff n (tripodSourceSeries base leftWeight rightWeight a b c) =
      PowerSeries.coeff n (tripodTrunc base leftWeight rightWeight a b c cutoff) := by
  rw [coeff_source_eq_sum base leftWeight rightWeight hleft hright a b c n]
  rw [coeff_trunc_eq_sum]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (cutoff + 1) := by
    intro x hx
    simp [Finset.mem_range] at hx ⊢
    omega
  have hzero_m : ∀ m ∈ Finset.range (cutoff + 1), m ∉ Finset.range (n + 1) →
      ∀ q ∈ Finset.range (cutoff + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) = 0 := by
    intro m hm hmn q hq
    have hm' : n + 1 ≤ m := by
      simp [Finset.mem_range] at hmn
      omega
    have hlarge : n < leftWeight * m + rightWeight * q := by
      have := weight_mul_ge leftWeight m n hleft hm'
      omega
    simpa [mul_assoc] using
      coeff_leading_zero (leftWeight * m + rightWeight * q) n _ hlarge
  have hzero_q : ∀ m ∈ Finset.range (n + 1),
      ∀ q ∈ Finset.range (cutoff + 1), q ∉ Finset.range (n + 1) →
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) = 0 := by
    intro m hm q hq hqn
    have hq' : n + 1 ≤ q := by
      simp [Finset.mem_range] at hqn
      omega
    have hlarge : n < leftWeight * m + rightWeight * q := by
      have := weight_mul_ge rightWeight q n hright hq'
      omega
    simpa [mul_assoc] using
      coeff_leading_zero (leftWeight * m + rightWeight * q) n _ hlarge
  have houter :
      ∑ m ∈ Finset.range (cutoff + 1), ∑ q ∈ Finset.range (cutoff + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) =
      ∑ m ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (cutoff + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro m hm hmn
    exact Finset.sum_eq_zero fun q hq => hzero_m m hm hmn q hq
  rw [houter]
  have hinner : ∀ m ∈ Finset.range (n + 1),
      ∑ q ∈ Finset.range (cutoff + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) =
      ∑ q ∈ Finset.range (n + 1),
        PowerSeries.coeff n
          ((PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * m + rightWeight * q) *
            (∏ j ∈ Finset.range m, tripodGeometric a (base * (j + 1))) *
            (∏ j ∈ Finset.range q, tripodGeometric b (base * (j + 1))) *
            (∏ j ∈ Finset.range (cutoff + 1), tripodGeometric c (base * (m + q + j) + 1))) := by
    intro m hm
    refine (Finset.sum_subset hsub ?_).symm
    intro q hq hqn
    exact hzero_q m hm q hq hqn
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_product']
  apply Finset.sum_congr rfl
  intro pq hpq
  exact coeff_summand_eq_trunc base leftWeight rightWeight hbase a b c pq.1 pq.2 n cutoff hn

