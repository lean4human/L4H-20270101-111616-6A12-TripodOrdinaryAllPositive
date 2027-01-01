import Mathlib

open scoped BigOperators PowerSeries.WithPiTopology

noncomputable def tripodSourceInverse (sign : ℤ) (exponent : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C sign * PowerSeries.X ^ exponent) 1

noncomputable def tripodSourceSummand (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (p : ℕ × ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * p.1 + rightWeight * p.2) *
    (∏ j ∈ Finset.range p.1, tripodSourceInverse a (base * (j + 1))) *
    (∏ j ∈ Finset.range p.2, tripodSourceInverse b (base * (j + 1))) *
    (∏' j : ℕ, tripodSourceInverse c (base * (p.1 + p.2 + j) + 1))

noncomputable def tripodSourceSeries (base leftWeight rightWeight : ℕ) (a b c : ℤ) :
    PowerSeries ℤ :=
  ∑' p : ℕ × ℕ, tripodSourceSummand base leftWeight rightWeight a b c p

noncomputable def tripodOrdinaryCount (degree : ℕ) : ℕ := by
  classical
  exact ∑ leftSize ∈ Finset.range (degree + 1), ∑ rightSize ∈ Finset.range (degree + 1),
    if leftSize + rightSize ≤ degree then
      ∑ left : Nat.Partition leftSize, ∑ right : Nat.Partition rightSize,
        (Nat.Partition.restricted (degree - (leftSize + rightSize)) fun part =>
          left.parts.toFinset.sup id + right.parts.toFinset.sup id < part).card
    else 0


def wishpool_target_prop : Prop :=
  ∀ degree : ℕ,
    (tripodSourceSeries 1 1 1 1 1 1).coeff degree = (tripodOrdinaryCount degree : ℤ)
