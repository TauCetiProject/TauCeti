/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ConsumerTheoryDuality.Expenditure
public import TauCeti.ConsumerTheoryDuality.IndirectUtility

/-!
# Duality between utility maximization and expenditure minimization

A consumer with utility `u` on the nonnegative orthant faces prices `p` with positive coordinates.
Maximizing utility at income `m` has value `v(p, m) = indirectUtility u p m` and solutions
`marshallianDemand u p m`; minimizing the cost of reaching the level `ū` has value
`e(p, ū) = expenditure u p ū` and solutions `hicksianDemand u p ū`. This file proves that the two
problems are dual to each other.

## Main results

* `expenditure_indirectUtility`: for `u` upper semicontinuous on the orthant and locally
  nonsatiated, and `m ≥ 0`, `e(p, v(p, m)) = m`.
* `marshallianDemand_eq_hicksianDemand`: under the same hypotheses the Marshallian demand at
  `(p, m)` is the Hicksian demand at `(p, v(p, m))`. The inclusion
  `marshallianDemand_subset_hicksianDemand_indirectUtility` needs only local nonsatiation.
* `indirectUtility_expenditure`: for `u` continuous on the orthant and a level `ū ≥ u 0` reached by
  some nonnegative bundle, `v(p, e(p, ū)) = ū`. No nonsatiation is assumed. The two inequalities
  are `le_indirectUtility_expenditure`, which needs only upper semicontinuity, and
  `indirectUtility_expenditure_le`, which needs only lower semicontinuity and no reachable level.
* `hicksianDemand_eq_marshallianDemand`: for `u` continuous on the orthant and a reachable level
  `ū`, the Hicksian demand at `(p, ū)` is the Marshallian demand at `(p, e(p, ū))`, again with no
  nonsatiation. The inclusion `marshallianDemand_expenditure_subset_hicksianDemand` needs only upper
  semicontinuity.

Upper semicontinuity of `u` gives existence of both demands. In the first pair of statements,
local nonsatiation rules out a bundle of utility at least `v(p, m)` costing less than `m`. In the
second pair, lower semicontinuity of `u` rules out a bundle of utility above `ū` costing at most
`e(p, ū)`: shrinking it slightly towards `0` would reach `ū` more cheaply
(`expenditure_lt_dotProduct`).

## References

* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016),
  Proposition 1.
* Kim C. Border, *Crib Sheet on Demand Theory*, Caltech lecture notes (2016), Statement of
  Equivalence.
-/

public section

open Set

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {m ū : ℝ}

/-! ### From incomes to levels -/

/-- For a locally nonsatiated `u`, every bundle of the Marshallian demand at `(p, m)` is in the
Hicksian demand at the level `v(p, m)`. -/
theorem marshallianDemand_subset_hicksianDemand_indirectUtility (hlns : LocallyNonsatiated u) :
    marshallianDemand u p m ⊆ hicksianDemand u p (indirectUtility u p m) := by
  intro x hx
  obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.1 hx
  have hb : BddAbove (u '' budgetSet p m) := ⟨u x, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩
  refine mem_hicksianDemand_iff.2 ⟨(mem_budgetSet_iff.1 hxb).1,
    (indirectUtility_eq_of_mem_marshallianDemand hx).le, fun y hy hyu => ?_⟩
  rw [dotProduct_eq_of_mem_marshallianDemand hlns hx]
  exact hlns.le_dotProduct_of_indirectUtility_le hb hy hyu

/-- **Duality, from incomes to levels.** For `u` upper semicontinuous on the orthant and locally
nonsatiated, prices with positive coordinates and a nonnegative income `m`, reaching the level
`v(p, m)` costs exactly `m`: `e(p, v(p, m)) = m`. -/
theorem expenditure_indirectUtility (hu : UpperSemicontinuousOn u (Ici 0))
    (hlns : LocallyNonsatiated u) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) :
    expenditure u p (indirectUtility u p m) = m := by
  obtain ⟨x, hx⟩ := nonempty_marshallianDemand hu hp hm
  obtain ⟨hx₀, hxv, -⟩ := mem_hicksianDemand_iff.1
    (marshallianDemand_subset_hicksianDemand_indirectUtility hlns hx)
  refine le_antisymm ?_ (le_expenditure ⟨x, hx₀, hxv⟩ fun y hy hyu =>
    hlns.le_dotProduct_of_indirectUtility_le (bddAbove_image_budgetSet hu hp m) hy hyu)
  exact (expenditure_le_dotProduct (fun i => (hp i).le) hx₀ hxv).trans_eq
    (dotProduct_eq_of_mem_marshallianDemand hlns hx)

/-- **Duality of demands, from incomes to levels.** For `u` upper semicontinuous on the orthant and
locally nonsatiated, prices with positive coordinates and a nonnegative income `m`, the Marshallian
demand at `(p, m)` is the Hicksian demand at the level `v(p, m)`. -/
theorem marshallianDemand_eq_hicksianDemand (hu : UpperSemicontinuousOn u (Ici 0))
    (hlns : LocallyNonsatiated u) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) :
    marshallianDemand u p m = hicksianDemand u p (indirectUtility u p m) := by
  refine (marshallianDemand_subset_hicksianDemand_indirectUtility hlns).antisymm fun x hx => ?_
  obtain ⟨hx₀, hxv, -⟩ := mem_hicksianDemand_iff.1 hx
  have hcost : p ⬝ᵥ x = m := by
    rw [← expenditure_eq_dotProduct_of_mem_hicksianDemand hx,
      expenditure_indirectUtility hu hlns hp hm]
  exact mem_marshallianDemand_of_indirectUtility_le (bddAbove_image_budgetSet hu hp m)
    (mem_budgetSet_iff.2 ⟨hx₀, hcost.le⟩) hxv

/-! ### From levels to incomes -/

/-- Every bundle of the Hicksian demand at `(p, ū)` is affordable at the income `e(p, ū)`. -/
theorem mem_budgetSet_expenditure_of_mem_hicksianDemand {x : ι → ℝ}
    (hx : x ∈ hicksianDemand u p ū) : x ∈ budgetSet p (expenditure u p ū) :=
  mem_budgetSet_iff.2
    ⟨(mem_hicksianDemand_iff.1 hx).1, (expenditure_eq_dotProduct_of_mem_hicksianDemand hx).ge⟩

/-- For `u` upper semicontinuous on the orthant, prices with positive coordinates and a level `ū`
reached by some nonnegative bundle, the indirect utility at the income `e(p, ū)` is at least `ū`. -/
theorem le_indirectUtility_expenditure (hu : UpperSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) : ū ≤ indirectUtility u p (expenditure u p ū) := by
  obtain ⟨x, hx⟩ := nonempty_hicksianDemand hu hp hū
  exact (mem_hicksianDemand_iff.1 hx).2.1.trans <| le_indirectUtility_of_upperSemicontinuousOn hu hp
    (mem_budgetSet_expenditure_of_mem_hicksianDemand hx)

/-- For `u` lower semicontinuous on the orthant, prices with positive coordinates and a level
`ū ≥ u 0`, the indirect utility at the income `e(p, ū)` is at most `ū`. If no bundle reaches `ū`,
then `e(p, ū) = 0` and the indirect utility there is `u 0`. -/
theorem indirectUtility_expenditure_le (hu : LowerSemicontinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (h0 : u 0 ≤ ū) : indirectUtility u p (expenditure u p ū) ≤ ū := by
  refine indirectUtility_le (nonempty_budgetSet p (expenditure_nonneg fun i => (hp i).le))
    fun y hy => le_of_not_gt fun hyu => ?_
  obtain ⟨hy₀, hycost⟩ := mem_budgetSet_iff.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact h0.not_gt hyu
  exact (expenditure_lt_dotProduct hp hy₀ hy0 (hu.lowerSemicontinuousWithinAt hy₀) hyu).not_ge
    hycost

/-- **Duality, from levels to incomes.** For `u` continuous on the orthant, prices with positive
coordinates and a level `ū ≥ u 0` reached by some nonnegative bundle, the indirect utility at the
income `e(p, ū)` is `ū`: `v(p, e(p, ū)) = ū`. No nonsatiation is assumed. -/
theorem indirectUtility_expenditure (hu : ContinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (h0 : u 0 ≤ ū) (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) :
    indirectUtility u p (expenditure u p ū) = ū :=
  (indirectUtility_expenditure_le hu.lowerSemicontinuousOn hp h0).antisymm
    (le_indirectUtility_expenditure hu.upperSemicontinuousOn hp hū)

/-- For `u` upper semicontinuous on the orthant, prices with positive coordinates and a level `ū`
reached by some nonnegative bundle, every bundle of the Marshallian demand at the income `e(p, ū)`
is in the Hicksian demand at `(p, ū)`. -/
theorem marshallianDemand_expenditure_subset_hicksianDemand (hu : UpperSemicontinuousOn u (Ici 0))
    (hp : ∀ i, 0 < p i) (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) :
    marshallianDemand u p (expenditure u p ū) ⊆ hicksianDemand u p ū := by
  intro x hx
  obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.1 hx
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.1 hxb
  -- A Hicksian bundle is affordable at the income `e(p, ū)`, so `x` is at least as good.
  obtain ⟨h, hh⟩ := nonempty_hicksianDemand hu hp hū
  have hxu : ū ≤ u x := (mem_hicksianDemand_iff.1 hh).2.1.trans
    (hmax (mem_budgetSet_expenditure_of_mem_hicksianDemand hh))
  exact (mem_hicksianDemand_iff_dotProduct_eq fun i => (hp i).le).2 ⟨hx₀, hxu,
    hxcost.antisymm (expenditure_le_dotProduct (fun i => (hp i).le) hx₀ hxu)⟩

/-- **Duality of demands, from levels to incomes.** For `u` continuous on the orthant, prices with
positive coordinates and a level `ū` reached by some nonnegative bundle, the Hicksian demand at
`(p, ū)` is the Marshallian demand at the income `e(p, ū)`. No nonsatiation is assumed, and `ū` may
lie below `u 0`, where both demands are `{0}`. -/
theorem hicksianDemand_eq_marshallianDemand (hu : ContinuousOn u (Ici 0)) (hp : ∀ i, 0 < p i)
    (hū : ∃ y, 0 ≤ y ∧ ū ≤ u y) :
    hicksianDemand u p ū = marshallianDemand u p (expenditure u p ū) := by
  refine Subset.antisymm (fun x hx => ?_)
    (marshallianDemand_expenditure_subset_hicksianDemand hu.upperSemicontinuousOn hp hū)
  obtain ⟨-, hxu, -⟩ := mem_hicksianDemand_iff.1 hx
  have hxb := mem_budgetSet_expenditure_of_mem_hicksianDemand hx
  refine mem_marshallianDemand_iff.2 ⟨hxb, isMaxOn_iff.2 fun y hy => ?_⟩
  rcases le_or_gt (u 0) ū with h0 | h0
  · -- Nothing affordable at the income `e(p, ū)` exceeds `ū`.
    exact (le_indirectUtility_of_upperSemicontinuousOn hu.upperSemicontinuousOn hp hy).trans
      ((indirectUtility_expenditure_le hu.lowerSemicontinuousOn hp h0).trans hxu)
  · -- The zero bundle reaches `ū`, so `e(p, ū) = 0` and only the zero bundle is affordable.
    rw [expenditure_of_le_apply_zero (fun i => (hp i).le) h0.le, budgetSet_zero_income hp]
      at hxb hy
    rw [mem_singleton_iff.1 hxb, mem_singleton_iff.1 hy]

end TauCeti.ConsumerTheoryDuality
