/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ConsumerTheoryDuality.Marshallian
public import TauCeti.ConsumerTheoryDuality.Shephard

/-!
# Worked example: linear utility

The linear utility `x ↦ ∑ i, x i` of perfect substitutes values every good equally, so the
consumer buys only the cheapest goods. Write `c = min(p₁, …, p_ℓ)` for the least price, the value
`Finset.univ.inf' Finset.univ_nonempty p`.

* `indirectUtility_sum`: at prices with positive coordinates and income `m ≥ 0`,
  `v(p, m) = m / c`.
* `expenditure_sum`: at nonnegative prices and a level `ū ≥ 0`, `e(p, ū) = ū c`. For two goods this
  is `ū min(p₁, p₂)`: concave in the prices, as every expenditure function is, but not linear.
* `hicksianDemand_sum_const`: when every good costs `c > 0`, the Hicksian demand at `ū ≥ 0` is the
  whole face `{x | 0 ≤ x ∧ ∑ i, x i = ū}` of the orthant, a segment for two goods.
* `not_differentiableAt_expenditure_sum`: with at least two goods, at equal prices and a level
  `ū > 0`, the expenditure function is not differentiable. So the hypothesis of Shephard's lemma
  that the Hicksian demand be a single bundle cannot be dropped.

## References

* Kim C. Border, *Convex analysis and profit/cost/support functions*, Caltech lecture notes (2016).
* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020).
-/

public section

open Set

namespace TauCeti.ConsumerTheoryDuality.Examples

variable {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}

/-- A nonnegative bundle costs at least the least price times its total quantity. -/
private theorem inf'_mul_sum_le_dotProduct (p : ι → ℝ) {y : ι → ℝ} (hy : 0 ≤ y) :
    Finset.univ.inf' Finset.univ_nonempty p * ∑ i, y i ≤ p ⬝ᵥ y := by
  rw [Finset.mul_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hy i)

/-- At prices with positive coordinates and nonnegative income, the indirect utility of the
linear utility `x ↦ ∑ i, x i` is the income divided by the least price. -/
theorem indirectUtility_sum (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    indirectUtility (fun x => ∑ i, x i) p m = m / Finset.univ.inf' Finset.univ_nonempty p := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hc : 0 < Finset.univ.inf' Finset.univ_nonempty p := hi₀ ▸ hp i₀
  -- Spending the whole income on a cheapest good is optimal.
  have hmem : Pi.single i₀ (m / Finset.univ.inf' Finset.univ_nonempty p) ∈
      marshallianDemand (fun x => ∑ i, x i) p m := by
    refine mem_marshallianDemand_iff.2 ⟨mem_budgetSet_iff.2 ⟨?_, ?_⟩, fun y hy => ?_⟩
    · exact Pi.single_nonneg.2 (div_nonneg hm hc.le)
    · rw [dotProduct_single, ← hi₀, mul_div_cancel₀ m hc.ne']
    · obtain ⟨hy, hym⟩ := mem_budgetSet_iff.1 hy
      rw [mem_ofPred_eq]
      beta_reduce
      rw [Fintype.sum_pi_single', le_div_iff₀ hc, mul_comm]
      exact (inf'_mul_sum_le_dotProduct p hy).trans hym
  rw [indirectUtility_eq_of_mem_marshallianDemand hmem, Fintype.sum_pi_single']

/-- At nonnegative prices and a nonnegative level `ū`, the expenditure function of the linear
utility `x ↦ ∑ i, x i` is `ū` times the least price. -/
theorem expenditure_sum (hp : 0 ≤ p) {ū : ℝ} (hū : 0 ≤ ū) :
    expenditure (fun x => ∑ i, x i) p ū = ū * Finset.univ.inf' Finset.univ_nonempty p := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty p
  have hc : 0 ≤ Finset.univ.inf' Finset.univ_nonempty p := hi₀ ▸ hp i₀
  -- Buying the level `ū` of a cheapest good is cheapest.
  have hmem : Pi.single i₀ ū ∈ hicksianDemand (fun x => ∑ i, x i) p ū := by
    refine mem_hicksianDemand_iff.2
      ⟨Pi.single_nonneg.2 hū, (Fintype.sum_pi_single' i₀ ū).ge, fun y hy hyu => ?_⟩
    rw [dotProduct_single, ← hi₀]
    exact (mul_le_mul_of_nonneg_left hyu hc).trans (inf'_mul_sum_le_dotProduct p hy)
  rw [expenditure_eq_dotProduct_of_mem_hicksianDemand hmem, dotProduct_single, ← hi₀, mul_comm]

/-- When every good costs `c > 0`, the Hicksian demand of the linear utility `x ↦ ∑ i, x i` at a
level `ū ≥ 0` consists of all nonnegative bundles of total quantity `ū`. -/
theorem hicksianDemand_sum_const {c : ℝ} (hc : 0 < c) {ū : ℝ} (hū : 0 ≤ ū) :
    hicksianDemand (fun x => ∑ i, x i) (fun _ : ι => c) ū = {x | 0 ≤ x ∧ ∑ i, x i = ū} := by
  ext x
  have hcost : (fun _ : ι => c) ⬝ᵥ x = c * ∑ i, x i := by simp [dotProduct, Finset.mul_sum]
  rw [mem_hicksianDemand_iff_dotProduct_eq fun _ => hc.le, expenditure_sum (fun _ => hc.le) hū,
    Finset.inf'_const, hcost, mem_ofPred_eq, mul_comm ū, mul_right_inj' hc.ne']
  exact ⟨fun ⟨hx, _, hsum⟩ => ⟨hx, hsum⟩, fun ⟨hx, hsum⟩ => ⟨hx, hsum.ge, hsum⟩⟩

/-- **A kink in the expenditure function.** With at least two goods, when every good costs
`c > 0`, the expenditure function of the linear utility `x ↦ ∑ i, x i` at a level `ū > 0` is not
differentiable in the prices: the Hicksian demand there is not a single bundle. -/
theorem not_differentiableAt_expenditure_sum [Nontrivial ι] {c : ℝ} (hc : 0 < c) {ū : ℝ}
    (hū : 0 < ū) :
    ¬DifferentiableAt ℝ (fun q => expenditure (fun x => ∑ i, x i) q ū) (fun _ : ι => c) := by
  classical
  intro hd
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hsub := subsingleton_hicksianDemand_of_differentiableAt (fun _ => hc) hd
  rw [hicksianDemand_sum_const hc hū.le] at hsub
  have hmem : ∀ k, Pi.single k ū ∈ {x : ι → ℝ | 0 ≤ x ∧ ∑ i, x i = ū} := fun k =>
    ⟨Pi.single_nonneg.2 hū.le, Fintype.sum_pi_single' k ū⟩
  have hi := congrFun (hsub (hmem i) (hmem j)) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
  exact hū.ne' hi

end TauCeti.ConsumerTheoryDuality.Examples
