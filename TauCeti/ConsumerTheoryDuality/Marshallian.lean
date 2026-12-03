/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import Mathlib.Order.Filter.Extr
public import TauCeti.ConsumerTheoryDuality.Budget

/-!
# Marshallian demand and budget exhaustion

The set `marshallianDemand` selects the maximizers of utility on `budgetSet`.
The theorem `dotProduct_eq_of_mem_marshallianDemand` uses `LocallyNonsatiated` to show that
every demanded bundle spends the entire income, without any restriction on prices.
-/

public section

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι]

/-- At prices `p` and income `m`, Marshallian demand consists of the bundles in
`budgetSet p m` that maximize utility `u` on that set. -/
def marshallianDemand (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (m : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ budgetSet p m ∧ IsMaxOn u (budgetSet p m) x}

/-- A bundle belongs to `marshallianDemand u p m` exactly when it is in `budgetSet p m`
and maximizes `u` on that set. -/
@[simp] theorem mem_marshallianDemand_iff {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {m : ℝ} :
    x ∈ marshallianDemand u p m ↔ x ∈ budgetSet p m ∧ IsMaxOn u (budgetSet p m) x :=
  Iff.rfl

/-- Under `LocallyNonsatiated u`, a bundle `x` in `marshallianDemand u p m` costs
exactly `m` (Border, *Traditional Derivation*, Lemma 1). -/
theorem dotProduct_eq_of_mem_marshallianDemand {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {m : ℝ}
    (hlns : LocallyNonsatiated u) (hx : x ∈ marshallianDemand u p m) :
    p ⬝ᵥ x = m := by
  obtain ⟨hxBudget, hxMax⟩ := mem_marshallianDemand_iff.mp hx
  obtain ⟨hxNonneg, hxCost⟩ := mem_budgetSet_iff.mp hxBudget
  refine hxCost.antisymm (le_of_not_gt ?_)
  intro hslack
  have hcost : Continuous (fun y : ι → ℝ => p ⬝ᵥ y) := continuous_const.dotProduct continuous_id
  have hopen : IsOpen {y : ι → ℝ | p ⬝ᵥ y < m} := isOpen_lt hcost continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hslack
  obtain ⟨y, hyNonneg, hyDist, hyUtility⟩ := (locallyNonsatiated_iff u).mp hlns x hxNonneg ε hε
  have hyCost : p ⬝ᵥ y < m := hball (Metric.mem_ball.mpr hyDist)
  have hyBudget : y ∈ budgetSet p m := mem_budgetSet_iff.mpr ⟨hyNonneg, hyCost.le⟩
  exact hyUtility.not_ge (isMaxOn_iff.mp hxMax y hyBudget)

end TauCeti.ConsumerTheoryDuality
