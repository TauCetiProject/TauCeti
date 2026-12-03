/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.ConsumerTheoryDuality.Budget

/-!
# Marshallian demand and budget exhaustion

The set `marshallianDemand` selects the maximizers of utility on `budgetSet`.
The theorem `dotProduct_eq_of_mem_marshallianDemand` uses `LocallyNonsatiated` to show that
every demanded bundle spends the entire income, without any restriction on prices. The theorem
`nonempty_marshallianDemand` is the existence of demand for an upper semicontinuous utility at
prices with positive coordinates and nonnegative income, by the extreme value theorem on the
compact budget set.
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
  refine hxCost.antisymm (le_of_not_gt fun hslack => ?_)
  obtain ⟨z, hz, hxz⟩ := hlns.exists_mem_budgetSet_lt hxNonneg hslack
  exact hxz.not_ge (isMaxOn_iff.mp hxMax z hz)

/-- For `u` upper semicontinuous on the nonnegative orthant, prices with positive coordinates and
nonnegative income, Marshallian demand is nonempty. -/
theorem nonempty_marshallianDemand {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {m : ℝ}
    (hu : UpperSemicontinuousOn u (Set.Ici 0)) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) :
    (marshallianDemand u p m).Nonempty := by
  obtain ⟨x, hx, hxMax⟩ := (hu.mono (budgetSet_subset_Ici p m)).exists_isMaxOn
    (nonempty_budgetSet p hm) (isCompact_budgetSet hp m)
  exact ⟨x, mem_marshallianDemand_iff.mpr ⟨hx, hxMax⟩⟩

end TauCeti.ConsumerTheoryDuality
