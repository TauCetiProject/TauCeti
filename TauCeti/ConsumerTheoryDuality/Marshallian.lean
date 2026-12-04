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
# Marshallian demand and indirect utility

The set `marshallianDemand` selects the maximizers of utility on `budgetSet`.
The theorem `marshallianDemand_nonempty` uses compactness of `budgetSet` and upper
semicontinuity to give a demanded bundle. Every demanded bundle attains the supremum
`indirectUtility`, by `indirectUtility_eq_of_mem_marshallianDemand`.
At strictly positive prices, `indirectUtility_zero_income` computes this value at zero income.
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

/-- The indirect utility at prices `p` and income `m` is the supremum of `u` on
`budgetSet p m`. -/
noncomputable def indirectUtility (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (m : ℝ) : ℝ :=
  sSup (u '' budgetSet p m)

/-- If `u` is upper semicontinuous on the nonnegative orthant, prices are strictly positive,
and income is nonnegative, then `marshallianDemand u p m` is nonempty. -/
theorem marshallianDemand_nonempty {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {m : ℝ}
    (hu : UpperSemicontinuousOn u (Set.Ici 0)) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m) :
    (marshallianDemand u p m).Nonempty := by
  have hsubset : budgetSet p m ⊆ Set.Ici 0 :=
    fun _ hx => (mem_budgetSet_iff.mp hx).1
  have husc : UpperSemicontinuousOn u (budgetSet p m) := hu.mono hsubset
  obtain ⟨x, hx, hmax⟩ :=
    husc.exists_isMaxOn (nonempty_budgetSet p hm) (isCompact_budgetSet hp m)
  exact ⟨x, mem_marshallianDemand_iff.mpr ⟨hx, hmax⟩⟩

/-- A bundle `x` in `marshallianDemand u p m` attains `indirectUtility u p m`, without any
semicontinuity or price assumptions. -/
theorem indirectUtility_eq_of_mem_marshallianDemand {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {m : ℝ}
    (hx : x ∈ marshallianDemand u p m) : indirectUtility u p m = u x := by
  obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.mp hx
  have hgreatest : IsGreatest (u '' budgetSet p m) (u x) := by
    refine ⟨Set.mem_image_of_mem u hxb, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hgreatest.csSup_eq

/-- At strictly positive prices and zero income, `indirectUtility` equals utility at the zero
bundle. -/
@[simp] theorem indirectUtility_zero_income (u : (ι → ℝ) → ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) : indirectUtility u p 0 = u 0 := by
  have hzero : (0 : ι → ℝ) ∈ budgetSet p 0 := by
    simp
  have hmax : IsMaxOn u (budgetSet p 0) 0 := by
    intro y hy
    have hybounds : y ∈ Set.Icc 0 (fun i => 0 / p i) := budgetSet_subset_Icc hp 0 hy
    have hyle : y ≤ 0 := fun i => (hybounds.2 i).trans_eq (zero_div (p i))
    have hyzero : y = 0 := le_antisymm hyle hybounds.1
    exact le_of_eq (congrArg u hyzero)
  exact indirectUtility_eq_of_mem_marshallianDemand (mem_marshallianDemand_iff.mpr ⟨hzero, hmax⟩)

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
