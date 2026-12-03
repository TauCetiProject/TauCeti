/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import TauCeti.ConsumerTheoryDuality.Budget
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Hicksian demand and expenditure

Hicksian demand minimizes the cost of a nonnegative bundle that reaches a given utility
level. Expenditure is the infimum of those costs. For upper semicontinuous utility and
strictly positive prices, every reachable level has a cost-minimizing bundle. A demanded
bundle attains expenditure, without any regularity or price assumptions.

These existence and value characterizations support the duality between expenditure
minimization and utility maximization.
-/

public section

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*}

/-- Nonnegative bundles reaching utility level `v`. The inequality includes bundles whose
utility strictly exceeds the target. -/
def upperContourSet (u : (ι → ℝ) → ℝ) (v : ℝ) : Set (ι → ℝ) :=
  {x | 0 ≤ x ∧ v ≤ u x}

/-- Membership in the upper contour set means nonnegativity and reaching the target. -/
@[simp] theorem mem_upperContourSet_iff {u : (ι → ℝ) → ℝ} {v : ℝ} {x : ι → ℝ} :
    x ∈ upperContourSet u v ↔ 0 ≤ x ∧ v ≤ u x :=
  Iff.rfl

/-- The upper contour set of an upper semicontinuous utility is closed. -/
theorem isClosed_upperContourSet {u : (ι → ℝ) → ℝ}
    (hu : UpperSemicontinuousOn u (Set.Ici 0)) (v : ℝ) :
    IsClosed (upperContourSet u v) := by
  have hclosed := (upperSemicontinuousOn_iff_isClosed_hypograph isClosed_Ici).1 hu
  exact hclosed.preimage (continuous_id.prodMk continuous_const)

variable [Fintype ι]

/-- Hicksian demand consists of the cost minimizers on the upper contour set. -/
def hicksianDemand (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (v : ℝ) : Set (ι → ℝ) :=
  {x | x ∈ upperContourSet u v ∧ IsMinOn (fun y => p ⬝ᵥ y) (upperContourSet u v) x}

/-- Expenditure is the infimum of costs of nonnegative bundles reaching the target utility.
As a real infimum, it is zero when the target is unreachable or costs are unbounded below. -/
noncomputable def expenditure (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (v : ℝ) : ℝ :=
  sInf ((fun x => p ⬝ᵥ x) '' upperContourSet u v)

/-- A Hicksian bundle is feasible and costs no more than any other feasible bundle. -/
@[simp] theorem mem_hicksianDemand_iff {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {v : ℝ} :
    x ∈ hicksianDemand u p v ↔ x ∈ upperContourSet u v ∧
      ∀ y ∈ upperContourSet u v, p ⬝ᵥ x ≤ p ⬝ᵥ y :=
  Iff.rfl

/-- Expenditure is the real infimum of the costs on the upper contour set. -/
theorem expenditure_def (u : (ι → ℝ) → ℝ) (p : ι → ℝ) (v : ℝ) :
    expenditure u p v = sInf ((fun x => p ⬝ᵥ x) '' upperContourSet u v) :=
  (rfl)

/-- Every Hicksian bundle attains expenditure, with no price or regularity assumptions. -/
theorem expenditure_eq_dotProduct_of_mem_hicksianDemand {u : (ι → ℝ) → ℝ}
    {p x : ι → ℝ} {v : ℝ} (hx : x ∈ hicksianDemand u p v) :
    expenditure u p v = p ⬝ᵥ x := by
  obtain ⟨hx, hmin⟩ := mem_hicksianDemand_iff.1 hx
  rw [expenditure_def]
  exact (IsMinOn.isGLB hx (isMinOn_iff.2 hmin)).csInf_eq ⟨_, ⟨x, hx, rfl⟩⟩

/-- At nonnegative prices, expenditure is at most the cost of any feasible bundle. -/
theorem expenditure_le_dotProduct {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {v : ℝ}
    (hp : 0 ≤ p) (hx : x ∈ upperContourSet u v) : expenditure u p v ≤ p ⬝ᵥ x := by
  rw [expenditure_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact dotProduct_nonneg_of_nonneg hp (mem_upperContourSet_iff.1 hy).1

/-- Expenditure is nonnegative at nonnegative prices, including for unreachable levels. -/
theorem expenditure_nonneg {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {v : ℝ} (hp : 0 ≤ p) :
    0 ≤ expenditure u p v := by
  rw [expenditure_def]
  apply Real.sInf_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact dotProduct_nonneg_of_nonneg hp (mem_upperContourSet_iff.1 hx).1

/-- At nonnegative prices, Hicksian bundles are exactly feasible bundles of cost equal
to expenditure. No continuity or attainment hypothesis is required. -/
theorem mem_hicksianDemand_iff_dotProduct_eq_expenditure {u : (ι → ℝ) → ℝ}
    {p x : ι → ℝ} {v : ℝ} (hp : 0 ≤ p) :
    x ∈ hicksianDemand u p v ↔ x ∈ upperContourSet u v ∧ p ⬝ᵥ x = expenditure u p v := by
  constructor
  · intro hx
    exact ⟨(mem_hicksianDemand_iff.1 hx).1,
      (expenditure_eq_dotProduct_of_mem_hicksianDemand hx).symm⟩
  · rintro ⟨hx, hcost⟩
    exact mem_hicksianDemand_iff.2
      ⟨hx, fun y hy => hcost.trans_le (expenditure_le_dotProduct hp hy)⟩

/-- An unreachable target has zero expenditure, by the real infimum convention. -/
@[simp] theorem expenditure_eq_zero_of_upperContourSet_eq_empty {u : (ι → ℝ) → ℝ}
    (p : ι → ℝ) {v : ℝ} (hv : upperContourSet u v = ∅) : expenditure u p v = 0 := by
  simp [expenditure_def, hv]

/-- An unreachable target has no Hicksian bundle. -/
@[simp] theorem hicksianDemand_eq_empty_of_upperContourSet_eq_empty {u : (ι → ℝ) → ℝ}
    (p : ι → ℝ) {v : ℝ} (hv : upperContourSet u v = ∅) : hicksianDemand u p v = ∅ := by
  ext x
  simp [hv]

/-- At strictly positive prices, every reachable utility level has a Hicksian bundle
if utility is upper semicontinuous on the nonnegative orthant. -/
theorem hicksianDemand_nonempty {u : (ι → ℝ) → ℝ} {p : ι → ℝ} {v : ℝ}
    (hu : UpperSemicontinuousOn u (Set.Ici 0)) (hp : ∀ i, 0 < p i)
    (hv : (upperContourSet u v).Nonempty) : (hicksianDemand u p v).Nonempty := by
  obtain ⟨y, hy⟩ := hv
  have hcompact := (isCompact_budgetSet hp (p ⬝ᵥ y)).inter_left
    (isClosed_upperContourSet hu v)
  have hybudget : y ∈ budgetSet p (p ⬝ᵥ y) :=
    mem_budgetSet_iff.2 ⟨(mem_upperContourSet_iff.1 hy).1, le_rfl⟩
  have hcost : Continuous (fun x : ι → ℝ => p ⬝ᵥ x) :=
    continuous_const.dotProduct continuous_id
  obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn ⟨y, hy, hybudget⟩ hcost.continuousOn
  refine ⟨x, mem_hicksianDemand_iff.2 ⟨hx.1, ?_⟩⟩
  intro z hz
  by_cases hzy : p ⬝ᵥ z ≤ p ⬝ᵥ y
  · exact hmin ⟨hz, mem_budgetSet_iff.2 ⟨(mem_upperContourSet_iff.1 hz).1, hzy⟩⟩
  · exact (mem_budgetSet_iff.1 hx.2).2.trans (le_of_not_ge hzy)

end TauCeti.ConsumerTheoryDuality
