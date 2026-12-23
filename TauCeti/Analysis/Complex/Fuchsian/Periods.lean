/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Periods of conjugated one-parameter subgroups

`Subgroup.conjPeriods Γ p φ` consists of the real parameters for which conjugating `φ` by `p`
gives an element of `Γ`. These parameters form a discrete subgroup of `ℝ` when `Γ` is discrete
and `φ` is continuous and injective (`Subgroup.discreteTopology_conjPeriods`).
-/

public section

open scoped MatrixGroups

namespace Subgroup

/-- The parameters of the one-parameter subgroup `φ` whose conjugates by `p` belong to `Γ`. -/
def conjPeriods (Γ : Subgroup PSL(2, ℝ)) (p : PSL(2, ℝ))
    (φ : ℝ →+ Additive PSL(2, ℝ)) : AddSubgroup ℝ :=
  (Γ.comap (MulAut.conj p).toMonoidHom).toAddSubgroup.comap φ

/-- A parameter is a period if its image under `φ`, conjugated by `p`, belongs to `Γ`. -/
@[simp]
theorem mem_conjPeriods {Γ : Subgroup PSL(2, ℝ)} {p : PSL(2, ℝ)}
    {φ : ℝ →+ Additive PSL(2, ℝ)} {u : ℝ} :
    u ∈ Γ.conjPeriods p φ ↔ p * (φ u).toMul * p⁻¹ ∈ Γ := by
  simp [conjPeriods, MulAut.conj_apply]

/-- A continuous injective one-parameter subgroup gives discrete periods in a discrete `Γ`. -/
theorem discreteTopology_conjPeriods (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (p : PSL(2, ℝ)) (φ : ℝ →+ Additive PSL(2, ℝ)) (hφ : Continuous φ)
    (hφinj : Function.Injective φ) : DiscreteTopology (Γ.conjPeriods p φ) := by
  change DiscreteTopology ((fun u : ℝ ↦ p * (φ u).toMul * p⁻¹) ⁻¹' (Γ : Set PSL(2, ℝ)))
  exact DiscreteTopology.preimage_of_continuous_injective (Γ : Set PSL(2, ℝ))
    ((IsTopologicalGroup.continuous_conj p).comp (continuous_toMul.comp hφ))
    ((conj_injective (x := p)).comp (Additive.toMul.injective.comp hφinj))

end Subgroup
