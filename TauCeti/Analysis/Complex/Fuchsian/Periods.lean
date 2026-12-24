/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Periods of conjugated one-parameter subgroups

`Subgroup.conjPeriods Γ p φ` consists of the real parameters for which conjugating `φ` by `p`
gives an element of `Γ`. If multiplication in the ambient group is separately continuous,
conjugation by `p` is continuous. The periods then form a discrete subgroup of `ℝ` when `Γ`
is discrete and `φ` is continuous and injective (`Subgroup.discreteTopology_conjPeriods`).
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- The parameters of the one-parameter subgroup `φ` whose conjugates by `p` belong to `Γ`. -/
def conjPeriods (Γ : Subgroup G) (p : G) (φ : ℝ →+ Additive G) : AddSubgroup ℝ :=
  (Γ.comap (MulAut.conj p).toMonoidHom).toAddSubgroup.comap φ

/-- A parameter is a period if its image under `φ`, conjugated by `p`, belongs to `Γ`. -/
@[simp]
theorem mem_conjPeriods {Γ : Subgroup G} {p : G} {φ : ℝ →+ Additive G} {u : ℝ} :
    u ∈ Γ.conjPeriods p φ ↔ p * (φ u).toMul * p⁻¹ ∈ Γ := by
  simp [conjPeriods, MulAut.conj_apply]

/-- A continuous injective one-parameter subgroup gives discrete periods in a discrete `Γ`. -/
theorem discreteTopology_conjPeriods [TopologicalSpace G] [SeparatelyContinuousMul G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (p : G) (φ : ℝ →+ Additive G) (hφ : Continuous φ)
    (hφinj : Function.Injective φ) : DiscreteTopology (Γ.conjPeriods p φ) := by
  have hset : (Γ.conjPeriods p φ : Set ℝ) =
      (fun u : ℝ ↦ p * (φ u).toMul * p⁻¹) ⁻¹' (Γ : Set G) :=
    Set.ext fun _ ↦ mem_conjPeriods
  rw [← SetLike.isDiscrete_iff_discreteTopology, hset, isDiscrete_iff_discreteTopology]
  exact DiscreteTopology.preimage_of_continuous_injective (Γ : Set G)
    ((IsTopologicalGroup.continuous_conj p).comp (continuous_toMul.comp hφ))
    ((conj_injective (x := p)).comp (Additive.toMul.injective.comp hφinj))

end Subgroup
