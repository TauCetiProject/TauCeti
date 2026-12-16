/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Symplectic.Hamiltonian.CommutingFlow

/-!
# Invariance under the identity component

A smooth Lie group action admitting a moment map for a closed two-form preserves that form
on the identity component. Each exponential acts by a Hamiltonian flow, and the exponentials
generate the identity component. This argument requires neither equivariance of the moment
map nor nondegeneracy of the form.

The restriction to the identity component is essential. A discrete group can act by reflections
of the plane with zero moment map and reverse the area form.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **The identity component preserves a closed two-form admitting a moment map.** Each
exponential acts by the time-one flow of the Hamiltonian vector field of a moment component,
and the exponentials generate the identity component. Equivariance of the moment map is
unnecessary. -/
theorem SmoothTwoForm.IsMomentMap.mpullback_smul_of_mem_connectedComponent
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsClosed)
    {g : G} (hg : g ∈ connectedComponent (1 : G)) :
    SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let P (a : G) := SmoothForm.mpullback (fun x : M ↦ a • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ = σ
  have hexp (X : LeftInvariantDerivation I G) : P (lieExp X) := by
    rw [lieExp_eq_mulInvariantExp]
    generalize leftInvariantDerivationEquivGroupLieAlgebra _ X = Z
    have hc := isCompleteVectorField_fundamentalVectorField (I' := I') (M := M) Z
    have hv := contMDiff_fundamentalVectorField (I' := I') (M := M) (m := 1) (n := ∞) (by simp) Z
    have hflow : globalFlow _ hv hc 1 = fun x : M ↦ mulInvariantExp Z • x := by
      simpa only [one_smul] using funext (globalFlow_fundamentalVectorField Z hv hc 1)
    have hX := h.isHamiltonianVectorField Z
    rw [InfinitesimalAction.fundamental_apply] at hX
    have hpres := hX.mpullback_globalFlow hσ ((h.contMDiff Z).of_le (by simp)) hc hv 1
    rw [hflow] at hpres
    apply Subtype.ext
    rwa [SmoothForm.coe_mpullback]
  have hmul {a b : G} (ha : P a) (hb : P b) : P (a * b) := by
    have he := SmoothForm.mpullback_mpullback (fun x : M ↦ b • x) (fun x : M ↦ a • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) b)
      (ContMDiffSMul.contMDiff_const_smul (I := I) a) σ
    rw [ha, hb] at he
    simpa only [P, Function.comp_def, ← mul_smul] using he.symm
  -- Exponential generation is an equality of subgroups. The carrier of the identity component
  -- subgroup is definitionally the connected component of the identity.
  change g ∈ Subgroup.connectedComponentOfOne G at hg
  rw [← closure_range_lieExp_eq_connectedComponentOfOne (I := I)] at hg
  refine Subgroup.closure_induction_left (p := fun a _ ↦ P a) ?_ ?_ ?_ hg
  · simpa only [lieExp_zero] using hexp 0
  · rintro _ ⟨X, rfl⟩ _ _ hy
    exact hmul (hexp X) hy
  · rintro _ ⟨X, rfl⟩ _ _ hy
    rw [← lieExp_neg]
    exact hmul (hexp (-X)) hy

end TauCeti
