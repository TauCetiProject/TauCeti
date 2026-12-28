/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Exact central forms against the parallel sections of the central local system

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group,
possibly disconnected, over a closed oriented manifold `B` of dimension `n + 1`, and let `κ` be a
bilinear form on the Lie algebra `𝔨` invariant under the adjoint action. The parallel sections
`ξ ∈ H⁰(B; 𝔷_P)` of the flat bundle `𝔷_P = P ×_Ad 𝔷` are the closed central zero-forms. This file
shows that the exact central top forms pair to zero with them under integration
(`TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`): if
`η = d^𝔷 a`, then `κ(η, ξ) = d κ(a, ξ)` since `dξ = 0`, and Stokes' theorem applies.

For a symmetric nondegenerate `κ`, the converse, that a central top form pairing to zero with
every parallel section of `𝔷_P` is exact, is twisted Poincaré duality for `𝔷_P`; it is proved in
`TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Duality`.

## Main results

* `TauCeti.PrincipalBundle.integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms`: exact
  central top forms annihilate `H⁰(B; 𝔷_P)`.
-/

public section

noncomputable section

open Bundle Function Manifold
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B] [T2Space B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

/-- **The exact central top forms annihilate the parallel sections of `𝔷_P`**: on a closed
oriented manifold of dimension `n + 1`, `∫_B κ(η, ξ) = 0` for an exact central `(n + 1)`-form `η`
and a section `ξ ∈ H⁰(B; 𝔷_P)`. -/
theorem integralTopFormₗ_adPairing_eq_zero_of_mem_adCenterExactForms {n : ℕ}
    (o : Manifold.Orientation IB B (Fin (n + 1))) {η : adTensorialForms G P IB IG (n + 1)}
    (hη : η ∈ adCenterExactForms G P IB IG (n + 1)) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ adCenterClosedForms G P IB IG 0) :
    SmoothForm.integralTopFormₗ o (adPairing κ hκ η ξ) = 0 := by
  obtain ⟨b, hb⟩ := mem_adCenterExactForms.1 hη
  -- On the total space, `κ(d a ∧ ξ) = d κ(a ∧ ξ)` for `a = p_𝔷 b`, as `dξ = 0`.
  have h : adPairing κ hκ η ξ =
      mextDerivₗ IB (n + 0) (adPairing κ hκ (adCenterProjection G P IB IG n b) ξ) := by
    refine (eq_adPairing_iff.2 ?_).symm
    rw [← SmoothForm.mextDerivₗ_mpullback _ _ (n + 0), mpullback_proj_adPairing,
      SmoothForm.mextDerivₗ_wedgeWith, (mem_adCenterClosedForms.1 hξ).2, hb]
    simp only [Nat.add_zero, LinearEquiv.cast_refl, LinearEquiv.refl_apply, map_zero, smul_zero,
      add_zero]
  rw [h]
  exact SmoothForm.integralTopFormₗ_mextDerivₗ_eq_zero o _

end TauCeti.PrincipalBundle
