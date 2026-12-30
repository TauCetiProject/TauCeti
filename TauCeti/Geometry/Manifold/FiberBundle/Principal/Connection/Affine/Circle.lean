/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Lie.MaurerCartan.Circle

/-!
# Connections on a circle bundle differ by a real one-form

The connection forms on a principal circle bundle `P` over `B` form an affine space over the
`u(1)`-valued one-forms on `B`
(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj`). The Lie algebra
`u(1)` is the real line `t ↦ t ξ`, for `ξ` the generator of `t ↦ exp (i t)`
(`TauCeti.realToCircleLieAlgebra`), so for two connection forms `A` and `A'` there is exactly
one real one-form `θ` on `B` with `A' = A + π^* (i θ)`
(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_eq_add_mpullback_proj_mapCoeff`). This is
the form in which connections on a determinant line are compared in the Seiberg–Witten equations.
Independently of any connection, `θ ↦ π^* (i θ)` is injective on the real forms of every degree
(`TauCeti.PrincipalBundle.mpullback_proj_mapCoeff_realToCircleLieAlgebra_injective`).

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §2.1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

section Injective

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]

/-- The real forms on the base embed into the `u(1)`-valued forms on the total space of a circle
bundle by `θ ↦ π^* (i θ)`. -/
theorem mpullback_proj_mapCoeff_realToCircleLieAlgebra_injective {k : ℕ} :
    Function.Injective fun θ : SmoothForm IB B ℝ k ↦
      SmoothForm.mpullback _ (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ) := by
  have hsub := ManifoldTotalSpace.isSubmersion_proj ∞ Circle P IB (𝓡 1)
  refine (SmoothForm.mpullback_injective_of_surjective hsub.contMDiff
    (ManifoldTotalSpace.proj_surjective Circle P) (hsub.surjective_mfderiv (by simp))).comp
    (SmoothForm.mapCoeff_injective ?_)
  rw [realToCircleLieAlgebra_eq_coe_circleGroupLieAlgebraEquiv_symm]
  exact circleGroupLieAlgebraEquiv.symm.injective

end Injective

namespace IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)]
  {A A' : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}

/-- **Two circle connections differ by a real one-form.** For connection forms `A` and `A'` on a
principal circle bundle over a boundaryless base there is exactly one real one-form `θ` on the base
with `A' = A + π^* (i θ)`, where `i θ` is the `u(1)`-valued one-form `θ ξ`, `ξ` the generator of
`t ↦ exp (i t)` (`TauCeti.realToCircleLieAlgebra`). -/
theorem existsUnique_eq_add_mpullback_proj_mapCoeff (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') :
    ∃! θ : SmoothForm IB B ℝ 1,
      A' = A + SmoothForm.mpullback _
        (ManifoldTotalSpace.contMDiff_proj ∞ Circle P IB (𝓡 1))
        (SmoothForm.mapCoeff realToCircleLieAlgebra θ) := by
  let κ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := circleGroupLieAlgebraEquiv
  have h₁ : realToCircleLieAlgebra.comp κ = .id ℝ _ := by
    rw [realToCircleLieAlgebra_eq_coe_circleGroupLieAlgebraEquiv_symm]
    exact circleGroupLieAlgebraEquiv.coe_symm_comp_coe
  have h₂ : κ.comp realToCircleLieAlgebra = .id ℝ _ := by
    rw [realToCircleLieAlgebra_eq_coe_circleGroupLieAlgebraEquiv_symm]
    exact circleGroupLieAlgebraEquiv.coe_comp_coe_symm
  obtain ⟨a, ha, huniq⟩ := hA.existsUnique_eq_add_mpullback_proj hA'
  refine ⟨SmoothForm.mapCoeff κ a, ?_, fun θ hθ ↦ ?_⟩
  · beta_reduce
    rwa [SmoothForm.mapCoeff_mapCoeff, h₁, SmoothForm.mapCoeff_id, LinearMap.id_apply]
  · rw [← huniq _ hθ, SmoothForm.mapCoeff_mapCoeff, h₂, SmoothForm.mapCoeff_id,
      LinearMap.id_apply]

end IsConnectionForm

end TauCeti.PrincipalBundle
