/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.LinearMap

/-!
# The central projection of the adjoint bundle

Let `P → M` be a principal bundle whose structure group `G` is a compact Lie group with Lie algebra
`𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, and let `p_𝔷` be the projection onto the centre. It commutes with the adjoint
action (`TauCeti.Lie.AdjointModule.centerProjection_smul`), so it induces a smooth idempotent
endomorphism `[p, X] ↦ [p, p_𝔷 X]` of the adjoint bundle `ad(P) = P ×_G 𝔤`.

No connection is involved here. That this endomorphism is parallel for the connections induced by
connection forms on `P`, and its action on harmonic forms, are in
`TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.CenterProjection`.

## Main definitions

* `TauCeti.AdjointBundle.centerProjection`: the central projection of `ad(P)`.

## Main results

* `TauCeti.AdjointBundle.contMDiff_centerProjection`: the central projection is a smooth section of
  `Hom(ad(P), ad(P))`.
* `TauCeti.AdjointBundle.contMDiff_postcomp_centerProjection`: composition with it is a smooth
  endomorphism of `Hom(TM, ad(P))`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff
open TauCeti.Lie (AdjointModule)

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {M : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]

namespace AdjointBundle

open AssociatedBundle

variable (IG G P) in
/-- The **central projection of the adjoint bundle** `ad(P) = P ×_G 𝔤` of a principal bundle with
compact structure group: the bundle map `[p, X] ↦ [p, p_𝔷 X]`
(`TauCeti.AdjointBundle.centerProjection_mk`), whose image is the flat bundle `P ×_G 𝔷`. -/
def centerProjection (x : M) : AdjointBundle IG G P x →L[ℝ] AdjointBundle IG G P x :=
  continuousLinearMap (AdjointModule.centerProjection IG G) AdjointModule.centerProjection_smul x

/-- The central projection of the adjoint bundle is the linear map of associated bundles induced by
the central projection of the adjoint module. -/
theorem centerProjection_def (x : M) :
    centerProjection IG G P x = continuousLinearMap (AdjointModule.centerProjection IG G)
      AdjointModule.centerProjection_smul x :=
  (rfl)

@[simp]
theorem centerProjection_mk {x : M} (p : P x) (X : AdjointModule IG G) :
    centerProjection IG G P x (mk G p X) = mk G p (AdjointModule.centerProjection IG G X) :=
  continuousLinearMap_mk _ _ p X

/-- The central projection of the adjoint bundle is idempotent. -/
@[simp]
theorem centerProjection_centerProjection {x : M} (v : AdjointBundle IG G P x) :
    centerProjection IG G P x (centerProjection IG G P x v) = centerProjection IG G P x v := by
  obtain ⟨p, X, rfl⟩ := exists_mk v
  rw [centerProjection_mk, centerProjection_mk, AdjointModule.centerProjection_centerProjection]

variable (IB IG G P) in
/-- The central projection of the adjoint bundle is a `C^n` section of `Hom(ad(P), ad(P))`, for
every `n`. -/
theorem contMDiff_centerProjection {n : ℕ∞ω} :
    ContMDiff IB (IB.prod 𝓘(ℝ, AdjointModule IG G →L[ℝ] AdjointModule IG G)) n
      (fun x : M ↦ TotalSpace.mk' (AdjointModule IG G →L[ℝ] AdjointModule IG G)
        (E := fun x : M ↦ AdjointBundle IG G P x →L[ℝ] AdjointBundle IG G P x) x
        (centerProjection IG G P x)) :=
  contMDiff_continuousLinearMap _ _

variable (IB IG G P) in
/-- Composition with the central projection of the adjoint bundle is a smooth endomorphism of the
bundle `Hom(TM, ad(P))`. -/
theorem contMDiff_postcomp_centerProjection [FiniteDimensional ℝ EB] [IsManifold IB ∞ M] :
    ContMDiff IB (IB.prod 𝓘(ℝ, (EB →L[ℝ] AdjointModule IG G) →L[ℝ] EB →L[ℝ] AdjointModule IG G)) ∞
      (fun x : M ↦ TotalSpace.mk' ((EB →L[ℝ] AdjointModule IG G) →L[ℝ] EB →L[ℝ] AdjointModule IG G)
        (E := fun x : M ↦ (TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
          TangentSpace IB x →L[ℝ] AdjointBundle IG G P x) x
        ((centerProjection IG G P x).postcomp (TangentSpace IB x))) :=
  (contMDiff_hom_bundle_iff _).2 <| contMDiff_clm_bundle_postcomp (centerProjection IG G P) <|
    (contMDiff_hom_bundle_iff _).1 (contMDiff_centerProjection IB IG G P)

end AdjointBundle

end TauCeti
