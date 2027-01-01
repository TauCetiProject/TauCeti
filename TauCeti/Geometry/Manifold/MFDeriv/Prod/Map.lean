/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The components of the derivatives of product maps and slices

`TauCeti.Manifold.mfderiv_prodMap_apply` computes the derivative of `Prod.map f g` on a tangent
vector of `M × N` given by its two components. This file states the same formula for an arbitrary
tangent vector of `M × N`, in terms of the components of the vector and of its image. It also gives
the components of the derivative of the slice inclusion `z ↦ (x, z)`.

## Main results

* `TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMap_apply`: the components of
  `d(f × g) v` are `df v₁` and `dg v₂`.
* `TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prod_right_apply`: the components of
  `d(z ↦ (x, z)) v` are `0` and `v`.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']

/-- The components of the image of a tangent vector `v` of `M × N` under the differential of a
product map `f × g` are the images of the components of `v` under the differentials of `f` and
`g`. -/
theorem tangentSpaceProdEquiv_mfderiv_prodMap_apply {f : M → M'} {g : N → N'} {p : M × N}
    (hf : MDifferentiableAt I I' f p.1) (hg : MDifferentiableAt J J' g p.2)
    (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv (Prod.map f g p)
        (mfderiv (I.prod J) (I'.prod J') (Prod.map f g) p v) =
      (mfderiv I I' f p.1 (tangentSpaceProdEquiv p v).1,
        mfderiv J J' g p.2 (tangentSpaceProdEquiv p v).2) := by
  have h := mfderiv_prodMap_apply hf hg (tangentSpaceProdEquiv p v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact (congrArg _ h).trans (ContinuousLinearEquiv.apply_symm_apply _ _)

/-- The components of the image of a tangent vector `v` of `N` under the differential of the slice
inclusion `z ↦ (x, z)` are `0` and `v`. -/
theorem tangentSpaceProdEquiv_mfderiv_prod_right_apply (x : M) (y : N) (v : TangentSpace J y) :
    tangentSpaceProdEquiv (x, y) (mfderiv J (I.prod J) (fun z ↦ (x, z)) y v) =
      ((0 : TangentSpace I x), v) := by
  rw [tangentSpaceProdEquiv_apply, mfderiv_prod_right_apply]

end TauCeti.Manifold
