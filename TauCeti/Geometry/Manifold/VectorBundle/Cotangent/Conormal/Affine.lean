/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Conormal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.ModelSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Conormal sets of affine subspaces

For normed spaces `F` and `E`, a continuous linear map `L : F →L[𝕜] E` and a point `x : E`, the
affine map `q ↦ x + L q` has differential `L` at every point. So, in the global coordinates
`T*E ≃ E × (E →L[𝕜] 𝕜)` (`TauCeti.CotangentBundle.modelSpaceDiffeomorph`), its conormal set is
the product of its image, the affine subspace `x + L(F)`, with the covectors vanishing on the image
of `L` (`TauCeti.CotangentBundle.image_modelSpaceDiffeomorph_conormal_const_add`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11.
-/

public section

open Bundle Set
open scoped Manifold

namespace TauCeti.CotangentBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A covector `p` at `y` is conormal to the affine map `q ↦ x + L q` exactly when `y` lies in its
image and `p` vanishes on the image of `L`, read in the global coordinates
`T*E ≃ E × (E →L[𝕜] 𝕜)`. -/
theorem mem_conormal_const_add_iff (x : E) (L : F →L[𝕜] E) {w : CotangentBundle 𝓘(𝕜, E) E} :
    w ∈ conormal 𝓘(𝕜, F) 𝓘(𝕜, E) (fun q ↦ x + L q) ↔
      w.proj ∈ range (fun q ↦ x + L q) ∧ (modelSpaceDiffeomorph E w).2 ∘L L = 0 := by
  have hd (q : F) (v : TangentSpace 𝓘(𝕜, F) q) :
      mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) (fun q ↦ x + L q) q v = L v :=
    (L.hasFDerivAt.const_add x).mfderiv_apply v
  rcases w with ⟨y, ξ⟩
  rw [mem_conormal_iff, modelSpaceDiffeomorph_apply]
  dsimp only
  constructor
  · rintro ⟨q, rfl, h⟩
    refine ⟨⟨q, rfl⟩, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have := congr($h ((NormedSpace.fromTangentSpace q).symm v))
    rwa [ContinuousLinearMap.comp_apply, hd, NormedSpace.fromTangentSpace_symm_apply] at this
  · rintro ⟨⟨q, rfl⟩, h⟩
    refine ⟨q, rfl, ContinuousLinearMap.ext fun v ↦ ?_⟩
    rw [ContinuousLinearMap.comp_apply, hd]
    exact congr($h v)

/-- **The conormal set of an affine subspace.** In the global coordinates
`T*E ≃ E × (E →L[𝕜] 𝕜)`, the conormal set of the affine map `q ↦ x + L q` is the product of the
affine subspace `x + L(F)` with the covectors vanishing on the image of `L`. -/
@[simp]
theorem image_modelSpaceDiffeomorph_conormal_const_add (x : E) (L : F →L[𝕜] E) :
    modelSpaceDiffeomorph E '' conormal 𝓘(𝕜, F) 𝓘(𝕜, E) (fun q ↦ x + L q) =
      range (fun q ↦ x + L q) ×ˢ {ξ : E →L[𝕜] 𝕜 | ξ ∘L L = 0} := by
  ext w
  rw [(modelSpaceDiffeomorph E).image_eq_preimage_symm, mem_preimage, mem_conormal_const_add_iff,
    Diffeomorph.apply_symm_apply, modelSpaceDiffeomorph_symm_apply, mem_prod]
  -- The base point of the covector `(w.1, w.2)` is `w.1`, and membership in a set-builder set is
  -- its defining predicate.
  exact Iff.rfl

end TauCeti.CotangentBundle
