/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Enlarging totally isotropic subspaces of a reflexive form

A submodule `W` is totally isotropic for a bilinear form `B` when `W ≤ B.orthogonal W`. This file
records how such a `W` interacts with a single vector `v ⊥ W`. For a reflexive form, if `v` is
itself isotropic then `W + R v` is again totally isotropic; for an alternating form this is
`LinearMap.BilinForm.IsAlt.sup_span_singleton_le_orthogonal`. If instead `B v v ≠ 0`, over a
field, the line `K v` splits off the orthogonal complement:
`(W + K v)ᗮ + K v = Wᗮ`. In particular, when `dim Wᗮ ≥ dim W + 2`, the totally isotropic `W` is a
proper subspace of `(W + K v)ᗮ`, which is the room needed to look for a second vector there.

These are the linear-algebra steps of building an invariant maximal isotropic subspace for a
symmetric form one vector at a time.

## Main declarations

* `LinearMap.BilinForm.IsRefl.sup_span_singleton_le_orthogonal`: adjoining an isotropic vector
  orthogonal to a totally isotropic submodule keeps it totally isotropic.
* `LinearMap.BilinForm.orthogonal_sup_span_singleton_sup_span_singleton`: a non-isotropic
  `v ⊥ W` splits `Wᗮ` as `(W + K v)ᗮ + K v`.
* `LinearMap.BilinForm.IsRefl.lt_orthogonal_sup_span_singleton`: a totally isotropic `W` with
  `dim W + 2 ≤ dim Wᗮ` is a proper subspace of `(W + K v)ᗮ` for a non-isotropic `v ⊥ W`.
-/

public section

namespace LinearMap.BilinForm

open Module Submodule

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}

/-- Adjoining an isotropic vector orthogonal to a totally isotropic submodule keeps it totally
isotropic, for a reflexive form. No nondegeneracy or characteristic assumption is needed. -/
theorem IsRefl.sup_span_singleton_le_orthogonal (hB : B.IsRefl) {W : Submodule R M}
    (hW : W ≤ B.orthogonal W) {v : M} (hv : v ∈ B.orthogonal W) (hvv : B v v = 0) :
    W ⊔ R ∙ v ≤ B.orthogonal (W ⊔ R ∙ v) := by
  have hspan : R ∙ v ≤ B.orthogonal W := span_le.mpr (by simpa using hv)
  rw [orthogonal, orthogonalBilin_sup, orthogonalBilin_span_singleton]
  refine sup_le (le_inf hW fun w hw ↦ hB _ _ (hv w hw)) (le_inf hspan ?_)
  exact span_le.mpr (by simpa using hvv)

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- A non-isotropic vector `v ⊥ W` splits the orthogonal complement of `W`: every vector
orthogonal to `W` is a multiple of `v` plus a vector orthogonal to `W + K v`. No symmetry of the
form is needed. -/
theorem orthogonal_sup_span_singleton_sup_span_singleton {W : Submodule K V} {v : V}
    (hv : v ∈ B.orthogonal W) (hvv : B v v ≠ 0) :
    B.orthogonal (W ⊔ K ∙ v) ⊔ K ∙ v = B.orthogonal W := by
  have hspan : K ∙ v ≤ B.orthogonal W := span_le.mpr (by simpa using hv)
  have hsup : B.orthogonal (W ⊔ K ∙ v) = B.orthogonal W ⊓ B.orthogonal (K ∙ v) :=
    orthogonalBilin_sup _ _
  rw [hsup, inf_sup_assoc_of_le _ hspan, sup_comm, span_singleton_sup_orthogonal_eq_top hvv,
    inf_top_eq]

/-- If `v ⊥ W` is not isotropic and `dim W + 2 ≤ dim Wᗮ`, then a totally isotropic `W` is a
proper subspace of `(W + K v)ᗮ`, for a reflexive form on a finite-dimensional space. -/
theorem IsRefl.lt_orthogonal_sup_span_singleton [FiniteDimensional K V] (hB : B.IsRefl)
    {W : Submodule K V} (hW : W ≤ B.orthogonal W) {v : V} (hv : v ∈ B.orthogonal W)
    (hvv : B v v ≠ 0) (hdim : finrank K W + 2 ≤ finrank K (B.orthogonal W)) :
    W < B.orthogonal (W ⊔ K ∙ v) := by
  refine lt_of_le_of_ne ?_ fun h ↦ ?_
  · rw [orthogonal, orthogonalBilin_sup, orthogonalBilin_span_singleton]
    exact le_inf hW fun w hw ↦ hB _ _ (hv w hw)
  · have h₁ := finrank_add_le_finrank_add_finrank (B.orthogonal (W ⊔ K ∙ v)) (K ∙ v)
    rw [orthogonal_sup_span_singleton_sup_span_singleton hv hvv, ← h,
      finrank_span_singleton fun h0 ↦ hvv (by simp [h0])] at h₁
    omega

end Field

end LinearMap.BilinForm
