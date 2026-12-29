/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Preadditive.BiproductEnd.Matrix

/-!
# Endomorphisms of orthogonal sums with repeated summands

Let an object `X` of a preadditive dagger category be the orthogonal sum of `n k` copies of `t k`,
for a finite family `t` with no nonzero arrows between distinct members. The matrix form of the
endomorphism ring of a biproduct (`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix`)
is then compatible with the dagger: `End X` is isomorphic, as a star algebra, to the product over
`k` of the matrix algebras `Matrix (n k) (n k) (End (t k))` with the conjugate transpose
(`TauCeti.IsOrthogonalSum.endStarAlgEquivPiMatrix`). Its underlying ring isomorphism is the one for
the bicone of the orthogonal sum (`TauCeti.IsOrthogonalSum.toRingEquiv_endStarAlgEquivPiMatrix`).
-/

public noncomputable section

open CategoryTheory Limits TauCeti

variable {C : Type*} [Category C] [Preadditive C] [DaggerCategory C]
variable {κ : Type*} [Fintype κ] {n : κ → Type*} [∀ k, Fintype (n k)] {t : κ → C}

/-- For an orthogonal bicone, `CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix` sends
the dagger of an endomorphism to the conjugate transposes of its matrices. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix_star
    {b : Bicone fun p : Σ k, n k ↦ t p.1} (hb : b.IsBilimit) (hbo : b.IsOrthogonal)
    (o : HomOrthogonal t) (φ : End b.pt) :
    hb.endRingEquivPiMatrix o (star φ) = star (hb.endRingEquivPiMatrix o φ) := by
  ext k i j
  simp only [Pi.star_apply, Matrix.star_apply, End.star_asHom, endRingEquivPiMatrix_apply_asHom,
    dagger_comp, hbo.dagger_π, hbo.dagger_ι, Category.assoc]

namespace TauCeti.IsOrthogonalSum

variable {X : C} {v : ∀ p : Σ k, n k, t p.1 ⟶ X}
variable (R : Type*) [CommSemiring R] [Linear R C]

/-- **Matrix form of the endomorphism star algebra of an orthogonal sum.** Let `X` be the
orthogonal sum of `n k` copies of `t k` for each `k`, with no nonzero arrows between `t k` and
`t l` for `k ≠ l`. Then `End X` is the product of the matrix algebras
`Matrix (n k) (n k) (End (t k))` as a star algebra. The entry at `(i, j)` of the matrix of `a` at
`k` is `v ⟨k, j⟩ ≫ a ≫ dagger (v ⟨k, i⟩)`, in operator order `v_i† a v_j`. -/
def endStarAlgEquivPiMatrix (h : IsOrthogonalSum v) (o : HomOrthogonal t) :
    End X ≃⋆ₐ[R] ∀ k, Matrix (n k) (n k) (End (t k)) where
  __ := h.isBilimitBicone.endRingEquivPiMatrix o
  map_star' := h.isBilimitBicone.endRingEquivPiMatrix_star h.isOrthogonal_bicone o
  map_smul' := h.isBilimitBicone.endRingEquivPiMatrix_smul o

/-- The underlying ring isomorphism of `TauCeti.IsOrthogonalSum.endStarAlgEquivPiMatrix` is
`CategoryTheory.Limits.Bicone.IsBilimit.endRingEquivPiMatrix` for the bicone of the orthogonal
sum. -/
@[simp]
theorem toRingEquiv_endStarAlgEquivPiMatrix (h : IsOrthogonalSum v) (o : HomOrthogonal t) :
    (h.endStarAlgEquivPiMatrix R o).toRingEquiv = h.isBilimitBicone.endRingEquivPiMatrix o :=
  (rfl)

/-- The entry at `(i, j)` of the matrix at `k` of an endomorphism `a` under
`TauCeti.IsOrthogonalSum.endStarAlgEquivPiMatrix` is `v ⟨k, j⟩ ≫ a ≫ dagger (v ⟨k, i⟩)`. -/
@[simp]
theorem endStarAlgEquivPiMatrix_apply_asHom (h : IsOrthogonalSum v) (o : HomOrthogonal t)
    (a : End X) (k : κ) (i j : n k) :
    (h.endStarAlgEquivPiMatrix R o a k i j).asHom =
      v ⟨k, j⟩ ≫ a.asHom ≫ dagger (v ⟨k, i⟩) :=
  h.isBilimitBicone.endRingEquivPiMatrix_apply_asHom o a k i j

/-- The endomorphism with given matrices `M k` is the sum of the composites
`dagger (v ⟨k, j⟩) ≫ M k i j ≫ v ⟨k, i⟩`. -/
@[simp]
theorem endStarAlgEquivPiMatrix_symm_apply_asHom (h : IsOrthogonalSum v) (o : HomOrthogonal t)
    (M : ∀ k, Matrix (n k) (n k) (End (t k))) :
    ((h.endStarAlgEquivPiMatrix R o).symm M).asHom =
      ∑ k, ∑ i, ∑ j, dagger (v ⟨k, j⟩) ≫ (M k i j).asHom ≫ v ⟨k, i⟩ :=
  h.isBilimitBicone.endRingEquivPiMatrix_symm_apply_asHom o M

end TauCeti.IsOrthogonalSum
