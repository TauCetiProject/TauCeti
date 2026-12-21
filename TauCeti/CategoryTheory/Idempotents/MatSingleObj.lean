/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.Karoubi
public import TauCeti.CategoryTheory.Linear.Mat
public import TauCeti.CategoryTheory.Preadditive.Mat
public import TauCeti.CategoryTheory.Preadditive.SingleObj
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid

/-!
# The Karoubi envelope of the matrices over a ring

Let `R` be a ring. A morphism of `Mat_ (SingleObj R)` corresponds to a matrix over `R`, with
composition corresponding to matrix multiplication in function-composition order
(`CategoryTheory.Mat_.singleObjHomEquiv`). So an object of the Karoubi envelope
`Karoubi (Mat_ (SingleObj R))` is an idempotent matrix over `R`, and two objects are isomorphic
exactly when their idempotents are equivalent (`Matrix.IdempotentEquivalent`).

Hence the class of the idempotent identifies the isomorphism classes of objects with the monoid
`TauCeti.IdempotentMonoid R` of classes of idempotent matrices, and biproducts go to sums
(block sums of matrices).

For an algebra `R` over a commutative semiring `S`, the endomorphism algebra of an object `X` of
`Mat_ (SingleObj R)` is the matrix algebra `Matrix X.ι X.ι R`
(`CategoryTheory.Mat_.singleObjEndAlgEquiv`).

## Main results

* `CategoryTheory.Idempotents.Karoubi.nonempty_iso_iff_idempotentEquivalent`: `P ≅ Q` exactly when
  the idempotents of `P` and `Q` are equivalent.
* `CategoryTheory.Idempotents.Karoubi.idempotentClass`: the class of the idempotent of an object
  in `TauCeti.IdempotentMonoid R`, with `idempotentClass_eq_iff` (it classifies objects up to
  isomorphism), `idempotentClass_biprod` (biproducts add), `idempotentClass_eq_zero_iff` (it
  detects zero objects) and `idempotentClass_surjective`.
-/

public section

namespace CategoryTheory

open Limits Matrix TauCeti

universe u

variable {R : Type u} [Ring R]

namespace Mat_

variable (S : Type*) [CommSemiring S] [Algebra S R]

/-- **The endomorphism algebra of an object `X` of `Mat_ (SingleObj R)` is the matrix algebra
`Matrix X.ι X.ι R`**, through `Mat_.singleObjHomEquiv`. -/
def singleObjEndAlgEquiv (X : Mat_ (SingleObj R)) :
    End X ≃ₐ[S] Matrix X.ι X.ι R where
  toFun f := singleObjHomEquiv f.asHom
  invFun x := End.of (singleObjHomEquiv.symm x)
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp
  map_add' _ _ := by simp
  -- Scalars act entrywise on `Mat_ (SingleObj R)`, and on its entries as on `R`.
  map_smul' _ _ := by ext; simp

/-- `Mat_.singleObjEndAlgEquiv` sends an endomorphism to the matrix of its underlying morphism. -/
@[simp]
theorem singleObjEndAlgEquiv_apply (X : Mat_ (SingleObj R)) (f : End X) :
    singleObjEndAlgEquiv S X f = singleObjHomEquiv f.asHom :=
  (rfl)

/-- The inverse of `Mat_.singleObjEndAlgEquiv` sends a matrix to the endomorphism with that
matrix. -/
@[simp]
theorem singleObjEndAlgEquiv_symm_apply (X : Mat_ (SingleObj R)) (x : Matrix X.ι X.ι R) :
    (singleObjEndAlgEquiv S X).symm x = End.of (singleObjHomEquiv.symm x) :=
  (rfl)

end Mat_

namespace Idempotents.Karoubi

open Mat_

/-- The idempotent of an object of `Karoubi (Mat_ (SingleObj R))`, as a matrix. -/
abbrev matrix (P : Karoubi (Mat_ (SingleObj R))) : Matrix P.X.ι P.X.ι R :=
  singleObjHomEquiv P.p

theorem isIdempotentElem_matrix (P : Karoubi (Mat_ (SingleObj R))) :
    IsIdempotentElem (matrix P) := by
  rw [IsIdempotentElem, ← singleObjHomEquiv_comp, P.idem]

variable {P Q : Karoubi (Mat_ (SingleObj R))}

@[simp]
theorem matrix_mul_singleObjHomEquiv (f : P ⟶ Q) :
    matrix Q * singleObjHomEquiv f.f = singleObjHomEquiv f.f := by
  rw [← singleObjHomEquiv_comp, comp_p]

@[simp]
theorem singleObjHomEquiv_mul_matrix (f : P ⟶ Q) :
    singleObjHomEquiv f.f * matrix P = singleObjHomEquiv f.f := by
  rw [← singleObjHomEquiv_comp, p_comp]

/-- A morphism `P ⟶ Q` from a matrix `x` with `q * x * p = x`. -/
def homOfMatrix (x : Matrix Q.X.ι P.X.ι R) (h : matrix Q * x * matrix P = x) : P ⟶ Q :=
  ⟨singleObjHomEquiv.symm x, singleObjHomEquiv.injective <| by
    simpa only [singleObjHomEquiv_comp, AddEquiv.apply_symm_apply] using h⟩

@[simp]
theorem homOfMatrix_f (x : Matrix Q.X.ι P.X.ι R) (h : matrix Q * x * matrix P = x) :
    (homOfMatrix x h).f = singleObjHomEquiv.symm x :=
  (rfl)

@[simp]
theorem homOfMatrix_singleObjHomEquiv (f : P ⟶ Q)
    (h : matrix Q * singleObjHomEquiv f.f * matrix P = singleObjHomEquiv f.f) :
    homOfMatrix (singleObjHomEquiv f.f) h = f :=
  hom_ext _ _ (singleObjHomEquiv.symm_apply_apply f.f)

/-- **Objects of `Karoubi (Mat_ (SingleObj R))` are isomorphic exactly when their idempotents
are equivalent.** -/
theorem nonempty_iso_iff_idempotentEquivalent :
    Nonempty (P ≅ Q) ↔ IdempotentEquivalent (matrix P) (matrix Q) := by
  constructor
  · rintro ⟨e⟩
    refine (idempotentEquivalent_iff_exists_mul_eq (isIdempotentElem_matrix P)
      (isIdempotentElem_matrix Q)).2 ⟨singleObjHomEquiv e.inv.f, singleObjHomEquiv e.hom.f, ?_, ?_⟩
    · rw [← singleObjHomEquiv_comp, ← comp_f, e.hom_inv_id, id_f]
    · rw [← singleObjHomEquiv_comp, ← comp_f, e.inv_hom_id, id_f]
  · intro h
    obtain ⟨x, y, hxy, hyx, hex, hxf, hfy, hye⟩ := idempotentEquivalent_iff.1 h
    refine ⟨⟨homOfMatrix y (by rw [hfy, hye]), homOfMatrix x (by rw [hex, hxf]), ?_, ?_⟩⟩
    · exact hom_ext _ _ (by simp [← singleObjHomEquiv_symm_mul, hxy])
    · exact hom_ext _ _ (by simp [← singleObjHomEquiv_symm_mul, hyx])

/-- The idempotent of a biproduct is equivalent to the block sum of the idempotents of the
summands, through the inclusions and the projections. -/
theorem idempotentEquivalent_biprod :
    IdempotentEquivalent (matrix (P ⊞ Q)) (fromBlocks (matrix P) 0 0 (matrix Q)) := by
  refine (idempotentEquivalent_iff_exists_mul_eq (isIdempotentElem_matrix (P ⊞ Q))
    ((isIdempotentElem_matrix P).fromBlocks_zero₁₂_zero₂₁ (isIdempotentElem_matrix Q))).2
    ⟨fromCols (singleObjHomEquiv (biprod.inl : P ⟶ P ⊞ Q).f)
        (singleObjHomEquiv (biprod.inr : Q ⟶ P ⊞ Q).f),
      fromRows (singleObjHomEquiv (biprod.fst : P ⊞ Q ⟶ P).f)
        (singleObjHomEquiv (biprod.snd : P ⊞ Q ⟶ Q).f), ?_, ?_⟩
  · rw [fromCols_mul_fromRows]
    simpa only [add_def, map_add, comp_f, singleObjHomEquiv_comp, id_f] using
      congrArg (fun f : P ⊞ Q ⟶ P ⊞ Q ↦ singleObjHomEquiv f.f) biprod.total
  · rw [fromRows_mul_fromCols]
    simp only [← singleObjHomEquiv_comp, ← comp_f, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
      biprod.inr_snd, id_f, zero_def, map_zero]

variable (P) in
/-- The class of the idempotent of `P` in the monoid of classes of idempotent matrices. -/
noncomputable def idempotentClass : IdempotentMonoid R :=
  IdempotentMonoid.mk (matrix P) (isIdempotentElem_matrix P)

variable (P) in
theorem idempotentClass_def :
    idempotentClass P = IdempotentMonoid.mk (matrix P) (isIdempotentElem_matrix P) :=
  (rfl)

/-- **The class of the idempotent classifies the objects of `Karoubi (Mat_ (SingleObj R))` up to
isomorphism.** -/
theorem idempotentClass_eq_iff : idempotentClass P = idempotentClass Q ↔ Nonempty (P ≅ Q) := by
  rw [idempotentClass, idempotentClass, IdempotentMonoid.mk_eq_mk_iff,
    nonempty_iso_iff_idempotentEquivalent]

/-- **Biproducts add the classes.** -/
@[simp]
theorem idempotentClass_biprod :
    idempotentClass (P ⊞ Q) = idempotentClass P + idempotentClass Q := by
  rw [idempotentClass, idempotentClass, idempotentClass, IdempotentMonoid.mk_add_mk]
  exact IdempotentMonoid.mk_eq_mk idempotentEquivalent_biprod

/-- An object is zero exactly when its class is zero. -/
theorem idempotentClass_eq_zero_iff : idempotentClass P = 0 ↔ IsZero P := by
  rw [idempotentClass, IdempotentMonoid.mk_eq_zero_iff, IsZero.iff_id_eq_zero, hom_eq_zero_iff,
    id_f, ← map_zero singleObjHomEquiv]
  exact singleObjHomEquiv.injective.eq_iff

open scoped ZeroObject in
/-- The zero object has class `0`. -/
@[simp]
theorem idempotentClass_zero : idempotentClass (0 : Karoubi (Mat_ (SingleObj R))) = 0 :=
  idempotentClass_eq_zero_iff.2 (isZero_zero _)

/-- Every class of idempotent matrices is the class of an object. -/
theorem idempotentClass_surjective :
    Function.Surjective (idempotentClass : Karoubi (Mat_ (SingleObj R)) → IdempotentMonoid R) := by
  intro c
  induction c using IdempotentMonoid.ind with | mk n e he =>
  let X : Mat_ (SingleObj R) := ⟨Fin n, fun _ ↦ SingleObj.star R⟩
  refine ⟨⟨X, singleObjHomEquiv.symm e, ?_⟩, ?_⟩
  · rw [← singleObjHomEquiv_symm_mul, he.eq]
  · simp only [idempotentClass_def, matrix, AddEquiv.apply_symm_apply]

end Idempotents.Karoubi

end CategoryTheory
