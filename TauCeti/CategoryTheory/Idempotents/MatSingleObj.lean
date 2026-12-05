/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Mat
public import TauCeti.LinearAlgebra.Matrix.Idempotent.Monoid

/-!
# The Karoubi envelope of the matrices over a commutative ring

Let `R` be a commutative ring. A morphism of `Mat_ (SingleObj R)` is a matrix over `R`, and
composition is matrix multiplication (`CategoryTheory.Mat_.singleObjHomEquiv`). So an object of
the Karoubi envelope `Karoubi (Mat_ (SingleObj R))` is an idempotent matrix over `R`, and two
objects are isomorphic exactly when their idempotents are equivalent
(`Matrix.IdempotentEquivalent`).

Hence the class of the idempotent identifies the isomorphism classes of objects with the monoid
`TauCeti.IdempotentMonoid R` of classes of idempotent matrices, and biproducts go to sums
(block sums of matrices).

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

variable {R : Type u} [CommRing R]

namespace Mat_

/-- A morphism of `Mat_ (SingleObj R)` is a matrix over `R`: the morphisms of `SingleObj R` are
the elements of `R`. -/
@[expose] def singleObjHomEquiv {X Y : Mat_ (SingleObj R)} : (X ⟶ Y) ≃ Matrix X.ι Y.ι R :=
  Equiv.refl _

/-- Composition in `Mat_ (SingleObj R)` is matrix multiplication, since `R` is commutative. -/
theorem singleObjHomEquiv_comp {X Y Z : Mat_ (SingleObj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleObjHomEquiv (f ≫ g) = singleObjHomEquiv f * singleObjHomEquiv g := by
  ext i k
  -- In `SingleObj R`, `a ≫ b = b * a`.
  change ∑ j, g j k * f i j = ∑ j, f i j * g j k
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem singleObjHomEquiv_add {X Y : Mat_ (SingleObj R)} (f g : X ⟶ Y) :
    singleObjHomEquiv (f + g) = singleObjHomEquiv f + singleObjHomEquiv g :=
  (rfl)

theorem singleObjHomEquiv_zero {X Y : Mat_ (SingleObj R)} :
    singleObjHomEquiv (0 : X ⟶ Y) = 0 :=
  (rfl)

end Mat_

namespace Idempotents.Karoubi

open Mat_

/-- `Karoubi (Mat_ (SingleObj R))` has binary biproducts, as it has finite biproducts. -/
instance hasBinaryBiproducts_mat_singleObj : HasBinaryBiproducts (Karoubi (Mat_ (SingleObj R))) :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The idempotent of an object of `Karoubi (Mat_ (SingleObj R))`, as a matrix. -/
abbrev matrix (P : Karoubi (Mat_ (SingleObj R))) : Matrix P.X.ι P.X.ι R :=
  singleObjHomEquiv P.p

theorem isIdempotentElem_matrix (P : Karoubi (Mat_ (SingleObj R))) :
    IsIdempotentElem (matrix P) := by
  rw [IsIdempotentElem, ← singleObjHomEquiv_comp, P.idem]

variable {P Q S : Karoubi (Mat_ (SingleObj R))}

theorem singleObjHomEquiv_comp_f (f : P ⟶ Q) (g : Q ⟶ S) :
    singleObjHomEquiv (f ≫ g).f = singleObjHomEquiv f.f * singleObjHomEquiv g.f :=
  singleObjHomEquiv_comp _ _

theorem matrix_mul_singleObjHomEquiv (f : P ⟶ Q) :
    matrix P * singleObjHomEquiv f.f = singleObjHomEquiv f.f := by
  rw [← singleObjHomEquiv_comp, p_comp]

theorem singleObjHomEquiv_mul_matrix (f : P ⟶ Q) :
    singleObjHomEquiv f.f * matrix Q = singleObjHomEquiv f.f := by
  rw [← singleObjHomEquiv_comp, comp_p]

/-- A morphism `P ⟶ Q` from a matrix `x` with `e x = x = x f`. -/
def homOfMatrix (x : Matrix P.X.ι Q.X.ι R) (h₁ : matrix P * x = x) (h₂ : x * matrix Q = x) :
    P ⟶ Q :=
  ⟨singleObjHomEquiv.symm x, by
    apply singleObjHomEquiv.injective
    simp only [singleObjHomEquiv_comp, Equiv.apply_symm_apply]
    rw [h₂]
    exact h₁⟩

@[simp]
theorem singleObjHomEquiv_homOfMatrix_f (x : Matrix P.X.ι Q.X.ι R) (h₁ : matrix P * x = x)
    (h₂ : x * matrix Q = x) : singleObjHomEquiv (homOfMatrix x h₁ h₂).f = x :=
  Equiv.apply_symm_apply _ _

/-- **Objects of `Karoubi (Mat_ (SingleObj R))` are isomorphic exactly when their idempotents
are equivalent.** -/
theorem nonempty_iso_iff_idempotentEquivalent :
    Nonempty (P ≅ Q) ↔ IdempotentEquivalent (matrix P) (matrix Q) := by
  constructor
  · rintro ⟨e⟩
    refine idempotentEquivalent_iff.2 ⟨singleObjHomEquiv e.hom.f, singleObjHomEquiv e.inv.f, ?_, ?_,
      matrix_mul_singleObjHomEquiv _, singleObjHomEquiv_mul_matrix _,
      matrix_mul_singleObjHomEquiv _, singleObjHomEquiv_mul_matrix _⟩
    · rw [← singleObjHomEquiv_comp_f, e.hom_inv_id, id_f]
    · rw [← singleObjHomEquiv_comp_f, e.inv_hom_id, id_f]
  · intro h
    obtain ⟨x, y, hxy, hyx, hex, hxf, hfy, hye⟩ := idempotentEquivalent_iff.1 h
    refine ⟨⟨homOfMatrix x hex hxf, homOfMatrix y hfy hye, ?_, ?_⟩⟩ <;>
      refine hom_ext _ _ (singleObjHomEquiv.injective ?_) <;>
      rwa [singleObjHomEquiv_comp_f, singleObjHomEquiv_homOfMatrix_f,
        singleObjHomEquiv_homOfMatrix_f, id_f]

/-- The idempotent of a biproduct is equivalent to the block sum of the idempotents of the
summands, through the projections and the inclusions. -/
theorem idempotentEquivalent_biprod :
    IdempotentEquivalent (matrix (P ⊞ Q)) (fromBlocks (matrix P) 0 0 (matrix Q)) := by
  have h (f : P ⊞ Q ⟶ P ⊞ Q) (g : P ⊞ Q ⟶ P ⊞ Q) (h : f + g = 𝟙 _) :
      singleObjHomEquiv f.f + singleObjHomEquiv g.f = matrix (P ⊞ Q) := by
    rw [← singleObjHomEquiv_add]
    change singleObjHomEquiv (f + g).f = _
    rw [h, id_f]
  have hc {X Y Z : Karoubi (Mat_ (SingleObj R))} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
      (hfg : f ≫ g = h) : singleObjHomEquiv f.f * singleObjHomEquiv g.f = singleObjHomEquiv h.f :=
    by rw [← singleObjHomEquiv_comp_f, hfg]
  refine idempotentEquivalent_iff.2 ⟨fromCols (singleObjHomEquiv (biprod.fst : P ⊞ Q ⟶ P).f)
      (singleObjHomEquiv (biprod.snd : P ⊞ Q ⟶ Q).f),
    fromRows (singleObjHomEquiv (biprod.inl : P ⟶ P ⊞ Q).f)
      (singleObjHomEquiv (biprod.inr : Q ⟶ P ⊞ Q).f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fromCols_mul_fromRows, hc rfl, hc rfl]
    exact h _ _ biprod.total
  · rw [fromRows_mul_fromCols, hc biprod.inl_fst, hc biprod.inl_snd, hc biprod.inr_fst,
      hc biprod.inr_snd, id_f, id_f]
    rfl
  · rw [mul_fromCols, matrix_mul_singleObjHomEquiv, matrix_mul_singleObjHomEquiv]
  · rw [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
      singleObjHomEquiv_mul_matrix, singleObjHomEquiv_mul_matrix]
  · rw [fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add,
      matrix_mul_singleObjHomEquiv, matrix_mul_singleObjHomEquiv]
  · rw [fromRows_mul, singleObjHomEquiv_mul_matrix, singleObjHomEquiv_mul_matrix]

variable (P) in
/-- The class of the idempotent of `P` in the monoid of classes of idempotent matrices. -/
noncomputable def idempotentClass : IdempotentMonoid R :=
  IdempotentMonoid.mk (matrix P) (isIdempotentElem_matrix P)

/-- **The class of the idempotent classifies the objects of `Karoubi (Mat_ (SingleObj R))` up to
isomorphism.** -/
theorem idempotentClass_eq_iff : idempotentClass P = idempotentClass Q ↔ Nonempty (P ≅ Q) := by
  rw [idempotentClass, idempotentClass, IdempotentMonoid.mk_eq_mk_iff,
    nonempty_iso_iff_idempotentEquivalent]

/-- **Biproducts add the classes.** -/
theorem idempotentClass_biprod :
    idempotentClass (P ⊞ Q) = idempotentClass P + idempotentClass Q := by
  rw [idempotentClass, idempotentClass, idempotentClass, IdempotentMonoid.mk_add_mk]
  exact IdempotentMonoid.mk_eq_mk idempotentEquivalent_biprod

/-- An object is zero exactly when its class is zero. -/
theorem idempotentClass_eq_zero_iff : idempotentClass P = 0 ↔ IsZero P := by
  rw [idempotentClass, IdempotentMonoid.mk_eq_zero_iff, IsZero.iff_id_eq_zero, hom_eq_zero_iff,
    id_f, ← singleObjHomEquiv_zero]
  exact singleObjHomEquiv.injective.eq_iff

/-- Every class of idempotent matrices is the class of an object. -/
theorem idempotentClass_surjective :
    Function.Surjective (idempotentClass : Karoubi (Mat_ (SingleObj R)) → IdempotentMonoid R) := by
  intro c
  induction c using IdempotentMonoid.ind with | mk n e he =>
  let X : Mat_ (SingleObj R) := ⟨Fin n, fun _ ↦ SingleObj.star R⟩
  refine ⟨⟨X, singleObjHomEquiv.symm e, ?_⟩, rfl⟩
  apply singleObjHomEquiv.injective
  rw [singleObjHomEquiv_comp, Equiv.apply_symm_apply, he.eq]

end Idempotents.Karoubi

end CategoryTheory
