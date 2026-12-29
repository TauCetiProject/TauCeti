/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Group.Conj
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# The elliptic conjugacy classes of `GL₂` over a field

An element of `GL₂(F)` over a field `F` is called elliptic here when its characteristic polynomial
is irreducible over `F`, that is, when it generates a quadratic field extension of `F` inside the
algebra of matrices. In characteristic different from two, this says that the discriminant
`trace² - 4 det` is not a square, and then the characteristic polynomial is also separable, so that
an elliptic element is regular semisimple. Over a real closed field the elliptic elements are those
of Mathlib's `Matrix.IsElliptic`, with negative discriminant.

Elliptic elements are not scalar, so two of them are conjugate exactly when they have the same
characteristic polynomial. The elliptic classes are the ones that can be compared with the
conjugacy classes of the unit group of a quaternion division algebra.

## Main definitions

* `TauCeti.ellipticConjClasses F`: the set of elliptic conjugacy classes of `GL₂(F)`.

## Main results

* `Matrix.irreducible_charpoly_fin_two_iff`: in characteristic different from two, the
  characteristic polynomial of a `2 × 2` matrix is irreducible exactly when its discriminant is not
  a square.
* `Matrix.isElliptic_iff_irreducible_charpoly`: over a real closed field, Mathlib's elliptic
  matrices are those with irreducible characteristic polynomial.
* `Matrix.separable_charpoly_of_irreducible_fin_two`: in characteristic different from two, an
  irreducible characteristic polynomial of a `2 × 2` matrix is separable.
* `TauCeti.isConj_iff_charpoly_eq_of_irreducible`: conjugacy of elliptic elements.
-/

public section

open Matrix Polynomial

namespace Matrix

variable {F : Type*} [Field F] {M : Matrix (Fin 2) (Fin 2) F}

/-- A `2 × 2` matrix with irreducible characteristic polynomial is not scalar. -/
theorem notMem_range_scalar_of_irreducible_charpoly (hM : Irreducible M.charpoly) :
    M ∉ Set.range (scalar (Fin 2)) := by
  rintro ⟨r, rfl⟩
  rw [scalar_apply, charpoly_diagonal, Fin.prod_const] at hM
  exact not_irreducible_pow (by decide) hM

/-- In characteristic different from two, the characteristic polynomial of a `2 × 2` matrix is
irreducible exactly when its discriminant is not a square. -/
theorem irreducible_charpoly_fin_two_iff [NeZero (2 : F)] :
    Irreducible M.charpoly ↔ ¬IsSquare M.discr := by
  have hdeg : M.charpoly.natDegree = 2 := by simp [charpoly_natDegree_eq_dim]
  have h := (splits_quadratic_iff_exists_root (b := -M.trace) (c := M.det) one_ne_zero).symm.trans
    splits_quadratic_iff_isSquare
  rw [Monic.irreducible_iff_roots_eq_zero_of_degree_le_three M.charpoly_monic hdeg.ge (by lia),
    Multiset.eq_zero_iff_forall_notMem, ← not_exists, not_iff_not]
  simp only [mem_roots M.charpoly_monic.ne_zero]
  simpa [charpoly_fin_two, discr_fin_two, discrim, sub_eq_add_neg] using h

/-- In characteristic different from two, an irreducible characteristic polynomial of a `2 × 2`
matrix is separable. -/
theorem separable_charpoly_of_irreducible_fin_two [NeZero (2 : F)] (hM : Irreducible M.charpoly) :
    M.charpoly.Separable := by
  refine (separable_iff_derivative_ne_zero hM).2 fun h ↦ NeZero.ne (2 : F) ?_
  simpa [charpoly_fin_two, coeff_X, coeff_C, one_add_one_eq_two] using
    congrArg (fun p : F[X] ↦ p.coeff 1) h

/-- Over a real closed field, a `2 × 2` matrix is elliptic exactly when its characteristic
polynomial is irreducible. -/
theorem isElliptic_iff_irreducible_charpoly {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {M : Matrix (Fin 2) (Fin 2) R} :
    M.IsElliptic ↔ Irreducible M.charpoly := by
  rw [irreducible_charpoly_fin_two_iff, ← IsRealClosed.nonneg_iff_isSquare, not_le, IsElliptic]

end Matrix

namespace TauCeti

variable {F : Type*} [Field F]

/-- Two elements of `GL₂(F)`, the first of which has irreducible characteristic polynomial, are
conjugate exactly when they have the same characteristic polynomial. -/
theorem isConj_iff_charpoly_eq_of_irreducible {g h : GL (Fin 2) F}
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly) :
    IsConj g h ↔ (g : Matrix (Fin 2) (Fin 2) F).charpoly =
      (h : Matrix (Fin 2) (Fin 2) F).charpoly := by
  refine ⟨fun hgh ↦ (charpoly_eq_of_isConj (IsConj.units_val_iff.2 hgh)).symm, fun hc ↦ ?_⟩
  rw [isConj_iff_of_notMem_range_scalar (notMem_range_scalar_of_irreducible_charpoly hg)
    (notMem_range_scalar_of_irreducible_charpoly (hc ▸ hg))]
  exact (charpoly_eq_charpoly_iff_fin_two _ _).1 hc

variable (F) in
/-- The set of **elliptic conjugacy classes** of `GL₂(F)`: those of elements whose characteristic
polynomial is irreducible over `F`. -/
def ellipticConjClasses : Set (ConjClasses (GL (Fin 2) F)) :=
  {c | ∀ g ∈ c.carrier, Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly}

theorem mem_ellipticConjClasses_iff {c : ConjClasses (GL (Fin 2) F)} :
    c ∈ ellipticConjClasses F ↔
      ∀ g ∈ c.carrier, Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly :=
  .rfl

/-- The class of `g` is elliptic exactly when the characteristic polynomial of `g` is
irreducible. -/
@[simp]
theorem mk_mem_ellipticConjClasses_iff {g : GL (Fin 2) F} :
    ConjClasses.mk g ∈ ellipticConjClasses F ↔
      Irreducible (g : Matrix (Fin 2) (Fin 2) F).charpoly := by
  refine ⟨fun h ↦ h g ConjClasses.mem_carrier_mk, fun h k hk ↦ ?_⟩
  have hgk : IsConj k g :=
    ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hk)
  rwa [← charpoly_eq_of_isConj (IsConj.units_val_iff.2 hgk)]

end TauCeti
