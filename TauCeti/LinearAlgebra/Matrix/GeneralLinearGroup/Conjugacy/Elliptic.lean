/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.RingTheory.Complex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Discriminant
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Classes

/-!
# The elliptic conjugacy classes of `GL₂` over a field

An element of `GL₂(F)` over a field `F` is called elliptic here when its characteristic polynomial
is irreducible over `F`, that is, when it generates a quadratic field extension of `F` inside the
algebra of matrices. In characteristic different from two, this says that the discriminant
`trace² - 4 det` is not a square (`Matrix.irreducible_charpoly_fin_two_iff`), and then the
characteristic polynomial is also separable, so that an elliptic element is regular semisimple.
Over a real closed field the elliptic elements are those of Mathlib's `Matrix.IsElliptic`, with
negative discriminant (`Matrix.isElliptic_iff_irreducible_charpoly`).

Elliptic elements are not scalar (`Matrix.notMem_range_scalar_of_irreducible_charpoly`), so two of
them are conjugate exactly when they have the same characteristic polynomial. The elliptic classes
are the ones that can be compared with the conjugacy classes of the unit group of a quaternion
division algebra.

Over the real numbers every elliptic element is conjugate to the matrix of multiplication by a
complex number of positive imaginary part, one of its two eigenvalues
(`TauCeti.GL2.exists_isConj_ofComplex`).

## Main definitions

* `TauCeti.ellipticConjClasses F`: the set of elliptic conjugacy classes of `GL₂(F)`.
* `TauCeti.GL2.ofComplex`: the embedding of `ℂˣ` in `GL₂(ℝ)` by multiplication, in the basis
  `1, i`.

## Main results

* `TauCeti.mk_mem_ellipticConjClasses_iff`: the class of `g` is elliptic exactly when the
  characteristic polynomial of `g` is irreducible.
* `TauCeti.GL2.exists_isConj_ofComplex`: the normal form of an elliptic element of `GL₂(ℝ)`.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {F : Type*} [Field F]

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

namespace GL2

/-! ### Real matrices -/

/-- The matrix of multiplication by `w ∈ ℂˣ` in the basis `1, i`, as a homomorphism to `GL₂(ℝ)`. -/
noncomputable abbrev ofComplex : ℂˣ →* GL (Fin 2) ℝ := unitsLeftMulMatrix Complex.basisOneI

theorem coe_ofComplex (w : ℂˣ) : (ofComplex w : Matrix (Fin 2) (Fin 2) ℝ) =
    !![(w : ℂ).re, -(w : ℂ).im; (w : ℂ).im, (w : ℂ).re] := by
  rw [coe_unitsLeftMulMatrix, Algebra.leftMulMatrix_complex]

/-- **The normal form of an elliptic element of `GL₂(ℝ)`.** It is conjugate to the matrix of
multiplication by its eigenvalue of positive imaginary part. -/
theorem exists_isConj_ofComplex {g : GL (Fin 2) ℝ} (hg : g.IsElliptic) :
    ∃ w : ℂˣ, (w : ℂ) = ⟨g.val.trace / 2, √(-g.val.discr) / 2⟩ ∧ IsConj g (ofComplex w) := by
  have hd : 0 < -g.val.discr := neg_pos.2 hg
  have hs : √(-g.val.discr) ^ 2 = -g.val.discr := Real.sq_sqrt hd.le
  have hw : (⟨g.val.trace / 2, √(-g.val.discr) / 2⟩ : ℂ) ≠ 0 := fun h ↦
    (half_pos (Real.sqrt_pos.2 hd)).ne' (congrArg Complex.im h)
  refine ⟨Units.mk0 _ hw, rfl, ?_⟩
  have ht : g.val.trace = (ofComplex (Units.mk0 _ hw)).val.trace := by
    simp only [coe_ofComplex, trace_fin_two_of, Units.val_mk0, add_halves]
  have hdet : g.val.det = (ofComplex (Units.mk0 _ hw)).val.det := by
    simp only [coe_ofComplex, det_fin_two_of, Units.val_mk0]
    rw [discr_fin_two] at hs ⊢
    linear_combination -hs / 4
  refine (isConj_iff_of_notMem_range_scalar (notMem_range_scalar_of_discr_ne_zero hg.ne)
    (notMem_range_scalar_of_discr_ne_zero ?_)).2 ⟨ht, hdet⟩
  rw [discr_fin_two, ← ht, ← hdet, ← discr_fin_two]
  exact hg.ne

end GL2

end TauCeti
