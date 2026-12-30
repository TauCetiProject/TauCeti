/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block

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

## Main definitions

* `TauCeti.ellipticConjClasses F`: the set of elliptic conjugacy classes of `GL₂(F)`.

## Main results

* `TauCeti.mk_mem_ellipticConjClasses_iff`: the class of `g` is elliptic exactly when the
  characteristic polynomial of `g` is irreducible.
* `TauCeti.smul_ne_of_irreducible_charpoly`: an invertible matrix with irreducible characteristic
  polynomial fixes no point of a quotient by a proper standard parabolic subgroup.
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

/-- **Elliptic elements have no fixed point on a partial flag variety.** If the characteristic
polynomial of `g ∈ GL(m, R)` is irreducible, then `g` fixes no point of `GL(m, R) ⧸ P`, for every
standard parabolic subgroup `P` with at least two blocks. -/
theorem smul_ne_of_irreducible_charpoly {R m α : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [LinearOrder α] {b : m → α} {i j : m} (hij : b i < b j) {g : GL m R}
    (hg : Irreducible (g : Matrix m m R).charpoly) (x : GL m R ⧸ blockTriangularGroup R b) :
    g • x ≠ x := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    intro hx
    -- If `g` fixes `h P`, then `h⁻¹ g h` is block triangular with the same charpoly.
    have hP : h⁻¹ * g * h ∈ blockTriangularGroup R b := by
      simpa [mul_assoc] using QuotientGroup.eq.1 hx.symm
    have hconj : IsConj (g : Matrix m m R) (h⁻¹ * g * h : GL m R) :=
      IsConj.units_val_iff.2 (isConj_iff.2 ⟨h⁻¹, by simp⟩)
    rw [← Matrix.charpoly_eq_of_isConj hconj] at hg
    obtain ⟨k, l, hk, hl, hkl⟩ := exists_ne_zero_of_irreducible_charpoly hg (p := (b i < b ·))
      ⟨j, hij⟩ ⟨i, lt_irrefl _⟩
    exact hkl (mem_blockTriangularGroup_iff.1 hP ((not_lt.1 hl).trans_lt hk))

end TauCeti
