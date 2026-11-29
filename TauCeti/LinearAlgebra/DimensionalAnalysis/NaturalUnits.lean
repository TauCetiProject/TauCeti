/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The mass dimension in natural units

A dimension is represented by its mass, length, and time exponents. The speed of
light and the reduced Planck constant have dimensions `(0, 1, -1)` and `(1, 2, -1)`.
Setting both constants equal to one identifies exponent vectors modulo the span
of these two dimensions. This quotient is measured by the mass dimension
`(a, b, c) ↦ a - b - c`.

The basis ordered as speed, action, and mass also expresses dimensions in terms
of powers of the speed of light, the reduced Planck constant, and mass. The
rational quotient allows fractional exponents and agrees with the integer quotient
under coordinate casting. The quotient identification uses the first isomorphism
theorem, `LinearMap.quotKerEquivOfSurjective`.
-/

public section

namespace TauCeti.NaturalUnits

open Module

variable (R : Type*)

/-- The mass, length, and time exponents of speed. -/
def speed [Zero R] [One R] [Neg R] : Fin 3 → R := ![0, 1, -1]

/-- The mass, length, and time exponents of action. -/
def action [One R] [OfNat R 2] [Neg R] : Fin 3 → R := ![1, 2, -1]

/-- The mass, length, and time exponents of mass. -/
def mass [Zero R] [One R] : Fin 3 → R := ![1, 0, 0]

/-- The mass, length, and time exponents of length. -/
def length (R : Type*) [Zero R] [One R] : Fin 3 → R := ![0, 1, 0]

/-- The mass, length, and time exponents of time. -/
def time (R : Type*) [Zero R] [One R] : Fin 3 → R := ![0, 0, 1]

/-- The coordinates of the speed exponent vector. -/
theorem speed_def [Zero R] [One R] [Neg R] : speed R = ![0, 1, -1] := (rfl)

/-- The coordinates of the action exponent vector. -/
theorem action_def [One R] [OfNat R 2] [Neg R] : action R = ![1, 2, -1] := (rfl)

/-- The coordinates of the mass exponent vector. -/
theorem mass_def [Zero R] [One R] : mass R = ![1, 0, 0] := (rfl)

/-- The coordinates of the length exponent vector. -/
theorem length_def (R : Type*) [Zero R] [One R] : length R = ![0, 1, 0] := (rfl)

/-- The coordinates of the time exponent vector. -/
theorem time_def (R : Type*) [Zero R] [One R] : time R = ![0, 0, 1] := (rfl)

/-- A coordinate of the speed exponent vector. -/
@[simp] theorem speed_apply [Zero R] [One R] [Neg R] (i : Fin 3) :
    speed R i = ![0, 1, -1] i :=
  congrFun (speed_def R) i

/-- A coordinate of the action exponent vector. -/
@[simp] theorem action_apply [One R] [OfNat R 2] [Neg R] (i : Fin 3) :
    action R i = ![1, 2, -1] i :=
  congrFun (action_def R) i

/-- A coordinate of the mass exponent vector. -/
@[simp] theorem mass_apply [Zero R] [One R] (i : Fin 3) :
    mass R i = ![1, 0, 0] i :=
  congrFun (mass_def R) i

/-- A coordinate of the length exponent vector. -/
@[simp] theorem length_apply [Zero R] [One R] (i : Fin 3) :
    length R i = ![0, 1, 0] i :=
  congrFun (length_def R) i

/-- A coordinate of the time exponent vector. -/
@[simp] theorem time_apply [Zero R] [One R] (i : Fin 3) :
    time R i = ![0, 0, 1] i :=
  congrFun (time_def R) i

variable [Ring R]

/-- The basis of exponent vectors ordered as speed, action, and mass. -/
noncomputable def unitBasis : Basis (Fin 3) R (Fin 3 → R) :=
  Basis.ofEquivFun
    { toFun := fun x ↦ ![-x 1 - (x 2 + x 2), x 1 + x 2, x 0 - x 1 - x 2]
      invFun := fun u ↦ ![u 1 + u 2, u 0 + (u 1 + u 1), -u 0 - u 1]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> abel
      map_smul' := by
        intro a x
        ext i
        fin_cases i <;> simp [mul_add, mul_sub]
      left_inv := by
        intro x
        ext i
        fin_cases i <;> simp <;> abel
      right_inv := by
        intro u
        ext i
        fin_cases i <;> simp <;> abel }

variable {R}

/-- The coordinates of an exponent vector in the speed, action, and mass basis. -/
@[simp] theorem unitBasis_repr_apply (x : Fin 3 → R) :
    ⇑((unitBasis R).repr x) = ![-x 1 - 2 * x 2, x 1 + x 2, x 0 - x 1 - x 2] := by
  rw [← Basis.equivFun_apply, unitBasis, Basis.equivFun_ofEquivFun]
  simp [two_mul]

/-- The first basis vector is the dimension of speed. -/
@[simp] theorem unitBasis_zero : unitBasis R 0 = speed R := by
  apply (unitBasis R).equivFun.injective
  ext i
  simp only [Basis.equivFun_self, Basis.equivFun_apply, unitBasis_repr_apply]
  fin_cases i <;> norm_num

/-- The second basis vector is the dimension of action. -/
@[simp] theorem unitBasis_one : unitBasis R 1 = action R := by
  apply (unitBasis R).equivFun.injective
  ext i
  simp only [Basis.equivFun_self, Basis.equivFun_apply, unitBasis_repr_apply]
  fin_cases i <;> norm_num

/-- The third basis vector is the dimension of mass. -/
@[simp] theorem unitBasis_two : unitBasis R 2 = mass R := by
  apply (unitBasis R).equivFun.injective
  ext i
  simp only [Basis.equivFun_self, Basis.equivFun_apply, unitBasis_repr_apply]
  fin_cases i <;> simp

/-- The ordered speed, action, and mass rows have determinant one. -/
theorem det_unitBasis {R : Type*} [CommRing R] :
    (Matrix.of (unitBasis R : Fin 3 → Fin 3 → R)).det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num

/-- The unique exponents of speed, action, and mass that give a length dimension. -/
theorem sum_smul_unitBasis_eq_length_iff (u : Fin 3 → R) :
    (∑ i, u i • unitBasis R i) = length R ↔ u = ![-1, 1, -1] := by
  have h : (unitBasis R).equivFun (length R) = ![-1, 1, -1] := by
    simp only [Basis.equivFun_apply, unitBasis_repr_apply, length_def]
    simp
  rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_eq, h]

/-- A monomial in the reduced Planck constant `ℏ`, mass `m`, and speed `c` with length
dimension is the reduced Compton wavelength `ℏ / (m * c)`. -/
theorem zpow_mul_zpow_mul_zpow_eq_div_of_eq_length {G : Type*} [DivisionCommMonoid G]
    {ℏ m c : G} {a b d : ℤ}
    (h : d • speed ℤ + a • action ℤ + b • mass ℤ = length ℤ) :
    ℏ ^ a * m ^ b * c ^ d = ℏ / (m * c) := by
  have hu := (sum_smul_unitBasis_eq_length_iff ![d, a, b]).mp (by
    simpa [Fin.sum_univ_three] using h)
  have hd : d = -1 := by simpa using congrFun hu 0
  have ha : a = 1 := by simpa using congrFun hu 1
  have hb : b = -1 := by simpa using congrFun hu 2
  simp [hd, ha, hb, div_eq_mul_inv, mul_assoc, mul_comm m⁻¹ c⁻¹]

variable (R)

/-- The mass dimension is the mass coordinate in the speed, action, and mass basis. -/
noncomputable def massDimension : (Fin 3 → R) →ₗ[R] R :=
  (unitBasis R).coord 2

variable {R}

/-- In mass, length, and time coordinates the mass dimension is `a - b - c`. -/
@[simp] theorem massDimension_apply (x : Fin 3 → R) :
    massDimension R x = x 0 - x 1 - x 2 := by
  simp [massDimension, Basis.coord_apply]

/-- The mass vector has mass dimension one. -/
@[simp high] theorem massDimension_mass : massDimension R (mass R) = 1 := by
  simp

/-- The length vector has mass dimension minus one. -/
@[simp high] theorem massDimension_length : massDimension R (length R) = -1 := by
  simp

/-- The time vector has mass dimension minus one. -/
@[simp high] theorem massDimension_time : massDimension R (time R) = -1 := by
  simp

/-- The speed vector has mass dimension zero. -/
@[simp high] theorem massDimension_speed : massDimension R (speed R) = 0 := by
  simp

/-- The action vector has mass dimension zero. -/
@[simp high] theorem massDimension_action : massDimension R (action R) = 0 := by
  norm_num

/-- The exponent vectors identified with zero by setting `c = ℏ = 1`. -/
def unitRelations (R : Type*) [Ring R] : Submodule R (Fin 3 → R) :=
  Submodule.span R {speed R, action R}

/-- The relations are generated by the speed and action exponent vectors. -/
theorem unitRelations_def : unitRelations R = Submodule.span R {speed R, action R} := (rfl)

/-- A vector has mass dimension zero exactly when it is in the span of speed and action. -/
theorem ker_massDimension : LinearMap.ker (massDimension R) = unitRelations R := by
  have hspan : unitRelations R = Submodule.span R (unitBasis R '' ({0, 1} : Set (Fin 3))) := by
    simp [unitRelations_def]
  ext x
  rw [hspan, (unitBasis R).mem_span_image, Finsupp.support_subset_iff, LinearMap.mem_ker,
    massDimension, Basis.coord_apply]
  constructor
  · intro hx i hi
    fin_cases i <;> simp_all
  · exact fun hx ↦ hx 2 (by decide)

/-- An exponent vector represents zero in natural units exactly when its mass dimension is zero. -/
@[simp] theorem mem_unitRelations_iff (x : Fin 3 → R) :
    x ∈ unitRelations R ↔ massDimension R x = 0 := by
  rw [← ker_massDimension, LinearMap.mem_ker]

/-- Every mass dimension is represented by a multiple of the mass vector. -/
theorem massDimension_surjective : Function.Surjective (massDimension R) := by
  intro a
  use a • mass R
  simp

/-- The quotient by the dimensions of speed and action is identified with the coefficient
ring by the mass dimension. Take `R = ℤ` for integral exponents and `R = ℚ` for rational
exponents. -/
noncomputable def quotientEquiv (R : Type*) [Ring R] :
    ((Fin 3 → R) ⧸ unitRelations R) ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ ker_massDimension.symm).trans
    ((massDimension R).quotKerEquivOfSurjective massDimension_surjective)

/-- The quotient equivalence evaluates on a representative by its mass dimension. -/
@[simp] theorem quotientEquiv_mk (x : Fin 3 → R) :
    quotientEquiv R (Submodule.Quotient.mk x) = massDimension R x := by
  simp [quotientEquiv, Submodule.quotEquivOfEq_mk]

/-- The inverse quotient equivalence sends `a` to the class of the exponent vector `(a, 0, 0)`. -/
@[simp] theorem quotientEquiv_symm_apply (a : R) :
    (quotientEquiv R).symm a = Submodule.Quotient.mk (p := unitRelations R) (a • mass R) := by
  apply (quotientEquiv R).injective
  simp

/-- Coordinatewise casting from integral to rational physical exponents. -/
def castExponents : (Fin 3 → ℤ) →ₛₗ[Int.castRingHom ℚ] (Fin 3 → ℚ) where
  __ := ((Int.castRingHom ℚ).compLeft (Fin 3)).toAddMonoidHom
  map_smul' a x := by
    exact ((Int.castRingHom ℚ).compLeft (Fin 3)).map_mul (fun _ ↦ a) x

/-- Casting a vector of exponents casts each coordinate. -/
@[simp] theorem castExponents_apply (x : Fin 3 → ℤ) (i : Fin 3) :
    castExponents x i = (x i : ℚ) := (rfl)

/-- The map from the integer unit quotient to the rational unit quotient, induced by casting
mass, length, and time exponents. -/
noncomputable def quotientIntToRat :
    ((Fin 3 → ℤ) ⧸ unitRelations ℤ) →ₛₗ[Int.castRingHom ℚ]
      ((Fin 3 → ℚ) ⧸ unitRelations ℚ) :=
  (unitRelations ℤ).mapQ (unitRelations ℚ) castExponents (by
    intro x hx
    have h : x 0 - x 1 - x 2 = 0 := by simpa using hx
    simp only [Submodule.mem_comap, mem_unitRelations_iff, massDimension_apply, castExponents_apply]
    exact_mod_cast h)

/-- The quotient map casts the components of a representative. -/
@[simp] theorem quotientIntToRat_mk (x : Fin 3 → ℤ) :
    quotientIntToRat (Submodule.Quotient.mk x) = Submodule.Quotient.mk (castExponents x) :=
  Submodule.mapQ_apply _ _ _ _

/-- Under the quotient equivalences the induced map is the usual inclusion of integers
into rationals. -/
@[simp] theorem quotientEquiv_quotientIntToRat (x : (Fin 3 → ℤ) ⧸ unitRelations ℤ) :
    quotientEquiv ℚ (quotientIntToRat x) = (quotientEquiv ℤ x : ℚ) := by
  induction x using Submodule.Quotient.induction_on
  simp

end TauCeti.NaturalUnits
