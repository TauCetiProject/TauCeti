/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.LinearAlgebra.Pi.Map
import Mathlib.LinearAlgebra.Matrix.ToLin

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
under coordinate casting. The quotient equivalence sends the class of `(a, b, c)`
to `a - b - c`. Its inverse sends a degree `d` to the class of `(d, 0, 0)`.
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

/-- A coordinate of the speed exponent vector. -/
@[simp] theorem speed_apply [Zero R] [One R] [Neg R] (i : Fin 3) :
    speed R i = ![0, 1, -1] i := (rfl)

/-- A coordinate of the action exponent vector. -/
@[simp] theorem action_apply [One R] [OfNat R 2] [Neg R] (i : Fin 3) :
    action R i = ![1, 2, -1] i := (rfl)

/-- A coordinate of the mass exponent vector. -/
@[simp] theorem mass_apply [Zero R] [One R] (i : Fin 3) :
    mass R i = ![1, 0, 0] i := (rfl)

/-- A coordinate of the length exponent vector. -/
@[simp] theorem length_apply [Zero R] [One R] (i : Fin 3) :
    length R i = ![0, 1, 0] i := (rfl)

/-- A coordinate of the time exponent vector. -/
@[simp] theorem time_apply [Zero R] [One R] (i : Fin 3) :
    time R i = ![0, 0, 1] i := (rfl)

variable [Ring R]

/-- The basis of exponent vectors ordered as speed, action, and mass.
See `unitBasis_repr_apply` for its coordinate formula. -/
noncomputable def unitBasis : Basis (Fin 3) R (Fin 3 → R) :=
  let A := Matrix.of ![speed R, action R, mass R]
  let B : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; -1, 1, -1; -2, 1, -1]
  Basis.ofEquivFun (Matrix.toLinearEquivRight'OfInv (M := A) (M' := B)
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three, speed, action, mass])
    (by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three, speed, action, mass]))

variable {R}

/-- The coordinates of an exponent vector in the speed, action, and mass basis. -/
@[simp] theorem unitBasis_repr_apply (x : Fin 3 → R) :
    ⇑((unitBasis R).repr x) = ![-x 1 - 2 * x 2, x 1 + x 2, x 0 - x 1 - x 2] := by
  rw [← Basis.equivFun_apply, unitBasis, Basis.equivFun_ofEquivFun]
  ext i
  fin_cases i <;> simp [Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_three, two_mul, mul_two] <;> abel

private theorem unitBasis_apply_eq_row (i : Fin 3) :
    unitBasis R i = ![speed R, action R, mass R] i := by
  rw [unitBasis, Basis.coe_ofEquivFun]
  ext j
  simp only [Matrix.toLinearEquivRight'OfInv_symm_apply, Matrix.toLinearMapRight'_apply,
    Matrix.single_one_vecMul, Matrix.row_of]

/-- The first basis vector is the dimension of speed. -/
@[simp] theorem unitBasis_zero : unitBasis R 0 = speed R :=
  unitBasis_apply_eq_row 0

/-- The second basis vector is the dimension of action. -/
@[simp] theorem unitBasis_one : unitBasis R 1 = action R :=
  unitBasis_apply_eq_row 1

/-- The third basis vector is the dimension of mass. -/
@[simp] theorem unitBasis_two : unitBasis R 2 = mass R :=
  unitBasis_apply_eq_row 2

/-- The ordered speed, action, and mass rows have determinant one. -/
@[simp] theorem det_unitBasis {R : Type*} [CommRing R] :
    (Matrix.of (unitBasis R : Fin 3 → Fin 3 → R)).det = 1 := by
  rw [Matrix.det_fin_three]
  norm_num

/-- The unique exponents of speed, action, and mass that give a length dimension. -/
@[simp] theorem sum_smul_unitBasis_eq_length_iff (u : Fin 3 → R) :
    (∑ i, u i • unitBasis R i) = length R ↔ u = ![-1, 1, -1] := by
  have h : (unitBasis R).equivFun (length R) = ![-1, 1, -1] := by
    simp only [Basis.equivFun_apply, unitBasis_repr_apply]
    simp
  rw [← Basis.equivFun_symm_apply, LinearEquiv.symm_apply_eq, h]

/-- The product `ℏ ^ a * m ^ b * c ^ d` with integer exponents equals the reduced
Compton wavelength `ℏ / (m * c)` when its exponent vector is the length vector. -/
theorem zpow_mul_zpow_mul_zpow_eq_div_of_eq_length {G : Type*} [DivisionMonoid G]
    {ℏ m c : G} {a b d : ℤ}
    (hmc : Commute m c)
    (h : d • speed ℤ + a • action ℤ + b • mass ℤ = length ℤ) :
    ℏ ^ a * m ^ b * c ^ d = ℏ / (m * c) := by
  have hu := (sum_smul_unitBasis_eq_length_iff ![d, a, b]).mp (by
    simpa [Fin.sum_univ_three] using h)
  have hd : d = -1 := by simpa using congrFun hu 0
  have ha : a = 1 := by simpa using congrFun hu 1
  have hb : b = -1 := by simpa using congrFun hu 2
  simp [hd, ha, hb, div_eq_mul_inv, mul_assoc, hmc.inv_inv.eq]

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
@[simp]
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

/-- Every scalar occurs as the mass dimension of an exponent vector. -/
theorem massDimension_surjective : Function.Surjective (massDimension R) := by
  intro a
  use a • mass R
  simp

/-- The quotient by the dimensions of speed and action is identified with the coefficient
ring by the mass dimension. Take `R = ℤ` for integral exponents and `R = ℚ` for rational
exponents. See `quotientEquiv_mk` for its value on a representative. -/
noncomputable def quotientEquiv (R : Type*) [Ring R] :
    ((Fin 3 → R) ⧸ unitRelations R) ≃ₗ[R] R :=
  (Submodule.quotEquivOfEq _ _ ker_massDimension.symm).trans
    ((massDimension R).quotKerEquivOfSurjective massDimension_surjective)

/-- The quotient equivalence evaluates on a representative by its mass dimension. -/
@[simp] theorem quotientEquiv_mk (x : Fin 3 → R) :
    quotientEquiv R (Submodule.Quotient.mk x) = massDimension R x := by
  simp [quotientEquiv, Submodule.quotEquivOfEq_mk]

/-- On exponent vectors, the quotient equivalence computes mass dimension. -/
theorem quotientEquiv_toLinearMap_comp_mkQ :
    (quotientEquiv R).toLinearMap.comp (unitRelations R).mkQ = massDimension R := by
  ext x
  simp

/-- Two representatives give the same class exactly when their mass dimensions agree. -/
@[simp] theorem quotient_mk_eq_mk_iff (x y : Fin 3 → R) :
    (Submodule.Quotient.mk x : (Fin 3 → R) ⧸ unitRelations R) = Submodule.Quotient.mk y ↔
      massDimension R x = massDimension R y := by
  rw [Submodule.Quotient.eq, mem_unitRelations_iff, map_sub, sub_eq_zero]

/-- The inverse quotient equivalence sends `a` to the class of the exponent vector `(a, 0, 0)`. -/
@[simp] theorem quotientEquiv_symm_apply (a : R) :
    (quotientEquiv R).symm a = Submodule.Quotient.mk (p := unitRelations R) (a • mass R) := by
  apply (quotientEquiv R).injective
  simp

variable {S : Type*} [Ring S]

/-- Mass dimension commutes with a coordinatewise change of coefficients. -/
@[simp high] theorem massDimension_compLeftSemilinear (f : R →+* S) (x : Fin 3 → R) :
    massDimension S (f.toSemilinearMap.compLeftSemilinear (Fin 3) x) =
      f (massDimension R x) := by
  simp only [massDimension_apply, LinearMap.compLeftSemilinear_apply,
    RingHom.coe_toSemilinearMap, map_sub]

/-- A coefficient ring homomorphism induces a map on the natural-unit quotients.
Use `Int.castRingHom ℚ` for the map from integral to rational exponents. -/
def quotientMap (f : R →+* S) :
    ((Fin 3 → R) ⧸ unitRelations R) →ₛₗ[f] ((Fin 3 → S) ⧸ unitRelations S) :=
  (unitRelations R).mapQ (unitRelations S) (f.toSemilinearMap.compLeftSemilinear (Fin 3)) (by
    intro x hx
    rw [mem_unitRelations_iff] at hx
    simp only [Submodule.mem_comap, mem_unitRelations_iff, massDimension_compLeftSemilinear,
      hx, map_zero])

/-- The quotient map acts by changing coefficients on a representative. -/
@[simp] theorem quotientMap_mk (f : R →+* S) (x : Fin 3 → R) :
    quotientMap f (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f.toSemilinearMap.compLeftSemilinear (Fin 3) x) :=
  Submodule.mapQ_apply _ _ _ _

/-- Changing coefficients after taking a quotient class equals changing them on representatives. -/
theorem quotientMap_comp_mkQ (f : R →+* S) :
    (quotientMap f).comp (unitRelations R).mkQ =
      (unitRelations S).mkQ.comp (f.toSemilinearMap.compLeftSemilinear (Fin 3)) :=
  Submodule.mapQ_mkQ _ _ _

/-- Under the quotient equivalences the induced map is the coefficient ring homomorphism. -/
@[simp] theorem quotientEquiv_quotientMap (f : R →+* S) (x : (Fin 3 → R) ⧸ unitRelations R) :
    quotientEquiv S (quotientMap f x) = f (quotientEquiv R x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rw [quotientMap_mk, quotientEquiv_mk, quotientEquiv_mk,
      massDimension_compLeftSemilinear]

/-- The quotient equivalences intertwine the bundled change-of-coefficients maps. -/
theorem quotientEquiv_comp_quotientMap (f : R →+* S) :
    (quotientEquiv S).toLinearMap.comp (quotientMap f) =
      f.toSemilinearMap.comp (quotientEquiv R).toLinearMap :=
  LinearMap.ext (quotientEquiv_quotientMap f)

end TauCeti.NaturalUnits
