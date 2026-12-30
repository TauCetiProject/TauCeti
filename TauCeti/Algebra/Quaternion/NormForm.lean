/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Mathlib.Algebra.Quaternion` is imported publicly for `QuaternionAlgebra`, the `ℍ[·,·,·]`
-- notation, quaternion conjugation `star`, and the coordinate linear maps `QuaternionAlgebra.reₗ`
-- and `QuaternionAlgebra.linearEquivTuple`, all of which occur in the statements below.
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.FieldTheory.IsAlgClosed.Basic
-- `Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv` is imported publicly for
-- `QuadraticMap.IsometryEquiv` and `QuadraticMap.Equivalent`. It re-exports
-- `Mathlib.LinearAlgebra.QuadraticForm.Basic`, hence `QuadraticForm`, `QuadraticMap.ofPolar`,
-- `QuadraticMap.comp` and `QuadraticMap.weightedSumSquares`, which is why that file is not
-- imported again here.
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
-- `Mathlib.LinearAlgebra.QuadraticForm.Radical` is imported publicly for
-- `QuadraticMap.Nondegenerate`.
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Complex
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.PosDef

/-!
# The norm form of a quaternion algebra

The product `x * star x` of a quaternion with its conjugate is a scalar
(`QuaternionAlgebra.mul_star_eq_coe`). Its real part is the reduced norm, and this file packages it
as a quadratic form `QuaternionAlgebra.normForm` on `ℍ[R,c₁,c₂,c₃]` over a commutative ring, with
its coordinate expression and its multiplicativity.

In the classical presentation `ℍ[R,a,b] = ℍ[R,a,0,b]`, where `i² = a`, `j² = b` and `k = i * j`,
the basis `1, i, j, k` is orthogonal for the norm form, which is therefore the diagonal form
`⟨1, -a, -b, ab⟩`; this is the two-fold Pfister form `⟨⟨a,b⟩⟩`. The pure quaternions -- those with
vanishing real part, which by `QuaternionAlgebra.self_add_star_eq_zero_iff` are exactly those of
vanishing reduced trace once `2` is regular -- carry the restricted form `⟨-a, -b, ab⟩`.

The reduced norm is what ties a quaternion algebra to quadratic-form theory. Over a field of
characteristic other than two, with nonzero parameters `a` and `b`, whether `ℍ[K,a,b]` is split or
a division algebra is determined by its norm form; the diagonalizations above turn this into a
question about `⟨1, -a, -b, ab⟩`.

## Main definitions

* `QuaternionAlgebra.normForm`: the norm form `x ↦ (x * star x).re` of `ℍ[R,c₁,c₂,c₃]`.
* `QuaternionAlgebra.pureNormForm`: its restriction to the pure quaternions of `ℍ[R,a,b]`.

## Main results

* `QuaternionAlgebra.normForm_mul`: the norm form is multiplicative, and
  `QuaternionAlgebra.normFormMonoidHom` packages it as a monoid homomorphism.
* `QuaternionAlgebra.mem_unitary_iff_normForm_eq_one`: a quaternion is unitary exactly when its
  norm form is one.
* `QuaternionAlgebra.isUnit_iff_normForm_isUnit`: a quaternion is invertible exactly when its norm
  is, and `QuaternionAlgebra.anisotropic_normForm_iff`: over a field, a quaternion algebra is a
  division algebra exactly when its norm form is anisotropic.
* `TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff`: a unit of `R`
  is the norm of a unit exactly when it is a value of the norm form, and
  `TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed`: over an
  algebraically closed field every nonzero element is the norm of a unit.
* `TauCeti.QuaternionAlgebra.mem_ker_units_map_normFormMonoidHom_iff`: the units in the kernel of
  the norm are those of norm one, and `TauCeti.QuaternionAlgebra.exists_star_mul_eq`: Hilbert's
  Theorem 90 for them.
* `QuaternionAlgebra.isDomain_iff_anisotropic_normForm`: over a domain, a quaternion algebra has no
  zero divisors exactly when its norm form is anisotropic.
* `QuaternionAlgebra.equivalent_normForm_weightedSumSquares`: the norm form of `ℍ[R,a,b]` is the
  diagonal form `⟨1, -a, -b, ab⟩`, with the explicit isometry
  `QuaternionAlgebra.normFormIsometryEquivWeightedSumSquares`.
* `QuaternionAlgebra.nondegenerate_normForm_iff`: when `2` is invertible, the norm form of
  `ℍ[R,a,b]` is nondegenerate exactly when `a` and `b` are regular.
* `QuaternionAlgebra.posDef_normForm_of_neg`: over a strictly ordered commutative ring, the norm
  form of `ℍ[R,a,b]` with `a < 0` and `b < 0` is positive definite, as for the Hamilton
  quaternions.
* `QuaternionAlgebra.equivalent_pureNormForm_weightedSumSquares`: the pure norm form of `ℍ[R,a,b]`
  is the diagonal form `⟨-a, -b, ab⟩`, with the explicit isometry
  `QuaternionAlgebra.pureNormFormIsometryEquivWeightedSumSquares`.

## References

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter III, §2.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §1.1.
-/

public section

open QuadraticMap

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)

/-- The **norm form** of a quaternion algebra: the reduced norm `x ↦ (x * star x).re`, which is a
quadratic form because `x * star x` is the scalar `x.re² + c₂ x.re x.imI - c₁ x.imI² - c₃ x.imJ² -
c₂ c₃ x.imJ x.imK + c₁ c₃ x.imK²`. -/
def normForm : QuadraticForm R ℍ[R,c₁,c₂,c₃] :=
  ofPolar (fun x => (x * star x).re)
    (fun _ _ => by simp [re_mul]; ring)
    (fun _ _ _ => by simp [polar, re_mul]; ring)
    (fun _ _ _ => by simp [polar, re_mul]; ring)

theorem normForm_apply (x : ℍ[R,c₁,c₂,c₃]) : normForm c₁ c₂ c₃ x = (x * star x).re := (rfl)

/-- The norm form in coordinates: the basis `1, i, j, k` is orthogonal for it as soon as
`c₂ = 0`. -/
theorem normForm_apply_coordinates (x : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ x = x.re ^ 2 + c₂ * x.re * x.imI - c₁ * x.imI ^ 2 - c₃ * x.imJ ^ 2
      - c₂ * c₃ * x.imJ * x.imK + c₁ * c₃ * x.imK ^ 2 := by
  simp [normForm_apply, re_mul]; ring

/-- The companion bilinear form of the norm form is the reduced trace of `x * star y`. -/
theorem polar_normForm (x y : ℍ[R,c₁,c₂,c₃]) :
    polar (normForm c₁ c₂ c₃) x y = (x * star y + y * star x).re := by
  simp [polar, normForm_apply, re_mul]; ring

/-- A quaternion times its conjugate is the scalar given by its norm form. -/
theorem self_mul_star (x : ℍ[R,c₁,c₂,c₃]) :
    x * star x = (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  rw [normForm_apply]; exact mul_star_eq_coe x

/-- The conjugate of a quaternion times the quaternion is the scalar given by its norm form. -/
theorem star_mul_self (x : ℍ[R,c₁,c₂,c₃]) :
    star x * x = (normForm c₁ c₂ c₃ x : ℍ[R,c₁,c₂,c₃]) := by
  rw [star_comm_self', self_mul_star]

/-- A quaternion is unitary exactly when its norm form is one. -/
@[simp]
theorem mem_unitary_iff_normForm_eq_one (x : ℍ[R,c₁,c₂,c₃]) :
    x ∈ unitary ℍ[R,c₁,c₂,c₃] ↔ normForm c₁ c₂ c₃ x = 1 := by
  rw [Unitary.mem_iff, star_mul_self, self_mul_star, and_self, ← coe_one, coe_inj]

@[simp]
theorem normForm_coe (r : R) : normForm c₁ c₂ c₃ (r : ℍ[R,c₁,c₂,c₃]) = r ^ 2 := by
  simp [normForm_apply, _root_.sq]

@[simp]
theorem normForm_star (x : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (star x) = normForm c₁ c₂ c₃ x := by
  rw [normForm_apply, normForm_apply, star_star, star_comm_self']

/-- **The norm form is multiplicative.** -/
@[simp]
theorem normForm_mul (x y : ℍ[R,c₁,c₂,c₃]) :
    normForm c₁ c₂ c₃ (x * y) = normForm c₁ c₂ c₃ x * normForm c₁ c₂ c₃ y := by
  simp only [normForm_apply_coordinates, re_mul, imI_mul, imJ_mul, imK_mul]
  ring

/-- The norm form of `1` is `1`. -/
@[simp]
theorem normForm_one : normForm c₁ c₂ c₃ (1 : ℍ[R,c₁,c₂,c₃]) = 1 := by
  rw [← coe_one, normForm_coe, one_pow]

/-- The norm form as a monoid homomorphism `ℍ[R,c₁,c₂,c₃] →* R`. -/
def normFormMonoidHom : ℍ[R,c₁,c₂,c₃] →* R where
  toFun := normForm c₁ c₂ c₃
  map_one' := normForm_one c₁ c₂ c₃
  map_mul' := normForm_mul c₁ c₂ c₃

@[simp]
theorem normFormMonoidHom_apply (x : ℍ[R,c₁,c₂,c₃]) :
    normFormMonoidHom c₁ c₂ c₃ x = normForm c₁ c₂ c₃ x := (rfl)

/-- The norm forms of a unit and of its inverse are inverse to each other. -/
theorem normForm_units_inv_mul (u : ℍ[R,c₁,c₂,c₃]ˣ) :
    normForm c₁ c₂ c₃ ↑u⁻¹ * normForm c₁ c₂ c₃ ↑u = 1 := by
  rw [← normForm_mul, Units.inv_mul, normForm_one]

/-- **A quaternion is invertible exactly when its norm is.** -/
theorem isUnit_iff_normForm_isUnit (x : ℍ[R,c₁,c₂,c₃]) :
    IsUnit x ↔ IsUnit (normForm c₁ c₂ c₃ x) := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨n, hn⟩ => ?_⟩
  · exact hu ▸ IsUnit.of_mul_eq_one_right _ (normForm_units_inv_mul c₁ c₂ c₃ u)
  · refine ⟨⟨x, star x * ((n⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, self_mul_star, ← hn, ← coe_mul, Units.mul_inv, coe_one]
    · rw [mul_assoc, coe_commutes, ← mul_assoc, star_mul_self, ← hn, ← coe_mul, Units.mul_inv,
        coe_one]

/-- Quaternion inversion is conjugation scaled by the inverse reduced norm.
With `Ring.inverse` the formula also holds at nonunits, where both sides vanish. -/
theorem ringInverse_eq_smul_star (x : ℍ[R,c₁,c₂,c₃]) :
    Ring.inverse x = Ring.inverse (normForm c₁ c₂ c₃ x) • star x := by
  by_cases hx : IsUnit x
  · have hn := (isUnit_iff_normForm_isUnit c₁ c₂ c₃ x).mp hx
    obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Algebra.mul_smul_comm, self_mul_star, smul_coe, Ring.inverse_mul_cancel _ hn, coe_one]
  · have hn := mt (isUnit_iff_normForm_isUnit c₁ c₂ c₃ x).mpr hx
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hn, zero_smul]

/-- A unit of `R` is the norm of a unit of the quaternion algebra exactly when it is a value of the
norm form. -/
theorem _root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff {u : Rˣ} :
    u ∈ (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃)).range ↔
      (u : R) ∈ Set.range (_root_.QuaternionAlgebra.normForm c₁ c₂ c₃) := by
  have : IsLocalHom (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃) :=
    ⟨fun x hx ↦ (_root_.QuaternionAlgebra.isUnit_iff_normForm_isUnit c₁ c₂ c₃ x).mpr
      (by rwa [_root_.QuaternionAlgebra.normFormMonoidHom_apply] at hx)⟩
  simpa only [MonoidHom.mem_range, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
    Set.mem_range, _root_.QuaternionAlgebra.normFormMonoidHom_apply] using
    (TauCeti.mem_range_iff_exists_units_map_eq
      (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃) u).symm

/-- A unit of the quaternion algebra lies in the kernel of the norm exactly when its norm form is
one. -/
theorem _root_.TauCeti.QuaternionAlgebra.mem_ker_units_map_normFormMonoidHom_iff
    {x : ℍ[R,c₁,c₂,c₃]ˣ} :
    x ∈ (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃)).ker ↔
      _root_.QuaternionAlgebra.normForm c₁ c₂ c₃ (x : ℍ[R,c₁,c₂,c₃]) = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one,
    _root_.QuaternionAlgebra.normFormMonoidHom_apply]

variable {c₁ c₂ c₃} in
/-- **Hilbert's Theorem 90** for a quaternion `x` of norm one: there is a nonzero `y` with
`star y * x = y`. For `x = 1` take `y = 1`, for `x = -1 ≠ 1` take `y = i - star i`, and `y = 1 + x`
otherwise. -/
theorem _root_.TauCeti.QuaternionAlgebra.exists_star_mul_eq [Nontrivial R] {x : ℍ[R,c₁,c₂,c₃]}
    (hx : _root_.QuaternionAlgebra.normForm c₁ c₂ c₃ x = 1) :
    ∃ y, y ≠ 0 ∧ star y * x = y := by
  rcases eq_or_ne x 1 with rfl | hx1
  · exact ⟨1, one_ne_zero, by simp⟩
  by_cases h : 1 + x = 0
  · obtain rfl : x = -1 := (neg_eq_of_add_eq_zero_right h).symm
    let i : ℍ[R,c₁,c₂,c₃] := ⟨0, 1, 0, 0⟩
    refine ⟨i - star i, fun h0 ↦ hx1 ?_, by simp⟩
    have h2 : (2 : R) = 0 := by simpa [i, one_add_one_eq_two] using congrArg imI h0
    refine neg_eq_of_add_eq_zero_right ?_
    rw [one_add_one_eq_two, ← coe_ofNat, h2, coe_zero]
  · refine ⟨1 + x, h, ?_⟩
    rw [star_add, star_one, add_mul, _root_.QuaternionAlgebra.star_mul_self, hx]
    simp [add_comm]

/-- Over an algebraically closed field every nonzero element is the norm of a unit of a quaternion
algebra. -/
@[simp]
theorem _root_.TauCeti.QuaternionAlgebra.range_units_map_normFormMonoidHom_eq_top_of_isAlgClosed
    {K : Type*} [Field K] [IsAlgClosed K] (c₁ c₂ c₃ : K) :
    (Units.map (_root_.QuaternionAlgebra.normFormMonoidHom c₁ c₂ c₃)).range = ⊤ := by
  have h0 : _root_.QuaternionAlgebra.normForm c₁ c₂ c₃ ≠ 0 := fun h ↦ one_ne_zero <|
    (_root_.QuaternionAlgebra.normForm_one c₁ c₂ c₃).symm.trans (DFunLike.congr_fun h 1)
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [_root_.TauCeti.QuaternionAlgebra.mem_range_units_map_normFormMonoidHom_iff, ← represents_iff]
  exact QuadraticForm.represents_of_ne_zero_of_isAlgClosed h0 _

/-- **Division or not, by the norm form.** A quaternion algebra over a field is a division algebra,
in the sense that every nonzero element is invertible, exactly when its norm form is anisotropic. -/
theorem anisotropic_normForm_iff {K : Type*} [Field K] (c₁ c₂ c₃ : K) :
    (normForm c₁ c₂ c₃).Anisotropic ↔ ∀ x : ℍ[K,c₁,c₂,c₃], x ≠ 0 → IsUnit x := by
  simp only [Anisotropic, isUnit_iff_normForm_isUnit, isUnit_iff_ne_zero, ne_eq, not_imp_not]

/-- **Zero divisors, by the norm form.** A quaternion algebra over a domain has no zero divisors
exactly when its norm form is anisotropic. -/
theorem isDomain_iff_anisotropic_normForm [IsDomain R] :
    IsDomain ℍ[R,c₁,c₂,c₃] ↔ (normForm c₁ c₂ c₃).Anisotropic := by
  refine ⟨fun _ x hx ↦ ?_, fun h ↦ ?_⟩
  · have h : x * star x = 0 := by rw [self_mul_star, hx, coe_zero]
    simpa using h
  · have : NoZeroDivisors ℍ[R,c₁,c₂,c₃] := ⟨fun {x y} hxy ↦ by
      have hn : normForm c₁ c₂ c₃ x * normForm c₁ c₂ c₃ y = 0 := by
        rw [← normForm_mul, hxy, QuadraticMap.map_zero]
      exact (mul_eq_zero.1 hn).imp (h x) (h y)⟩
    exact NoZeroDivisors.to_isDomain _

section Diagonal

variable (a b : R)

/-- The pure quaternions of `ℍ[R,a,b]`, the kernel of the real part, are exactly the quaternions
of vanishing reduced trace `x + star x`. -/
theorem self_add_star_eq_zero_iff (h2 : IsRegular (2 : R)) (x : ℍ[R,a,b]) :
    x + star x = 0 ↔ x ∈ LinearMap.ker (reₗ a (0 : R) b) := by
  rw [self_add_star]
  simp [QuaternionAlgebra.ext_iff, h2.left.mul_left_eq_zero_iff]

/-- The **pure norm form** of `ℍ[R,a,b]`: the norm form restricted to the pure quaternions, those
with vanishing real part. -/
def pureNormForm : QuadraticForm R (LinearMap.ker (reₗ a (0 : R) b)) :=
  (normForm a 0 b).comp (LinearMap.ker (reₗ a (0 : R) b)).subtype

@[simp]
theorem pureNormForm_apply (x : LinearMap.ker (reₗ a (0 : R) b)) :
    pureNormForm a b x = normForm a 0 b x := (rfl)

/-- The pure norm form in coordinates: the basis `i, j, k` is orthogonal for it. -/
theorem pureNormForm_apply_coordinates (x : LinearMap.ker (reₗ a (0 : R) b)) :
    pureNormForm a b x = -(a * (x : ℍ[R,a,b]).imI ^ 2) - b * (x : ℍ[R,a,b]).imJ ^ 2
      + a * b * (x : ℍ[R,a,b]).imK ^ 2 := by
  have hx : (x : ℍ[R,a,b]).re = 0 := x.property
  simp [normForm_apply_coordinates, hx]

/-- The coordinates `1, i, j, k` are an isometry from the norm form of `ℍ[R,a,b]` to the diagonal
form `⟨1, -a, -b, ab⟩`, the two-fold Pfister form `⟨⟨a,b⟩⟩`. -/
def normFormIsometryEquivWeightedSumSquares :
    (normForm a 0 b).IsometryEquiv (weightedSumSquares R ![1, -a, -b, a * b]) where
  __ := linearEquivTuple a 0 b
  map_app' x := by simp [normForm_apply_coordinates, Fin.sum_univ_four]; ring

@[simp]
theorem normFormIsometryEquivWeightedSumSquares_apply (x : ℍ[R,a,b]) :
    normFormIsometryEquivWeightedSumSquares a b x = ![x.re, x.imI, x.imJ, x.imK] := (rfl)

@[simp]
theorem normFormIsometryEquivWeightedSumSquares_symm_apply (v : Fin 4 → R) :
    (normFormIsometryEquivWeightedSumSquares a b).symm v = ⟨v 0, v 1, v 2, v 3⟩ := (rfl)

/-- **The norm form of `ℍ[R,a,b]` is `⟨1, -a, -b, ab⟩`.** -/
theorem equivalent_normForm_weightedSumSquares :
    (normForm a 0 b).Equivalent (weightedSumSquares R ![(1 : R), -a, -b, a * b]) :=
  ⟨normFormIsometryEquivWeightedSumSquares a b⟩

/-- When two is invertible, the norm form of `ℍ[R,a,b]` is nondegenerate if and only if `a` and `b`
are regular. Over a domain this says that `a` and `b` are nonzero (`isRegular_iff_ne_zero`). -/
theorem nondegenerate_normForm_iff [Invertible (2 : R)] :
    (normForm a 0 b).Nondegenerate ↔ IsRegular a ∧ IsRegular b := by
  have hneg {x : R} (hx : IsRegular x) : IsRegular (-x) := by
    simpa using (isUnit_one (M := R)).neg.isRegular.mul hx
  rw [(normFormIsometryEquivWeightedSumSquares a b).nondegenerate_iff,
    nondegenerate_weightedSumSquares_iff]
  refine ⟨fun h ↦ ⟨by simpa using hneg (h 1), by simpa using hneg (h 2)⟩, fun ⟨ha, hb⟩ i ↦ ?_⟩
  fin_cases i
  exacts [isRegular_one, hneg ha, hneg hb, ha.mul hb]

/-- The coordinates `i, j, k` are an isometry from the pure norm form of `ℍ[R,a,b]` to the
diagonal form `⟨-a, -b, ab⟩`. -/
def pureNormFormIsometryEquivWeightedSumSquares :
    (pureNormForm a b).IsometryEquiv (weightedSumSquares R ![-a, -b, a * b]) where
  toFun x := ![(x : ℍ[R,a,b]).imI, (x : ℍ[R,a,b]).imJ, (x : ℍ[R,a,b]).imK]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun v := ⟨⟨0, v 0, v 1, v 2⟩, by simp⟩
  left_inv x := by
    have hx : (x : ℍ[R,a,b]).re = 0 := x.property
    ext <;> simp [hx]
  right_inv _ := by ext i; fin_cases i <;> simp
  map_app' x := by
    have hx : (x : ℍ[R,a,b]).re = 0 := x.property
    simp [normForm_apply_coordinates, hx, Fin.sum_univ_three]
    ring

@[simp]
theorem pureNormFormIsometryEquivWeightedSumSquares_apply
    (x : LinearMap.ker (reₗ a (0 : R) b)) :
    pureNormFormIsometryEquivWeightedSumSquares a b x =
      ![(x : ℍ[R,a,b]).imI, (x : ℍ[R,a,b]).imJ, (x : ℍ[R,a,b]).imK] := (rfl)

@[simp]
theorem pureNormFormIsometryEquivWeightedSumSquares_symm_apply (v : Fin 3 → R) :
    (pureNormFormIsometryEquivWeightedSumSquares a b).symm v =
      ⟨⟨0, v 0, v 1, v 2⟩, by simp⟩ := (rfl)

/-- **The pure norm form of `ℍ[R,a,b]` is `⟨-a, -b, ab⟩`.** -/
theorem equivalent_pureNormForm_weightedSumSquares :
    (pureNormForm a b).Equivalent (weightedSumSquares R ![-a, -b, a * b]) :=
  ⟨pureNormFormIsometryEquivWeightedSumSquares a b⟩

end Diagonal

/-- **Definite quaternion algebras.** Over a strictly ordered commutative ring, the norm form
`⟨1, -a, -b, ab⟩` of `ℍ[R,a,b]` is positive definite when `a < 0` and `b < 0`; the Hamilton
quaternions `ℍ[R,-1,-1]` are the basic example. -/
theorem posDef_normForm_of_neg [LinearOrder R] [IsStrictOrderedRing R] {a b : R} (ha : a < 0)
    (hb : b < 0) : (normForm a 0 b).PosDef := by
  have hw : ∀ i, 0 < ![(1 : R), -a, -b, a * b] i := by
    intro i
    fin_cases i <;> simp [ha, hb, mul_pos_of_neg_of_neg ha hb]
  convert ((QuadraticMap.posDef_weightedSumSquares_iff _).mpr hw).comp
    (normFormIsometryEquivWeightedSumSquares a b).toLinearMap
    (normFormIsometryEquivWeightedSumSquares a b).injective
  ext x
  exact ((normFormIsometryEquivWeightedSumSquares a b).map_app x).symm

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

/-- Mathlib's `Quaternion.normSq` is the norm form of `ℍ[R] = ℍ[R,-1,0,-1]`. -/
theorem normSq_eq_normForm (x : ℍ[R]) :
    normSq x = QuaternionAlgebra.normForm (-1) 0 (-1) x := by
  rw [QuaternionAlgebra.normForm_apply, normSq_def]

/-- A Hamilton quaternion is unitary exactly when its norm-square is one. -/
theorem mem_unitary_iff_normSq_eq_one (x : ℍ[R]) :
    x ∈ unitary ℍ[R] ↔ normSq x = 1 := by
  rw [normSq_eq_normForm, QuaternionAlgebra.mem_unitary_iff_normForm_eq_one]

/-- The quaternion underlying a unitary Hamilton quaternion has norm-square one. -/
@[simp]
theorem normSq_coe_unitary_eq_one (x : unitary ℍ[R]) : normSq (x : ℍ[R]) = 1 :=
  (mem_unitary_iff_normSq_eq_one _).mp x.property

end Quaternion

end
