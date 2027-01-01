/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import TauCeti.Algebra.Quaternion.Map
public import TauCeti.Algebra.Quaternion.ReducedTrace
import Mathlib.FieldTheory.Minpoly.Field
import TauCeti.Algebra.Polynomial.Coeff.Basic
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Algebra.Quaternion.CentralSimple

/-!
# The reduced characteristic polynomial of a quaternion

The **reduced characteristic polynomial** of a quaternion `x ∈ ℍ[R,c₁,c₂,c₃]` over a commutative
ring `R` is `X² - trd(x) X + nrd(x)`, where `trd(x) = x + star x` is the reduced trace
`QuaternionAlgebra.reducedTrace` and `nrd(x) = x * star x` is the reduced norm, the norm form
`QuaternionAlgebra.normForm`. It is the polynomial which becomes the characteristic polynomial of a
`2 × 2` matrix in every splitting of the algebra. The quaternion `x` is a root of it, and over a
field it is the minimal polynomial of every `x` that is not a scalar.

## Main definitions

* `QuaternionAlgebra.reducedCharpoly`: the reduced characteristic polynomial.

## Main results

* `QuaternionAlgebra.reducedCharpoly_eq_iff`: two quaternions, possibly in different algebras, have
  the same reduced characteristic polynomial exactly when they have the same reduced trace and the
  same reduced norm.
* `QuaternionAlgebra.aeval_reducedCharpoly`: a quaternion is a root of its reduced characteristic
  polynomial.
* `QuaternionAlgebra.reducedCharpoly_eq_of_isConj`: it only depends on the conjugacy class.
* `QuaternionAlgebra.reducedCharpoly_smul`: multiplying a quaternion by a scalar scales the roots.
* `QuaternionAlgebra.reducedCharpoly_map`: it is compatible with changes of coefficients.
* `QuaternionAlgebra.minpoly_eq_reducedCharpoly`: over a field, it is the minimal polynomial of a
  non-scalar quaternion.
* `QuaternionAlgebra.reducedCharpoly_eq_of_irreducible_of_aeval_eq_zero`: over a field, a monic
  irreducible quadratic polynomial is the reduced characteristic polynomial of each of its roots.
* `QuaternionAlgebra.reducedCharpoly_eq_X_sub_C_mul_X_sub_C_iff`: in a quaternion division algebra,
  only the scalars have a split reduced characteristic polynomial.
* `QuaternionAlgebra.separable_reducedCharpoly_iff`: over a field, an irreducible reduced
  characteristic polynomial is separable exactly when `2 ≠ 0` or the reduced trace is nonzero.
* `QuaternionAlgebra.isConj_iff_reducedCharpoly_eq`: two elements of a quaternion division algebra
  are conjugate exactly when they have the same reduced characteristic polynomial.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288, Springer (2021), §3.3 and
  §7.7.
-/

public section

open Polynomial

open scoped Quaternion

namespace QuaternionAlgebra

section CommRing

variable {R : Type*} [CommRing R] (c₁ c₂ c₃ : R)

/-- The **reduced characteristic polynomial** `X² - trd(x) X + nrd(x)` of a quaternion `x`. -/
noncomputable def reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) : R[X] :=
  X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x)

theorem reducedCharpoly_def (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly c₁ c₂ c₃ x =
      X ^ 2 - C (reducedTrace c₁ c₂ c₃ x) * X + C (normForm c₁ c₂ c₃ x) := (rfl)

theorem monic_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) : (reducedCharpoly c₁ c₂ c₃ x).Monic := by
  rw [reducedCharpoly_def]
  exact monic_X_sq_sub_C_mul_X_add_C _ _

@[simp]
theorem natDegree_reducedCharpoly [Nontrivial R] (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).natDegree = 2 := by
  rw [reducedCharpoly_def]
  compute_degree!

@[simp]
theorem coeff_zero_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff 0 = normForm c₁ c₂ c₃ x := by
  simp [reducedCharpoly_def]

@[simp]
theorem coeff_one_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) :
    (reducedCharpoly c₁ c₂ c₃ x).coeff 1 = -reducedTrace c₁ c₂ c₃ x := by
  simp [reducedCharpoly_def, coeff_X_pow]

variable {c₁ c₂ c₃}

/-- Two quaternions, possibly in different algebras, have the same reduced characteristic
polynomial exactly when they have the same reduced trace and the same reduced norm. -/
theorem reducedCharpoly_eq_iff {d₁ d₂ d₃ : R} {x : ℍ[R,c₁,c₂,c₃]} {y : ℍ[R,d₁,d₂,d₃]} :
    reducedCharpoly c₁ c₂ c₃ x = reducedCharpoly d₁ d₂ d₃ y ↔
      reducedTrace c₁ c₂ c₃ x = reducedTrace d₁ d₂ d₃ y ∧
        normForm c₁ c₂ c₃ x = normForm d₁ d₂ d₃ y := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ht, hn⟩ ↦ by rw [reducedCharpoly_def, reducedCharpoly_def, ht, hn]⟩
  · simpa using congrArg (fun p : R[X] ↦ p.coeff 1) h
  · simpa using congrArg (fun p : R[X] ↦ p.coeff 0) h

/-- A quaternion is a root of its reduced characteristic polynomial. -/
@[simp]
theorem aeval_reducedCharpoly (x : ℍ[R,c₁,c₂,c₃]) :
    aeval x (reducedCharpoly c₁ c₂ c₃ x) = 0 := by
  -- `x² - (x + star x) x + nrd(x) = nrd(x) - star x * x`, and `star x * x = nrd(x)`
  simp only [reducedCharpoly_def, map_add, map_sub, map_mul, aeval_X_pow, aeval_C, aeval_X,
    coe_algebraMap]
  rw [coe_reducedTrace, add_mul, star_mul_self]
  noncomm_ring

/-- The reduced characteristic polynomial of a scalar `r` is `(X - r)²`. -/
@[simp]
theorem reducedCharpoly_coe (r : R) :
    reducedCharpoly c₁ c₂ c₃ (r : ℍ[R,c₁,c₂,c₃]) = (X - C r) ^ 2 := by
  rw [reducedCharpoly_def, reducedTrace_coe, normForm_coe]
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- A scalar quaternion has a reducible reduced characteristic polynomial. -/
theorem notMem_range_algebraMap_of_irreducible_reducedCharpoly {x : ℍ[R,c₁,c₂,c₃]}
    (hx : Irreducible (reducedCharpoly c₁ c₂ c₃ x)) :
    x ∉ (algebraMap R ℍ[R,c₁,c₂,c₃]).range := by
  rintro ⟨r, rfl⟩
  rw [coe_algebraMap, reducedCharpoly_coe] at hx
  exact not_irreducible_pow (by decide) hx

@[simp]
theorem reducedCharpoly_star (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly c₁ c₂ c₃ (star x) = reducedCharpoly c₁ c₂ c₃ x := by
  rw [reducedCharpoly_eq_iff]
  exact ⟨reducedTrace_star _ _ _ x, normForm_star _ _ _ x⟩

/-- Conjugate quaternions have the same reduced characteristic polynomial. -/
theorem reducedCharpoly_eq_of_isConj {x y : ℍ[R,c₁,c₂,c₃]} (h : IsConj x y) :
    reducedCharpoly c₁ c₂ c₃ x = reducedCharpoly c₁ c₂ c₃ y := by
  obtain ⟨u, hu⟩ := h
  have hy : y = u * x * ↑u⁻¹ := by rw [hu.eq, Units.mul_inv_cancel_right]
  rw [reducedCharpoly_eq_iff, hy]
  constructor
  · rw [reducedTrace_mul_comm, Units.inv_mul_cancel_left]
  · rw [normForm_mul, normForm_mul, mul_right_comm, mul_comm (normForm _ _ _ (u : ℍ[R,c₁,c₂,c₃])),
      normForm_units_inv_mul, one_mul]

/-- Multiplying a quaternion by a scalar `r` scales the roots of its reduced characteristic
polynomial by `r`. -/
@[simp]
theorem reducedCharpoly_smul (r : R) (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly c₁ c₂ c₃ (r • x) = (reducedCharpoly c₁ c₂ c₃ x).scaleRoots r := by
  nontriviality R
  ext n
  rw [coeff_scaleRoots, natDegree_reducedCharpoly]
  obtain _ | _ | _ | n := n
  · simp [QuadraticMap.map_smul, sq, mul_comm]
  · simp [mul_comm]
  · simp [reducedCharpoly_def]
  · simp [reducedCharpoly_def]

/-- A change of coefficients applies to the coefficients of the reduced characteristic
polynomial. -/
@[simp]
theorem reducedCharpoly_map {S : Type*} [CommRing S] {d₁ d₂ d₃ : S} (f : R →+* S)
    (h₁ : f c₁ = d₁) (h₂ : f c₂ = d₂) (h₃ : f c₃ = d₃) (x : ℍ[R,c₁,c₂,c₃]) :
    reducedCharpoly d₁ d₂ d₃ (TauCeti.QuaternionAlgebra.map c₁ c₂ c₃ f h₁ h₂ h₃ x) =
      (reducedCharpoly c₁ c₂ c₃ x).map f := by
  simp [reducedCharpoly_def]

end CommRing

section Field

variable {F : Type*} [Field F] {c₁ c₂ c₃ : F}

/-- **The minimal polynomial of a quaternion.** Over a field, the minimal polynomial of a quaternion
that is not a scalar is its reduced characteristic polynomial. -/
theorem minpoly_eq_reducedCharpoly {x : ℍ[F,c₁,c₂,c₃]}
    (hx : x ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range) :
    minpoly F x = reducedCharpoly c₁ c₂ c₃ x := by
  have hxF : IsIntegral F x := .of_finite F x
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxF) (monic_reducedCharpoly _ _ _ x)
    (minpoly.dvd F x (aeval_reducedCharpoly x)) ?_).symm
  rw [natDegree_reducedCharpoly]
  exact (minpoly.two_le_natDegree_iff hxF).2 hx

/-- Over a field, a monic irreducible quadratic polynomial is the reduced characteristic polynomial
of each of its roots in a quaternion algebra. -/
theorem reducedCharpoly_eq_of_irreducible_of_aeval_eq_zero {p : F[X]} (hp : Irreducible p)
    (hm : p.Monic) (hdeg : p.natDegree = 2) {x : ℍ[F,c₁,c₂,c₃]} (hx : aeval x p = 0) :
    reducedCharpoly c₁ c₂ c₃ x = p := by
  have hmin : p = minpoly F x := minpoly.eq_of_irreducible_of_monic hp hx hm
  rw [hmin, minpoly_eq_reducedCharpoly]
  exact (minpoly.two_le_natDegree_iff (.of_finite F x)).1 (hmin ▸ hdeg.ge)

/-- In a quaternion algebra without zero divisors, the reduced characteristic polynomial of `x` is
irreducible exactly when `x` is not a scalar. -/
theorem irreducible_reducedCharpoly_iff [IsDomain ℍ[F,c₁,c₂,c₃]] {x : ℍ[F,c₁,c₂,c₃]} :
    Irreducible (reducedCharpoly c₁ c₂ c₃ x) ↔ x ∉ (algebraMap F ℍ[F,c₁,c₂,c₃]).range :=
  ⟨notMem_range_algebraMap_of_irreducible_reducedCharpoly, fun hx ↦
    minpoly_eq_reducedCharpoly hx ▸ minpoly.irreducible (.of_finite F x)⟩

/-- In a quaternion algebra without zero divisors, the reduced characteristic polynomial of `x` is
`(X - a) * (X - b)` exactly when `a = b` and `x` is the scalar `a`. In the split algebra this fails
for a diagonal matrix with two different eigenvalues. -/
theorem reducedCharpoly_eq_X_sub_C_mul_X_sub_C_iff [IsDomain ℍ[F,c₁,c₂,c₃]] {x : ℍ[F,c₁,c₂,c₃]}
    {a b : F} :
    reducedCharpoly c₁ c₂ c₃ x = (X - C a) * (X - C b) ↔
      a = b ∧ x = algebraMap F ℍ[F,c₁,c₂,c₃] a := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ : x ∈ (algebraMap F ℍ[F,c₁,c₂,c₃]).range := by
      by_contra hx
      exact (irreducible_reducedCharpoly_iff.2 hx).not_isRoot_of_natDegree_ne_one (by simp)
        (x := a) (by simp [h])
    rw [coe_algebraMap, reducedCharpoly_coe] at h
    have ha : a = r := by simpa [sub_eq_zero] using congrArg (eval a) h
    have hb : b = r := by simpa [sub_eq_zero] using congrArg (eval b) h
    exact ⟨ha.trans hb.symm, by rw [ha]⟩
  · rintro ⟨rfl, rfl⟩
    rw [coe_algebraMap, reducedCharpoly_coe, sq]

/-- An irreducible reduced characteristic polynomial is separable exactly when two is nonzero in `F`
or the reduced trace of the quaternion is nonzero. -/
theorem separable_reducedCharpoly_iff {x : ℍ[F,c₁,c₂,c₃]}
    (hx : Irreducible (reducedCharpoly c₁ c₂ c₃ x)) :
    (reducedCharpoly c₁ c₂ c₃ x).Separable ↔ (2 : F) ≠ 0 ∨ reducedTrace c₁ c₂ c₃ x ≠ 0 := by
  rw [separable_iff_derivative_ne_zero hx, ← not_and_or, not_iff_not, reducedCharpoly_def]
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C_mul_X, derivative_C]
  refine ⟨fun h ↦ ?_, fun ⟨h2, ht⟩ ↦ by simp [h2, ht]⟩
  have h0 : reducedTrace c₁ c₂ c₃ x = 0 := by simpa using congrArg (eval 0) h
  exact ⟨by simpa [h0] using congrArg (eval 1) h, h0⟩

/-- **Conjugacy in a quaternion division algebra.** Two elements of a quaternion algebra without
zero divisors are conjugate exactly when they have the same reduced characteristic polynomial. In
the split algebra this fails: a unipotent matrix has the characteristic polynomial of the identity.

The algebra need not be central: when it is not, it is a purely inseparable field extension of `F`
in characteristic two, where `x` is determined by its reduced norm `x²`. -/
theorem isConj_iff_reducedCharpoly_eq [IsDomain ℍ[F,c₁,c₂,c₃]] {x y : ℍ[F,c₁,c₂,c₃]} :
    IsConj x y ↔ reducedCharpoly c₁ c₂ c₃ x = reducedCharpoly c₁ c₂ c₃ y := by
  refine ⟨reducedCharpoly_eq_of_isConj, fun h ↦ ?_⟩
  obtain ⟨ht, hn⟩ := reducedCharpoly_eq_iff.1 h
  have han := (isDomain_iff_anisotropic_normForm c₁ c₂ c₃).1 inferInstance
  by_cases hz : ∃ z, y * z - z * star x ≠ 0
  · -- `u = y z - z (star x)` satisfies `u x = y u`, as `x` and `y` have the same trace and norm
    obtain ⟨z, hz⟩ := hz
    obtain ⟨u, hu⟩ := (anisotropic_normForm_iff c₁ c₂ c₃).1 han _ hz
    refine ⟨u, ?_⟩
    have hyy : y * y = y * (x + star x) - star x * x := by
      rw [← coe_reducedTrace, ht, coe_reducedTrace, star_mul_self, hn, ← self_mul_star]
      noncomm_ring
    have h₁ : (x + star x) * z = z * (x + star x) := by
      rw [← coe_reducedTrace, coe_commutes]
    have h₂ : star x * x * z = z * (star x * x) := by rw [star_mul_self, coe_commutes]
    rw [SemiconjBy, hu, mul_sub, ← mul_assoc y y, hyy, sub_mul _ _ z, mul_assoc y (x + star x), h₁,
      h₂]
    noncomm_ring
  · -- otherwise `y = star x` is central, and then `star x = x`
    push Not at hz
    obtain rfl : y = star x := by simpa [sub_eq_zero] using hz 1
    have hc₃ := TauCeti.QuaternionAlgebra.j_sq_ne_zero_of_isDomain c₁ c₂ c₃
    have hx := TauCeti.QuaternionAlgebra.star_eq_self_of_mem_center (IsRegular.of_ne_zero hc₃).left
      (Subalgebra.mem_center_iff.2 fun z ↦ (sub_eq_zero.1 (hz z)).symm)
    rw [star_star] at hx
    exact hx ▸ .refl _

end Field

end QuaternionAlgebra
