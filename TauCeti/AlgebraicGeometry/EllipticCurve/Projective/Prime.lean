/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.CoordinateRing
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.MvPolynomial.Division

/-!
# The projective Weierstrass polynomial is prime

For a Weierstrass curve `W'` over an integral domain `R`, the homogeneous Weierstrass polynomial

`Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)`

is a prime element of `R[X, Y, Z]`, so the homogeneous coordinate ring
`WeierstrassCurve.Projective.CoordinateRing W'` is an integral domain. No ellipticity hypothesis
is needed.

Over any commutative ring `R`, the Weierstrass polynomial is, up to sign, a monic cubic in `X`
over `R[Y, Z]`. Hence the class of `Z` is a nonzerodivisor of the homogeneous coordinate ring, and
the class of `Y` is a nonzerodivisor modulo it: dividing by the monic cubic, a class is a multiple
of `Z` exactly when the coefficients of its remainder are.

## Main results

* `WeierstrassCurve.Projective.prime_polynomial`: over an integral domain, the Weierstrass
  polynomial in projective coordinates is prime.
* `WeierstrassCurve.Projective.instIsDomainCoordinateRing`: over an integral domain, the
  homogeneous coordinate ring of a Weierstrass curve is an integral domain.
* `WeierstrassCurve.Projective.coord_two_mem_nonZeroDivisors`: over any commutative ring, the
  class of `Z` is a nonzerodivisor of the homogeneous coordinate ring.
* `WeierstrassCurve.Projective.coord_two_dvd_of_dvd_coord_one_mul`: over any commutative ring, if
  the class of `Z` divides the class of `Y` times `a`, it divides `a`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.

## Provenance

Adapted from AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit
`c3415f32a313e19ace43e05479aeaa0d56ca287a`, file
`projects/ModularCurves/ModularCurves/ForMathlib/WeierstrassProjectivePrime.lean`, declarations
`WeierstrassCurve.projective_polynomial_prime` and `ModularCurves.instIsDomainProjCoordRing`,
which treat Weierstrass curves over a field; here the base is any integral domain, and the
coordinate ring is `WeierstrassCurve.Projective.CoordinateRing`.

`coord_two_mem_nonZeroDivisors` corresponds, at the same commit, to
`chart_isLocalizationElem_nonZeroDivisor` in the file
`projects/ModularCurves/ModularCurves/EllipticCurve/PoleFiltration.lean`, which rests on
`zChart_z_nonZeroDivisor` and `infChart_t_nonZeroDivisor` of that file. The source shows, chart by
chart, that the class of `Z` is a nonzerodivisor of the dehomogenised coordinate rings of the
charts `D₊(X)` and `D₊(Y)`: on `D₊(X)` because the dehomogenised cubic has constant coefficient
`-1` as a polynomial in `Z`, on `D₊(Y)` because it is, up to sign, monic in `X`. Here the
statement is made once, for the homogeneous coordinate ring, by the second of these arguments.
The injectivity of the restrictions `A_{(Xⱼ)} → A_{(XⱼZ)}`, which is what the source draws from
the statements on the charts, follows from it by `HomogeneousLocalization.awayMap_injective`.
-/

public section

open MvPolynomial
open scoped Polynomial

namespace WeierstrassCurve.Projective

variable {R : Type*} [CommRing R] (W' : Projective R)

-- The negative of the Weierstrass polynomial in projective coordinates, as a monic cubic in `X`
-- over `R[Y, Z]`, where `Y` and `Z` are the variables `X 0` and `X 1` of `R[Y, Z]`.
private noncomputable def cubic : (MvPolynomial (Fin 2) R)[X] :=
  Cubic.toPoly ⟨1, X 1 * C W'.a₂, X 1 * (C W'.a₄ * X 1 - C W'.a₁ * X 0),
    X 1 * (C W'.a₆ * X 1 ^ 2 - C W'.a₃ * X 0 * X 1 - X 0 ^ 2)⟩

private theorem finSuccEquiv_polynomial : finSuccEquiv R 2 W'.polynomial = -W'.cubic := by
  have hX1 : finSuccEquiv R 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hX2 : finSuccEquiv R 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  have hC (a : R) : finSuccEquiv R 2 (C a) = Polynomial.C (C a) := (finSuccEquiv R 2).commutes a
  simp only [polynomial, cubic, Cubic.toPoly, map_add, map_sub, map_mul, map_pow, map_one,
    one_mul, finSuccEquiv_X_zero, hX1, hX2, hC]
  ring

private theorem monic_cubic : W'.cubic.Monic := Cubic.monic_of_a_eq_one'

/-- The class of the homogeneous coordinate `Z` is a nonzerodivisor of the homogeneous coordinate
ring `R[X, Y, Z] ⧸ (W'(X, Y, Z))` of a Weierstrass curve. -/
theorem coord_two_mem_nonZeroDivisors : W'.coord 2 ∈ nonZeroDivisors W'.CoordinateRing := by
  -- as a polynomial in `X` over `R[Y, Z]`, the Weierstrass polynomial is the negative of the
  -- monic `cubic`, so a class vanishes exactly when the remainder modulo `cubic` does
  have key (q : MvPolynomial (Fin 3) R) : Ideal.Quotient.mk (Ideal.span {W'.polynomial}) q = 0 ↔
      finSuccEquiv R 2 q %ₘ W'.cubic = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_dvd, ← map_dvd_iff (finSuccEquiv R 2), finSuccEquiv_polynomial,
      Polynomial.modByMonic_eq_zero_iff_dvd W'.monic_cubic]
    exact neg_dvd (a := W'.cubic)
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  -- `Z` is a constant of `R[Y, Z][X]`, so the remainder of `Z * p` is `Z` times that of `p`
  rw [← map_mul, key, map_mul, ← Fin.succ_one_eq_two, finSuccEquiv_X_succ,
    ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic] at hx
  -- and `Z` is a nonzerodivisor of `R[Y, Z]`, so it acts injectively on polynomials over it
  rw [key]
  exact isRegular_X.left.isSMulRegular.polynomial.right_eq_zero_of_smul hx

-- Two classes agree exactly when the cubic divides the difference of their images in `R[Y, Z][X]`.
private theorem mk_eq_mk_iff (p q : MvPolynomial (Fin 3) R) :
    Ideal.Quotient.mk (Ideal.span {W'.polynomial}) p = Ideal.Quotient.mk _ q ↔
      W'.cubic ∣ finSuccEquiv R 2 p - finSuccEquiv R 2 q := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_dvd_iff (finSuccEquiv R 2), map_sub,
    finSuccEquiv_polynomial]
  exact neg_dvd (a := W'.cubic)

/-- **`Y` is a nonzerodivisor modulo `Z`** in the homogeneous coordinate ring of a Weierstrass
curve: if the class of `Z` divides the class of `Y` times `a`, it divides `a`. Modulo `Z` the
equation becomes `X³ = 0`, which does not involve `Y`. -/
theorem coord_two_dvd_of_dvd_coord_one_mul {a : W'.CoordinateRing}
    (h : W'.coord 2 ∣ W'.coord 1 * a) : W'.coord 2 ∣ a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, hb⟩ := h
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  -- in `R[Y, Z][X]`, the variables `Y` and `Z` are the constants `X 0` and `X 1`
  have hY : finSuccEquiv R 2 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hZ : finSuccEquiv R 2 (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
  set P := finSuccEquiv R 2 p with hP
  -- the remainders of `Y p` and `Z q` modulo the monic cubic agree
  have hrem : (X 0 : MvPolynomial (Fin 2) R) • (P %ₘ W'.cubic) =
      (X 1 : MvPolynomial (Fin 2) R) • (finSuccEquiv R 2 q %ₘ W'.cubic) := by
    rw [← map_mul, ← map_mul, mk_eq_mk_iff, map_mul, map_mul, hY, hZ] at hb
    rw [← Polynomial.smul_modByMonic, ← Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul]
    exact Polynomial.modByMonic_eq_of_dvd_sub W'.monic_cubic hb
  -- so `Z` divides every coefficient of the remainder of `p`, as `Z ∤ Y`
  obtain ⟨T, hT⟩ : Polynomial.C (X 1 : MvPolynomial (Fin 2) R) ∣ P %ₘ W'.cubic := by
    refine (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i ↦ ?_
    have hi := congrArg (fun r : (MvPolynomial (Fin 2) R)[X] ↦ r.coeff i) hrem
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hi
    simpa using (MvPolynomial.X_pow_dvd_X_pow_mul_iff (R := R) (by decide : (1 : Fin 2) ≠ 0)
      (k := 1) (l := 1)).mp (by simpa using Dvd.intro _ hi.symm)
  -- and `p` is congruent to `Z` times the polynomial `T` modulo the cubic
  refine ⟨Ideal.Quotient.mk _ ((finSuccEquiv R 2).symm T), ?_⟩
  rw [← map_mul, mk_eq_mk_iff, map_mul, hZ, AlgEquiv.apply_symm_apply, ← hT, ← hP]
  exact ⟨P /ₘ W'.cubic, by linear_combination -(Polynomial.modByMonic_add_div P W'.cubic)⟩

private theorem map_cubic {S : Type*} [CommRing S] (f : R →+* S) :
    (W'.map f).cubic = W'.cubic.map (MvPolynomial.map f) := by
  simp [cubic, ← Cubic.map_toPoly, Cubic.map]

private theorem irreducible_cubic [IsDomain R] : Irreducible W'.cubic := by
  -- the cubic is Eisenstein at the prime `Z`
  have hP : (Ideal.span {(X 1 : MvPolynomial (Fin 2) R)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime prime_X
  have hdeg : W'.cubic.natDegree = 3 := Cubic.natDegree_of_a_ne_zero' one_ne_zero
  refine (W'.monic_cubic.isEisensteinAt_of_mem_of_notMem hP.ne_top (fun {n} hn ↦ ?_) ?_).irreducible
    hP W'.monic_cubic.isPrimitive (by lia)
  · rw [hdeg] at hn
    interval_cases n <;> simp [cubic, Ideal.mem_span_singleton]
  · -- the constant coefficient `Z (a₆Z² - a₃YZ - Y²)` is not divisible by `Z²`, as `Z ∤ Y²`
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two, cubic, Cubic.coeff_eq_d,
      isRegular_X.left.dvd_cancel_left,
      dvd_sub_right (Dvd.intro (C W'.a₆ * X 1 - C W'.a₃ * X 0) (by ring))]
    simp [X_pow_eq_monomial]

private theorem prime_cubic [IsDomain R] : Prime W'.cubic := by
  -- the cubic stays irreducible, hence prime, over the factorial ring `K[Y, Z]`, where `K` is the
  -- fraction field of `R`
  have hK := (irreducible_cubic (W'.map (algebraMap R (FractionRing R)))).prime
  rw [map_cubic] at hK
  -- divisibility by a monic polynomial descends along `R[Y, Z] ⊆ K[Y, Z]`
  refine ⟨W'.monic_cubic.ne_zero, fun hu ↦ hK.not_isUnit (hu.map (Polynomial.mapRingHom _)),
    fun a b h ↦ ?_⟩
  simp only [← Polynomial.map_dvd_map _ (MvPolynomial.map_injective (algebraMap R (FractionRing R))
    (IsFractionRing.injective R (FractionRing R))) W'.monic_cubic, Polynomial.map_mul] at h ⊢
  exact hK.dvd_or_dvd h

/-- Over an integral domain, the Weierstrass polynomial
`Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)` in projective coordinates is prime in
`R[X, Y, Z]`. Its irreducibility follows by `Prime.irreducible`; compare
`WeierstrassCurve.Affine.irreducible_polynomial` for the affine Weierstrass polynomial. -/
theorem prime_polynomial [IsDomain R] : Prime W'.polynomial := by
  rw [← MulEquiv.prime_iff (finSuccEquiv R 2), finSuccEquiv_polynomial]
  exact W'.prime_cubic.neg

/-- Over an integral domain, the homogeneous coordinate ring of a Weierstrass curve is an integral
domain; compare the corresponding instance on the affine coordinate ring
`WeierstrassCurve.Affine.CoordinateRing`. -/
instance [IsDomain R] : IsDomain W'.CoordinateRing :=
  have := Ideal.isPrime_span_singleton_of_prime W'.prime_polynomial
  inferInstance

end WeierstrassCurve.Projective
