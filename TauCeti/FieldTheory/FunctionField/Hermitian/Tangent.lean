/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
public import TauCeti.RingTheory.Algebraic.Basic
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Lines and tangents on Hermitian function fields

Affine residues satisfy the Hermitian equation. In exponential characteristic `p`, the tangent
identity for `q = p ^ n` computes the tangent's order at every affine rational place.
Lines are nonzero and lie in `L((q + 1) P_∞)`, so a line function has at most `q + 1` zeros
counted with degree. These facts do not require automorphism or Weierstrass-gap theory.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4.
-/

public section

open TauCeti.AlgebraicGeometry

namespace TauCeti.IsHermitianCoordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Rational points lie on the affine curve**: residues `a, b` of coordinates satisfying
`y ^ q + y = x ^ (q + 1)` satisfy the same equation, for any natural exponent `q`. -/
theorem pow_add_self_eq_pow_succ {q : ℕ} {x y : F}
    (hxy : y ^ q + y = x ^ (q + 1)) {Q : Place K F} {a b : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1)
    (hb : Q.valuation (y - algebraMap K F b) < 1) : b ^ q + b = a ^ (q + 1) := by
  have hreg {z : F} {c : K} (hz : Q.valuation (z - algebraMap K F c) < 1) :
      Q.valuation z ≤ 1 := by
    apply Q.mem_integers_iff.mp
    simpa only [sub_add_cancel] using
      add_mem (Q.mem_integers_iff.mpr hz.le) (Q.algebraMap_mem_integers c)
  have hpow {z : F} {c : K} (hz : Q.valuation (z - algebraMap K F c) < 1) (m : ℕ) :
      Q.valuation (z ^ m - algebraMap K F (c ^ m)) < 1 := by
    rw [map_pow]
    exact lt_of_le_of_lt (Q.valuation.map_pow_sub_pow_le (hreg hz)
      (Q.mem_integers_iff.mp (Q.algebraMap_mem_integers c)) m) (by simpa using hz)
  refine Q.eq_of_valuation_sub_lt_one (f := y ^ q + y) ?_ ?_
  · rw [map_add, add_sub_add_comm]
    exact Valuation.map_add_lt _ (hpow hb q) hb
  · rw [hxy]
    exact hpow ha (q + 1)

/-- **The tangent equation**: if `(a, b)` and `(x, y)` lie on
`Y ^ q + Y = X ^ (q + 1)` for `q = p ^ n`, then `T = y - b - a ^ q (x - a)` satisfies
`T ^ q + T = (x - a) ^ q (x - a ^ (q ^ 2))`. This holds over any commutative ring
of exponential characteristic `p`. -/
theorem tangent_pow_add_self {R : Type*} [CommRing R] {p n : ℕ} [ExpChar R p]
    {a b : R} (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) (x y : R)
    (hxy : y ^ p ^ n + y = x ^ (p ^ n + 1)) :
    (y - b - a ^ p ^ n * (x - a)) ^ p ^ n + (y - b - a ^ p ^ n * (x - a)) =
      (x - a) ^ p ^ n * (x - a ^ (p ^ n) ^ 2) := by
  simp only [sub_pow_expChar_pow, mul_pow]
  linear_combination hxy - hab

section Membership

variable {q : ℕ} {x y : F} (h : IsHermitianCoordinates K q x y)
include h

/-- **Lines through a point have their poles at infinity**: every function
`y - b - c (x - a)` lies in `L((q + 1) P_∞)`. -/
theorem sub_sub_mul_sub_mem_riemannRochSpace (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    (a b c : K) :
    y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a) ∈
      riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) := by
  have hxR (R : Place K F) (hR : R ≠ P) : 0 ≤ R.ord x :=
    not_lt.mp fun hlt ↦ hR ((h.existsUnique_ord_x_neg hq).unique hlt hP)
  have hx : x ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_x.ne_zero).mpr
      ⟨by rw [h.ord_x_eq_of_ord_x_neg hq hP]; omega, hxR⟩
  have hy : y ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    (mem_riemannRochSpace_zsmul_ofPoint_iff h.transcendental_y.ne_zero).mpr
      ⟨by rw [h.ord_y_eq_of_ord_x_neg hq hP],
        fun R hR ↦ h.ord_y_nonneg_of_ord_x_nonneg hq (hxR R hR)⟩
  have h1 : (1 : F) ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) :=
    one_mem_riemannRochSpace_iff.mpr (zsmul_nonneg (WeilDivisor.ofPoint_nonneg P) (by omega))
  have hc (d : K) :
      algebraMap K F d ∈ riemannRochSpace (((q : ℤ) + 1) • WeilDivisor.ofPoint P) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ d h1
  rw [← Algebra.smul_def]
  exact sub_mem (sub_mem hy (hc b)) (Submodule.smul_mem _ c (sub_mem hx (hc a)))

/-- **Line functions are nonzero**: `y - b - c (x - a) ≠ 0` for all `a, b, c ∈ K`, because `y` has
a pole of order `q + 1` at `P_∞`, while `b + c (x - a)` has a pole of order at most `q` there. -/
theorem sub_sub_mul_sub_ne_zero (hq : 1 < q) (a b c : K) :
    y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a) ≠ 0 := by
  intro hT
  obtain ⟨P, hP, -⟩ := h.existsUnique_ord_x_neg hq
  have hy : y = algebraMap K F b + algebraMap K F c * (x - algebraMap K F a) := by
    linear_combination hT
  have hxa : -(q : ℤ) ≤ P.ord (x - algebraMap K F a) := by
    have := P.min_ord_le_ord_add (f := x) (g := -algebraMap K F a)
      (by rw [← sub_eq_add_neg]; exact h.transcendental_x.sub_algebraMap_ne_zero a)
    rw [P.ord_neg, P.ord_algebraMap, h.ord_x_eq_of_ord_x_neg hq hP, ← sub_eq_add_neg] at this
    omega
  have hcx : -(q : ℤ) ≤ P.ord (algebraMap K F c * (x - algebraMap K F a)) := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [P.ord_mul ((map_ne_zero _).mpr hc) (h.transcendental_x.sub_algebraMap_ne_zero a),
        P.ord_algebraMap]
      omega
  have := P.min_ord_le_ord_add (by rw [← hy]; exact h.transcendental_y.ne_zero)
  rw [← hy, h.ord_y_eq_of_ord_x_neg hq hP, P.ord_algebraMap] at this
  omega

/-- **A line function has order at most `q + 1` away from infinity**: the effective divisor
`div T + (q + 1) P_∞` has degree `q + 1`. -/
theorem ord_sub_sub_mul_sub_le (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0) {a b c : K}
    {Q : Place K F} (hQP : Q ≠ P) :
    Q.ord (y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a)) ≤ (q : ℤ) + 1 := by
  have hD := (mem_riemannRochSpace_units_iff h.isFunctionField
    (z := Units.mk0 _ (h.sub_sub_mul_sub_ne_zero hq a b c))).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq hP a b c)
  simpa [Divisor.degree_add, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    h.degree_eq_one_of_ord_x_neg hq hP, WeilDivisor.coeff_ofPoint_of_ne hQP] using
    Divisor.coeff_le_degree h.isFunctionField hD Q

/-- **A line with a zero of order `q + 1` has no other zero away from infinity**: if a line
function vanishes to order `q + 1` at `Q₁ ≠ P_∞`, then `Q₁` is its only zero (at `P_∞` it has a
pole), since its effective zero divisor has degree `q + 1`. No rationality assumption on the two
places is needed. -/
theorem eq_of_ord_sub_sub_mul_sub_eq (hq : 1 < q) {P : Place K F} (hP : P.ord x < 0)
    {Q₁ Q₂ : Place K F} (hQ₁ : Q₁ ≠ P) (hQ₂ : Q₂ ≠ P) {a b c : K}
    (h₁ : Q₁.ord (y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a)) =
      (q : ℤ) + 1)
    (h₂ : 0 < Q₂.ord (y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a))) :
    Q₁ = Q₂ := by
  by_contra hne
  set T := y - algebraMap K F b - algebraMap K F c * (x - algebraMap K F a)
  let z : Fˣ := Units.mk0 T (h.sub_sub_mul_sub_ne_zero hq a b c)
  let D := Divisor.principal h.isFunctionField z + ((q : ℤ) + 1) • WeilDivisor.ofPoint P
  have hD : 0 ≤ D := (mem_riemannRochSpace_units_iff h.isFunctionField (z := z)).mp
    (h.sub_sub_mul_sub_mem_riemannRochSpace hq hP a b c)
  have hcoeff (Q : Place K F) (hQP : Q ≠ P) : D.coeff Q = Q.ord T := by
    simp [D, Divisor.coeff_principal, WeilDivisor.coeff_ofPoint_of_ne hQP, z]
  have hsub : 0 ≤ D - WeilDivisor.ofPoint Q₂ := WeilDivisor.sub_ofPoint_nonneg hD (by
    rw [hcoeff Q₂ hQ₂]
    omega)
  have hle := Divisor.coeff_le_degree h.isFunctionField hsub Q₁
  have hdeg : 1 ≤ (Q₂.degree : ℤ) := mod_cast Q₂.one_le_degree_of_isFunctionField h.isFunctionField
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hne, sub_zero,
    hcoeff Q₁ hQ₁, h₁] at hle
  simp [D, Divisor.degree_sub, Divisor.degree_add, Divisor.degree_zsmul,
    Divisor.degree_ofPoint, h.degree_eq_one_of_ord_x_neg hq hP] at hle
  omega

end Membership

section ExpChar

variable {p n : ℕ} [ExpChar K p] {x y : F} (h : IsHermitianCoordinates K (p ^ n) x y)
include h

/-- The tangent identity `tangent_pow_add_self` in `F`, for a point `(a, b)` of the affine curve
over `K`. -/
private theorem tangent_pow_add_self_algebraMap {a b : K}
    (hab : b ^ p ^ n + b = a ^ (p ^ n + 1)) :
    (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) ^ p ^ n +
        (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (x - algebraMap K F a) ^ p ^ n * (x - algebraMap K F (a ^ (p ^ n) ^ 2)) := by
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap K F).injective p
  have hab' := congrArg (algebraMap K F) hab
  simp only [map_add, map_pow] at hab'
  simpa only [← map_pow] using tangent_pow_add_self hab' x y h.equation

/-- At a place `Q` with `x(Q) = a` and `y(Q) = b`, the tangent `T` has order
`q · ord_Q (x - a) + ord_Q (x - a ^ (q ^ 2))`, because `T` vanishes at `Q` and so
`ord_Q (T ^ q + T) = ord_Q T`. -/
theorem ord_tangent_eq (hq : 1 < p ^ n) {Q : Place K F} {a b : K}
    (ha : Q.valuation (x - algebraMap K F a) < 1) (hb : Q.valuation (y - algebraMap K F b) < 1) :
    Q.ord (y - algebraMap K F b - algebraMap K F (a ^ p ^ n) * (x - algebraMap K F a)) =
      (p ^ n : ℕ) * Q.ord (x - algebraMap K F a) +
        Q.ord (x - algebraMap K F (a ^ (p ^ n) ^ 2)) := by
  have hab := pow_add_self_eq_pow_succ h.equation ha hb
  have hT0 := h.sub_sub_mul_sub_ne_zero hq a b (a ^ p ^ n)
  have hTid := h.tangent_pow_add_self_algebraMap hab
  set q := p ^ n
  set T := y - algebraMap K F b - algebraMap K F (a ^ q) * (x - algebraMap K F a)
  have hTv : Q.valuation T < 1 := by
    refine Valuation.map_sub_lt _ hb ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Q.mem_integers_iff).mp
      (Q.algebraMap_mem_integers _))) ha
  have hTpos : 0 < Q.ord T := (Q.valuation_lt_one_iff_ord_pos hT0).mp hTv
  have hlt : Q.ord T < Q.ord (T ^ q) := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    rw [Q.ord_pow]
    nlinarith
  have := congrArg Q.ord hTid
  rwa [Q.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hT0) hT0 hlt.ne', min_eq_right hlt.le,
    Q.ord_mul (pow_ne_zero _ (h.transcendental_x.sub_algebraMap_ne_zero a))
      (h.transcendental_x.sub_algebraMap_ne_zero _),
    Q.ord_pow] at this

end ExpChar

end TauCeti.IsHermitianCoordinates
