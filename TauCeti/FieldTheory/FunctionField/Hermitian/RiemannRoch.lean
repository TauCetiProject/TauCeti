/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Hermitian.Genus
import TauCeti.FieldTheory.FunctionField.Consequences.FirstPoleNumber
import TauCeti.FieldTheory.FunctionField.Hermitian.WeierstrassGaps
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective

/-!
# Riemann–Roch spaces at infinity of the Hermitian curve `y ^ 3 + y = x ^ 4`

Let `F = K(x, y)` with `y ^ 3 + y = x ^ 4` over a field `K` of characteristic `3`, of genus `3`,
and let `P_∞` be the pole of `x`. In characteristic `3` the projective curve
`X₁ ^ 3 X₂ + X₁ X₂ ^ 3 = X₀ ^ 4` is nonsingular, since its partial derivatives are `-X₀ ^ 3`,
`X₂ ^ 3` and `X₁ ^ 3`. The functions `x` and `y` have pole divisors `3 P_∞` and `4 P_∞`, so the
line at infinity cuts out `4 P_∞`. The theorems on smooth plane curves of degree `d = 4`
(`TauCeti.divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous` and
`TauCeti.riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous`) then show that
`4 P_∞` is canonical and that `L(4 P_∞)` is spanned by `1, x, y`.

## Main results

* `TauCeti.IsHermitianCoordinates.divisorClass_four_zsmul_ofPoint_eq_canonicalClass`: `4 P_∞` is
  a canonical divisor.
* `TauCeti.IsHermitianCoordinates.riemannRochSpace_four_zsmul_ofPoint_eq_span`,
  `TauCeti.IsHermitianCoordinates.mem_riemannRochSpace_four_zsmul_ofPoint_iff` and
  `TauCeti.IsHermitianCoordinates.mem_riemannRochSpace_three_zsmul_ofPoint_iff`:
  `L(4 P_∞) = K + K x + K y` and `L(3 P_∞) = K + K x`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 6.4 (Hermitian function fields) and Proposition 1.6.2 (canonical divisors).
-/

public section

namespace TauCeti.IsHermitianCoordinates

open AlgebraicGeometry _root_.MvPolynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The homogenized Hermitian equation `X₁ ^ 3 X₂ + X₁ X₂ ^ 3 - X₀ ^ 4` is homogeneous of
degree `4`. -/
private theorem isHomogeneous_quartic :
    (X 1 ^ 3 * X 2 + X 1 * X 2 ^ 3 - X 0 ^ 4 : MvPolynomial (Fin 3) K).IsHomogeneous 4 :=
  ((((isHomogeneous_X K 1).pow 3).mul (isHomogeneous_X K 2)).add
    ((isHomogeneous_X K 1).mul ((isHomogeneous_X K 2).pow 3))).sub ((isHomogeneous_X K 0).pow 4)

/-- In characteristic `3` the projective curve `X₁ ^ 3 X₂ + X₁ X₂ ^ 3 = X₀ ^ 4` is nonsingular:
its partial derivatives at `b` are `-b₀ ^ 3`, `b₂ ^ 3` and `b₁ ^ 3`, which vanish together only
at `b = 0`. -/
private theorem exists_aeval_pderiv_quartic_ne_zero (hchar : (3 : K) = 0) {L : Type*} [Field L]
    [Algebra K L] (b : Fin 3 → L) (hb : b ≠ 0)
    (_ : aeval b (X 1 ^ 3 * X 2 + X 1 * X 2 ^ 3 - X 0 ^ 4 : MvPolynomial (Fin 3) K) = 0) :
    ∃ l, aeval b (pderiv l (X 1 ^ 3 * X 2 + X 1 * X 2 ^ 3 - X 0 ^ 4 : MvPolynomial (Fin 3) K)) ≠
      0 := by
  have h3 : (3 : L) = 0 := by rw [← map_ofNat (algebraMap K L) 3, hchar, map_zero]
  have h4 : (4 : L) ≠ 0 := by
    rw [show (4 : L) = 3 + 1 by norm_num, h3, zero_add]
    exact one_ne_zero
  by_contra! hall
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  simp [pderiv_X, h3, h4] at h0 h1 h2
  exact hb (funext fun i ↦ by fin_cases i <;> assumption)

variable {x y : F} (h : IsHermitianCoordinates K 3 x y)
include h

/-- The point `(x : y : 1)` lies on the projective curve `X₁ ^ 3 X₂ + X₁ X₂ ^ 3 = X₀ ^ 4`. -/
private theorem aeval_quartic :
    aeval ![x, y, 1] (X 1 ^ 3 * X 2 + X 1 * X 2 ^ 3 - X 0 ^ 4 : MvPolynomial (Fin 3) K) = 0 := by
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination h.equation

section Infinity

variable {P : Place K F} (hP : P.ord x < 0)
include hP

private theorem ord_x : P.ord x = -3 := by
  simpa using h.ord_x_eq_of_ord_x_neg (by norm_num) hP

private theorem ord_y : P.ord y = -4 := by
  have := h.ord_y_eq_of_ord_x_neg (by norm_num) hP
  push_cast at this
  linarith

private theorem ord_x_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord x :=
  not_lt.mp fun hlt ↦ hQ ((h.existsUnique_ord_x_neg (by norm_num)).unique hlt hP)

private theorem ord_y_nonneg {Q : Place K F} (hQ : Q ≠ P) : 0 ≤ Q.ord y :=
  h.ord_y_nonneg_of_ord_x_nonneg (by norm_num) (h.ord_x_nonneg hP hQ)

private theorem sup_poles :
    Divisor.poles h.isFunctionField (Units.mk0 x h.transcendental_x.ne_zero) ⊔
      Divisor.poles h.isFunctionField (Units.mk0 y h.transcendental_y.ne_zero) =
      (4 : ℤ) • WeilDivisor.ofPoint P := by
  rw [Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (n := 3) h.isFunctionField
      (by simpa using h.ord_x hP) fun _ hQ ↦ h.ord_x_nonneg hP hQ,
    Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (n := 4) h.isFunctionField
      (by simpa using h.ord_y hP) fun _ hQ ↦ h.ord_y_nonneg hP hQ]
  exact sup_eq_right.mpr (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by norm_num))

/-- The functions `x ^ 4, y, x ^ 3, x, 1` are linearly independent over `K`: their orders at
`P_∞` are `-12, -4, -9, -3, 0`. -/
theorem linearIndependent_pow_four_y_pow_three_x_one :
    LinearIndependent K ![x ^ 4, y, x ^ 3, x, (1 : F)] := by
  refine P.linearIndependent_of_injective_ord (fun i ↦ ?_) fun i j hij ↦ ?_
  · fin_cases i <;> simp [h.transcendental_x.ne_zero, h.transcendental_y.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp_all [Place.ord_pow, h.ord_x hP, h.ord_y hP]

variable (hchar : (3 : K) = 0)
include hchar

/-- **`4 P_∞` is a canonical divisor**: it is the `d = 4` case of the canonical divisor
`(d - 3) ((x)_∞ ⊔ (y)_∞)` of a smooth plane curve of degree `d`, here
`X₁ ^ 3 X₂ + X₁ X₂ ^ 3 = X₀ ^ 4`, with `(x)_∞ = 3 P_∞` and `(y)_∞ = 4 P_∞`. -/
theorem divisorClass_four_zsmul_ofPoint_eq_canonicalClass :
    (Place.orderSystem h.isFunctionField).divisorClass ((4 : ℤ) • WeilDivisor.ofPoint P) =
      canonicalClass h.isFunctionField (h.isIntegrallyClosedIn (by norm_num)) := by
  have := divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous
    (K := AlgebraicClosure K) h.isFunctionField (h.isIntegrallyClosedIn (by norm_num))
    isHomogeneous_quartic (exists_aeval_pderiv_quartic_ne_zero hchar)
    (x := Units.mk0 x h.transcendental_x.ne_zero) (y := Units.mk0 y h.transcendental_y.ne_zero)
    h.transcendental_x h.adjoin_eq_top h.aeval_quartic
  rwa [h.sup_poles hP, Nat.cast_ofNat, show (4 : ℤ) - 3 = 1 by norm_num, one_zsmul] at this

/-- **`L(4 P_∞)` is spanned by `1`, `x` and `y`**, the monomials `x ^ i y ^ j` with
`i + j ≤ 4 - 3`. -/
theorem riemannRochSpace_four_zsmul_ofPoint_eq_span :
    riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) = Submodule.span K {1, x, y} := by
  have := riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous
    (K := AlgebraicClosure K) h.isFunctionField
    isHomogeneous_quartic (exists_aeval_pderiv_quartic_ne_zero hchar)
    (x := Units.mk0 x h.transcendental_x.ne_zero) (y := Units.mk0 y h.transcendental_y.ne_zero)
    h.transcendental_x h.adjoin_eq_top h.aeval_quartic
  have hset : {p : ℕ × ℕ | p.1 + p.2 + 3 ≤ 4} = {(0, 0), (1, 0), (0, 1)} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
  rw [h.sup_poles hP, Nat.cast_ofNat, show (4 : ℤ) - 3 = 1 by norm_num, one_zsmul, hset] at this
  simpa using this

/-- **Membership in `L(4 P_∞)`**: the functions with poles bounded by `4 P_∞` are the
`a + b x + c y` with `a, b, c ∈ K`. -/
theorem mem_riemannRochSpace_four_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((4 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b c : K, algebraMap K F a + algebraMap K F b * x + algebraMap K F c * y = f := by
  rw [h.riemannRochSpace_four_zsmul_ofPoint_eq_span hP hchar, Submodule.mem_span_triple]
  simp only [Algebra.smul_def, mul_one]

/-- **Membership in `L(3 P_∞)`**: the functions with poles bounded by `3 P_∞` are the `a + b x`
with `a, b ∈ K`. -/
theorem mem_riemannRochSpace_three_zsmul_ofPoint_iff {f : F} :
    f ∈ riemannRochSpace ((3 : ℤ) • WeilDivisor.ofPoint P) ↔
      ∃ a b : K, algebraMap K F a + algebraMap K F b * x = f := by
  have hspan := Place.riemannRochSpace_zsmul_ofPoint_eq_span_pair (m := 3) (z := x)
    h.isFunctionField (h.isIntegrallyClosedIn (by norm_num))
    (h.degree_eq_one_of_ord_x_neg (by norm_num) hP) (by norm_num) (fun n hn hn3 ↦
      ((P.mem_weierstrassGaps_iff n).mp (by
        rw [h.weierstrassGaps_eq_of_three hchar hP]
        interval_cases n <;> simp)).2.2)
    (by rw [h.ord_x hP]; norm_num) fun _ hQ ↦ h.ord_x_nonneg hP hQ
  rw [Nat.cast_ofNat] at hspan
  rw [hspan, Submodule.mem_span_pair]
  simp only [Algebra.smul_def, mul_one]

end Infinity

end TauCeti.IsHermitianCoordinates
