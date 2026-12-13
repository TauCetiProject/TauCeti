/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Polynomial.Primitive
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Absolute irreducibility of polynomial and Laurent Artin–Schreier curves

The equations `Y ^ q - Y = f(X)` and `Y ^ q - Y = a X ^ d + b / X ^ d` give geometrically
irreducible plane curves when the pole order is coprime to `q > 1`. The polynomial case uses
the place at infinity. The Laurent case uses the place at zero and requires only `b ≠ 0`.
After clearing denominators the nonzero constant `b` also makes the equation primitive.

The base-change theorems apply in particular over the algebraic closure. The evaluation lemma
identifies the affine zeros of the cleared equation with its Laurent solutions with nonzero
first coordinate. These are the irreducibility and denominator-clearing steps
in the application of Schmidt, *Zur Methode von Stepanov*, Acta Arith. 24 (1973), pp. 347–367.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ArtinSchreier

variable {K : Type*} [Field K]

/-- A polynomial of degree coprime to `q > 1` gives an irreducible equation over `K(X)`. -/
theorem _root_.Polynomial.irreducible_X_pow_sub_X_sub_C_algebraMap (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible (X ^ q - X - C (algebraMap K[X] (RatFunc K) f)) := by
  apply irreducible_X_pow_sub_X_sub_C_of_coprime_pole (IsFunctionField.ratFunc K)
    (Place.infty K) hq
  · rw [Place.ord_infty, RatFunc.intDegree_polynomial]
    exact neg_neg_of_pos (by exact_mod_cast hcop.pos_right_of_ne_one hq.ne')
  · simpa [Place.ord_infty, Int.gcd_neg] using hcop

/-- The polynomial equation `Y ^ q - Y - f(X)` is irreducible in the affine plane. -/
theorem _root_.Polynomial.irreducible_X_pow_sub_X_sub_C_polynomial (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible (X ^ q - X - C f : K[X][Y]) := by
  have hm := monic_X_pow_sub_X_sub_C f hq
  apply hm.isPrimitive.irreducible_of_irreducible_map_of_injective (RatFunc.algebraMap_injective K)
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
    irreducible_X_pow_sub_X_sub_C_algebraMap f hq hcop

/-- The pole at zero gives irreducibility of `Y ^ q - Y - (a X ^ d + b / X ^ d)` over `K(X)`. -/
theorem irreducible_X_pow_sub_X_sub_C_laurent (a : K) {b : K} (hb : b ≠ 0) {q d : ℕ}
    (hq : 1 < q) (hcop : q.Coprime d) :
    Irreducible (X ^ q - X - C (RatFunc.C a * RatFunc.X ^ d +
      RatFunc.C b * (RatFunc.X ^ d)⁻¹)) := by
  have hd := hcop.pos_right_of_ne_one hq.ne'
  apply irreducible_X_pow_sub_X_sub_C_of_coprime_pole (IsFunctionField.ratFunc K)
    (Place.adicOfIrreducible (irreducible_X (R := K))) hq
  · rw [Place.ord_adicOfIrreducible_X_laurent a hb d]
    exact neg_neg_of_pos (by exact_mod_cast hd)
  · simpa [Place.ord_adicOfIrreducible_X_laurent a hb d, Int.gcd_neg] using hcop

/-- The plane equation obtained by clearing the denominator in
`Y ^ q - Y = a X ^ d + b / X ^ d`. -/
noncomputable def laurentCurvePolynomial (a b : K) (q d : ℕ) : K[X][Y] :=
  C (X ^ d) * (X ^ q - X) - C (C a * X ^ (2 * d) + C b)

/-- The defining equation of the cleared Laurent curve. -/
theorem laurentCurvePolynomial_def (a b : K) (q d : ℕ) :
    laurentCurvePolynomial a b q d = C (X ^ d) * (X ^ q - X) - C (C a * X ^ (2 * d) + C b) :=
  (rfl)

/-- Evaluating the cleared equation at an affine point. -/
@[simp] theorem evalEval_laurentCurvePolynomial (a b : K) (q d : ℕ) (x y : K) :
    (laurentCurvePolynomial a b q d).evalEval x y =
      x ^ d * (y ^ q - y) - (a * x ^ (2 * d) + b) := by
  simp [laurentCurvePolynomial_def, evalEval_C]

/-- The degree in the second variable is the exponent of the additive equation. -/
theorem natDegree_laurentCurvePolynomial (a b : K) {q : ℕ} (hq : 1 < q) (d : ℕ) :
    (laurentCurvePolynomial a b q d).natDegree = q := by
  rw [laurentCurvePolynomial_def, natDegree_sub_C, natDegree_C_mul (pow_ne_zero d X_ne_zero),
    natDegree_X_pow_sub_X hq]

/-- A nonzero positive-power coefficient gives degree `2 * d` in the first variable. -/
theorem natDegree_swap_laurentCurvePolynomial {a : K} (ha : a ≠ 0) (b : K) (q d : ℕ) :
    (Bivariate.swap (laurentCurvePolynomial a b q d)).natDegree = 2 * d := by
  have hswap : Bivariate.swap (laurentCurvePolynomial a b q d) =
      X ^ d * C ((X : K[X]) ^ q - X) - (C (C a) * X ^ (2 * d) + C (C b)) := by
    simp only [laurentCurvePolynomial_def, map_sub, map_mul, map_pow, Bivariate.swap_Y,
      Bivariate.swap_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_C]
  rw [hswap]
  have hL : (X ^ d * C ((X : K[X]) ^ q - X)).natDegree ≤ d :=
    (natDegree_mul_le.trans (by simp))
  have hR : (C (C a) * X ^ (2 * d) + C (C b) : K[X][Y]).natDegree = 2 * d := by
    rw [natDegree_add_C, natDegree_C_mul_X_pow _ _ (C_ne_zero.mpr ha)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.le_zero.mp ((natDegree_sub_le _ _).trans (max_le hL hR.le))
  · rw [natDegree_sub_eq_right_of_natDegree_lt (hL.trans_lt (by omega)), hR]

/-- Clearing the denominator preserves exactly the solutions with nonzero first coordinate. -/
theorem evalEval_laurentCurvePolynomial_eq_zero_iff (a : K) {b : K} (hb : b ≠ 0)
    {d : ℕ} (hd : 0 < d) (q : ℕ) (x y : K) :
    (laurentCurvePolynomial a b q d).evalEval x y = 0 ↔
      x ≠ 0 ∧ y ^ q - y = a * x ^ d + b * (x ^ d)⁻¹ := by
  rw [evalEval_laurentCurvePolynomial]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_pow hd.ne', zero_pow (Nat.mul_pos (by decide : 0 < 2) hd).ne', hb]
  · rw [sub_eq_zero, and_iff_right hx, two_mul, pow_add, ← sq,
      ← mul_add_mul_inv_cancel a b (pow_ne_zero d hx)]
    exact mul_right_inj' (pow_ne_zero d hx)

private theorem isPrimitive_laurentCurvePolynomial (a : K) {b : K} (hb : b ≠ 0)
    {q : ℕ} (hq : 1 < q) (d : ℕ) : (laurentCurvePolynomial a b q d).IsPrimitive := by
  apply isPrimitive_of_isRelPrime_coeff (i := q) (j := 0)
  have h : IsCoprime (X ^ d) (C b) := ⟨0, C b⁻¹, by simp [← C_mul, hb]⟩
  have hsum : C b + X ^ d * (C a * X ^ d) = C a * X ^ (2 * d) + C b := by
    rw [two_mul, pow_add, mul_left_comm, add_comm]
  have hcop := (h.add_mul_left_right (C a * X ^ d)).neg_right.isRelPrime
  rw [hsum] at hcop
  simp only [laurentCurvePolynomial_def, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simpa [show q ≠ 0 by omega, show 0 ≠ q by omega, show 1 ≠ q by omega] using hcop

/-- The cleared Laurent equation is irreducible in `K[X][Y]`. -/
theorem irreducible_laurentCurvePolynomial (a : K) {b : K} (hb : b ≠ 0)
    {q d : ℕ} (hq : 1 < q) (hcop : q.Coprime d) :
    Irreducible (laurentCurvePolynomial a b q d) := by
  apply (isPrimitive_laurentCurvePolynomial a hb hq d).irreducible_of_irreducible_map_of_injective
    (RatFunc.algebraMap_injective K)
  have hx : (RatFunc.X ^ d : RatFunc K) ≠ 0 := pow_ne_zero d RatFunc.X_ne_zero
  have hm : (laurentCurvePolynomial a b q d).map (algebraMap K[X] (RatFunc K)) =
      C (RatFunc.X ^ d) * (X ^ q - X - C (RatFunc.C a * RatFunc.X ^ d +
        RatFunc.C b * (RatFunc.X ^ d)⁻¹)) := by
    have hpower : algebraMap K[X] (RatFunc K) (X ^ d) = RatFunc.X ^ d := by
      rw [map_pow, RatFunc.algebraMap_X]
    have hnum : algebraMap K[X] (RatFunc K) (C a * X ^ (2 * d) + C b) =
        RatFunc.X ^ d * (RatFunc.C a * RatFunc.X ^ d + RatFunc.C b * (RatFunc.X ^ d)⁻¹) := by
      rw [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        RatFunc.algebraMap_C, mul_add_mul_inv_cancel _ _ hx, two_mul, pow_add, sq]
    simp only [laurentCurvePolynomial_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hpower, hnum, map_mul, mul_sub]
  rw [hm, irreducible_isUnit_mul (isUnit_C.mpr hx.isUnit)]
  exact irreducible_X_pow_sub_X_sub_C_laurent a hb hq hcop

variable {L : Type*} [Field L]

/-- Mapping both variables sends the coefficients to their images. -/
@[simp] theorem _root_.RingHom.map_laurentCurvePolynomial (φ : K →+* L) (a b : K) (q d : ℕ) :
    (laurentCurvePolynomial a b q d).map (mapRingHom φ) =
      laurentCurvePolynomial (φ a) (φ b) q d := by
  simp only [laurentCurvePolynomial_def, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, coe_mapRingHom, Polynomial.map_add]

/-- The cleared Laurent equation stays irreducible over every extension of the coefficient field. -/
theorem _root_.RingHom.irreducible_map_laurentCurvePolynomial (φ : K →+* L) (a : K)
    {b : K} (hb : b ≠ 0)
    {q d : ℕ} (hq : 1 < q) (hcop : q.Coprime d) :
    Irreducible ((laurentCurvePolynomial a b q d).map (mapRingHom φ)) := by
  rw [φ.map_laurentCurvePolynomial]
  exact irreducible_laurentCurvePolynomial _ ((_root_.map_ne_zero φ).mpr hb) hq hcop

/-- The polynomial equation stays irreducible over every extension of the coefficient field. -/
theorem _root_.RingHom.irreducible_map_X_pow_sub_X_sub_C_polynomial (φ : K →+* L) (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible ((X ^ q - X - C f : K[X][Y]).map (mapRingHom φ)) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coe_mapRingHom]
  apply irreducible_X_pow_sub_X_sub_C_polynomial _ hq
  simpa [natDegree_map_eq_of_injective φ.injective] using hcop

end TauCeti.ArtinSchreier
