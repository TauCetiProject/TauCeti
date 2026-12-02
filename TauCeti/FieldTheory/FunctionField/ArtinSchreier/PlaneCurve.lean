/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.CoprimePole
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Absolute irreducibility of polynomial and Laurent Artin–Schreier curves

The equations `Y ^ q - Y = f(X)` and `Y ^ q - Y = a X ^ d + b / X ^ d` give geometrically
irreducible plane curves when the pole order is coprime to `q > 1`. The polynomial case uses
the place at infinity. The Laurent case uses the place at zero and requires only `b ≠ 0`.
After clearing denominators the nonzero constant `b` also makes the equation primitive.

The base-change theorems apply in particular over the algebraic closure. The evaluation lemma
identifies the points of the cleared Laurent equation with those counted in §4.3(ii) of
*Character Sums over Finite Fields*. These are the irreducibility and denominator-clearing steps
in the application of Schmidt, *Zur Methode von Stepanov*, Acta Arith. 24 (1973), pp. 347–367.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ArtinSchreier

variable {K : Type*} [Field K]

private theorem pos_of_coprime_of_one_lt {q d : ℕ} (hq : 1 < q) (h : q.Coprime d) : 0 < d := by
  cases d with
  | zero => exact (hq.ne' ((Nat.coprime_zero_right q).mp h)).elim
  | succ d => exact Nat.succ_pos d

/-- A polynomial of degree coprime to `q > 1` gives an irreducible equation over `K(X)`. -/
theorem irreducible_X_pow_sub_X_sub_polynomial (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible (X ^ q - X - C (algebraMap K[X] (RatFunc K) f)) := by
  apply irreducible_X_pow_sub_X_sub_C_of_coprime_pole (IsFunctionField.ratFunc K)
    (Place.infty K) hq
  · rw [Place.ord_infty, RatFunc.intDegree_polynomial]
    exact neg_neg_of_pos (by exact_mod_cast pos_of_coprime_of_one_lt hq hcop)
  · simpa [Place.ord_infty, Int.gcd_neg] using hcop

/-- The polynomial equation `Y ^ q - Y - f(X)` is irreducible in the affine plane. -/
theorem irreducible_X_pow_sub_X_sub_C_polynomial (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible (X ^ q - X - C f : K[X][Y]) := by
  have hm : (X ^ q - X - C f : K[X][Y]).Monic := by
    rw [sub_sub]
    apply monic_X_pow_sub
    rw [degree_X_add_C]
    exact_mod_cast hq
  apply hm.isPrimitive.irreducible_of_irreducible_map_of_injective (RatFunc.algebraMap_injective K)
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] using
    irreducible_X_pow_sub_X_sub_polynomial f hq hcop

private theorem ord_laurent_rhs (a : K) {b : K} (hb : b ≠ 0) {d : ℕ} (hd : 0 < d) :
    (Place.adicOfIrreducible (irreducible_X (R := K))).ord
      (RatFunc.C a * RatFunc.X ^ d + RatFunc.C b * (RatFunc.X ^ d)⁻¹) = -(d : ℤ) := by
  let P := Place.adicOfIrreducible (irreducible_X (R := K))
  have hx : (RatFunc.X ^ d : RatFunc K) ≠ 0 := pow_ne_zero d RatFunc.X_ne_zero
  have hxb : (RatFunc.C b : RatFunc K) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr hb
  have hxord : P.ord (RatFunc.X : RatFunc K) = 1 := Place.ord_adicOfIrreducible_X_self
  have hright : P.ord (RatFunc.C b * (RatFunc.X ^ d)⁻¹) = -(d : ℤ) := by
    rw [P.ord_mul hxb (inv_ne_zero hx), RatFunc.C, P.ord_algebraMap, P.ord_inv, P.ord_pow, hxord]
    simp
  change P.ord _ = _
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using hright
  have hxa : (RatFunc.C a : RatFunc K) ≠ 0 := (_root_.map_ne_zero RatFunc.C).mpr ha
  have hleft : P.ord (RatFunc.C a * RatFunc.X ^ d) = (d : ℤ) := by
    rw [P.ord_mul hxa hx, RatFunc.C, P.ord_algebraMap, P.ord_pow, hxord]
    simp
  rw [P.ord_add_eq_min_of_ord_ne (mul_ne_zero hxa hx) (mul_ne_zero hxb (inv_ne_zero hx))
    (by rw [hleft, hright]; omega), hleft, hright, min_eq_right (by omega)]

/-- The pole at zero gives irreducibility of `Y ^ q - Y - (a X ^ d + b / X ^ d)` over `K(X)`. -/
theorem irreducible_X_pow_sub_X_sub_laurent (a : K) {b : K} (hb : b ≠ 0) {q d : ℕ}
    (hq : 1 < q) (hcop : q.Coprime d) :
    Irreducible (X ^ q - X - C (RatFunc.C a * RatFunc.X ^ d +
      RatFunc.C b * (RatFunc.X ^ d)⁻¹)) := by
  have hd := pos_of_coprime_of_one_lt hq hcop
  apply irreducible_X_pow_sub_X_sub_C_of_coprime_pole (IsFunctionField.ratFunc K)
    (Place.adicOfIrreducible (irreducible_X (R := K))) hq
  · rw [ord_laurent_rhs a hb hd]
    exact neg_neg_of_pos (by exact_mod_cast hd)
  · simpa [ord_laurent_rhs a hb hd, Int.gcd_neg] using hcop

/-- The plane equation obtained by clearing the denominator in
`Y ^ q - Y = a X ^ d + b / X ^ d`. -/
noncomputable def laurentCurvePolynomial (a b : K) (q d : ℕ) : K[X][Y] :=
  C (X ^ d) * (X ^ q - X) - C (C a * X ^ (2 * d) + C b)

/-- Clearing the denominator preserves exactly the solutions with nonzero first coordinate. -/
theorem evalEval_laurentCurvePolynomial_eq_zero_iff (a : K) {b : K} (hb : b ≠ 0)
    {d : ℕ} (hd : 0 < d) (q : ℕ) (x y : K) :
    (laurentCurvePolynomial a b q d).evalEval x y = 0 ↔
      x ≠ 0 ∧ y ^ q - y = a * x ^ d + b * (x ^ d)⁻¹ := by
  have heval : (laurentCurvePolynomial a b q d).evalEval x y =
      x ^ d * (y ^ q - y) - (a * x ^ (2 * d) + b) := by
    simp [laurentCurvePolynomial, evalEval_C]
  rw [heval]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_pow hd.ne', zero_pow (Nat.mul_pos (by decide : 0 < 2) hd).ne', hb]
  · rw [sub_eq_zero, and_iff_right hx, two_mul, pow_add]
    have hxd := pow_ne_zero d hx
    constructor
    · intro h
      apply mul_left_cancel₀ hxd
      rw [h, mul_add, mul_left_comm _ b, mul_inv_cancel₀ hxd, mul_one]
      ring
    · rintro h
      rw [h, mul_add, mul_left_comm _ b, mul_inv_cancel₀ hxd, mul_one]
      ring

private theorem isPrimitive_laurentCurvePolynomial (a : K) {b : K} (hb : b ≠ 0)
    {q : ℕ} (hq : 1 < q) (d : ℕ) : (laurentCurvePolynomial a b q d).IsPrimitive := by
  refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr ↦ ?_
  have hcoeff := (C_dvd_iff_dvd_coeff _ _).mp hr
  have hlead : r ∣ X ^ d := by
    have h := hcoeff q
    simp only [laurentCurvePolynomial, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    simpa [show q ≠ 0 by omega, show 1 ≠ q by omega] using h
  have hc : r ∣ C a * X ^ (2 * d) + C b := by
    have h := hcoeff 0
    simp only [laurentCurvePolynomial, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h
    have hneg : r ∣ -(C a * X ^ (2 * d) + C b) := by
      simpa [show 0 ≠ q by omega] using h
    exact dvd_neg.mp hneg
  have hx : r ∣ C a * X ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hlead _) _
  exact isUnit_of_dvd_unit ((dvd_add_right hx).mp hc) (isUnit_C.mpr hb.isUnit)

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
    let x : RatFunc K := RatFunc.X ^ d
    have hpower : algebraMap K[X] (RatFunc K) (X ^ d) = x := by
      rw [map_pow, RatFunc.algebraMap_X]
    have hnum : algebraMap K[X] (RatFunc K) (C a * X ^ (2 * d) + C b) =
        x * (RatFunc.C a * x + RatFunc.C b * x⁻¹) := by
      rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, two_mul, pow_add,
        map_mul, hpower, mul_add, mul_left_comm x (RatFunc.C b), mul_inv_cancel₀ hx, mul_one]
      ring
    simp only [laurentCurvePolynomial, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hpower, hnum]
    change C x * (X ^ q - X) - C (x * _) = C x * (X ^ q - X - C _)
    rw [map_mul, mul_sub (C x) (X ^ q - X)]
  rw [hm, irreducible_isUnit_mul (isUnit_C.mpr hx.isUnit)]
  exact irreducible_X_pow_sub_X_sub_laurent a hb hq hcop
variable {L : Type*} [Field L]

/-- The cleared Laurent equation stays irreducible over every extension of the coefficient field. -/
theorem irreducible_map_laurentCurvePolynomial (φ : K →+* L) (a : K) {b : K} (hb : b ≠ 0)
    {q d : ℕ} (hq : 1 < q) (hcop : q.Coprime d) :
    Irreducible ((laurentCurvePolynomial a b q d).map (mapRingHom φ)) := by
  have hmap : (laurentCurvePolynomial a b q d).map (mapRingHom φ) =
      laurentCurvePolynomial (φ a) (φ b) q d := by
    simp only [laurentCurvePolynomial, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, coe_mapRingHom, Polynomial.map_add]
  rw [hmap]
  exact irreducible_laurentCurvePolynomial _ ((_root_.map_ne_zero φ).mpr hb) hq hcop

/-- The polynomial equation stays irreducible over every extension of the coefficient field. -/
theorem irreducible_map_X_pow_sub_X_sub_C_polynomial (φ : K →+* L) (f : K[X]) {q : ℕ}
    (hq : 1 < q) (hcop : q.Coprime f.natDegree) :
    Irreducible ((X ^ q - X - C f : K[X][Y]).map (mapRingHom φ)) := by
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    coe_mapRingHom]
  apply irreducible_X_pow_sub_X_sub_C_polynomial _ hq
  simpa [natDegree_map_eq_of_injective φ.injective] using hcop

end TauCeti.ArtinSchreier
