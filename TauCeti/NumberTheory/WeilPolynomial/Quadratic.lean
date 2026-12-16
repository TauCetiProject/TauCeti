/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import TauCeti.NumberTheory.WeilPolynomial.Basic

/-!
# Quadratic Weil polynomials

For a quadratic with real coefficients and positive constant term `q`, the squared norm
of a complex root equals `q` exactly when the discriminant is nonpositive. This gives
a test for the Weil polynomial predicate on monic integer quadratics.

## Main results

* `TauCeti.quadratic_root_norm_sq_eq_iff`: a criterion using one complex root.
* `TauCeti.isWeilPolynomial_X_sq_sub_C_mul_X_add_C_iff`: the integer polynomial criterion.

## References

* `TauCeti.NumberTheory.WeilNumber.Basic` contains the root norm estimates.
-/

public section

namespace TauCeti

open ComplexConjugate Polynomial

/-- A root of `X² - t X + q`, for real `t` and positive real `q`, has squared norm `q`
if and only if `t² ≤ 4 q`. -/
theorem quadratic_root_norm_sq_eq_iff {t q : ℝ} (hq : 0 < q) {z : ℂ}
    (hz : z ^ 2 - (t : ℂ) * z + (q : ℂ) = 0) : ‖z‖ ^ 2 = q ↔ t ^ 2 ≤ 4 * q := by
  constructor
  · intro hn
    have hz0 : z ≠ 0 := by
      intro h
      norm_num [h] at hn
      linarith
    rw [Complex.sq_norm] at hn
    have hp : z * conj z = (q : ℂ) := by rw [Complex.mul_conj, hn]
    have ht : (t : ℂ) = z + conj z := by
      apply mul_right_cancel₀ hz0
      linear_combination -hz - hp
    rw [Complex.add_conj] at ht
    have hre : t = 2 * z.re := by
      simpa only [Complex.ofReal_re] using congrArg Complex.re ht
    rw [hre]
    rw [Complex.normSq_apply] at hn
    nlinarith only [hn, sq_nonneg z.im]
  · intro ht
    rw [norm_eq_sqrt_of_sq_sub_mul_add_eq_zero ht hz, Real.sq_sqrt hq.le]

/-- The monic integer quadratic `X² - t X + q` is a Weil `q`-polynomial if and only if
its discriminant `t² - 4 q` is nonpositive. -/
theorem isWeilPolynomial_X_sq_sub_C_mul_X_add_C_iff (t : ℤ) (q : ℕ) :
    IsWeilPolynomial q (X ^ 2 - C t * X + C (q : ℤ)) ↔ (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
  let P : ℤ[X] := X ^ 2 - C t * X + C (q : ℤ)
  change IsWeilPolynomial q P ↔ _
  have hP : P.Monic := by
    unfold P
    monicity!
  have heval (z : ℂ) :
      aeval z P = z ^ 2 - ((t : ℝ) : ℂ) * z + ((q : ℝ) : ℂ) := by
    simp only [P, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_natCast,
      algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [isWeilPolynomial_iff]
  constructor
  · rintro ⟨_, h⟩
    have hroots (z : ℂ) (hz : z ^ 2 - ((t : ℝ) : ℂ) * z + ((q : ℝ) : ℂ) = 0) :
        ‖z‖ = Real.sqrt (q : ℝ) :=
      h z (mem_aroots.mpr ⟨hP.ne_zero, (heval z).trans hz⟩)
    have ht := (im_eq_zero_and_abs_re_le_of_forall_norm_eq_sqrt hroots).2
    rw [Complex.ofReal_re] at ht
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
    nlinarith [sq_abs (t : ℝ), abs_nonneg (t : ℝ), Real.sqrt_nonneg (q : ℝ)]
  · intro ht
    refine ⟨hP, fun z hz ↦ ?_⟩
    exact norm_eq_sqrt_of_sq_sub_mul_add_eq_zero ht
      ((heval z).symm.trans (mem_aroots.mp hz).2)

end TauCeti
