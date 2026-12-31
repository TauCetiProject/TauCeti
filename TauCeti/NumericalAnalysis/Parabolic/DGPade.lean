/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.Pade.Basic
public import TauCeti.NumericalAnalysis.Parabolic.DiscontinuousTimeStep
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Polynomial.ShiftedDerivative
import TauCeti.Analysis.OrthogonalPolynomials.Basic
import TauCeti.Analysis.SpecialFunctions.Legendre.Orthogonality
import TauCeti.RingTheory.Polynomial.ShiftedLegendre.Rodrigues

/-!
# The discontinuous Galerkin time step is a Padé approximant

Let `U` be one step of the discontinuous Galerkin (dG) method of degree less than `q` for
`u' + z u = 0` on `[0, 1]`, from the value `1`. This file proves that its outgoing value `U(1)`,
the amplification factor of the scheme, is the value at `-z` of the `[(q - 1)/q]` Padé approximant
of the exponential, for every `q` and for every real `z` for which the step exists. For `q = 1`
this is backward Euler, `U(1) = 1 / (1 + z)`, and for `q = 2` it is
`U(1) = (1 - z/3) / (1 + 2z/3 + z²/6)`.

## Main results

* `TauCeti.eval_padeDen_neg_ne_zero_of_isDGHeatStep`: if the step exists, then the Padé denominator
  does not vanish at `-z`.
* `TauCeti.ofReal_eval_one_of_isDGHeatStep`: `U(1)` is the `[(q - 1)/q]` Padé approximant of the
  exponential at `-z`.

## Proof

Let `n = q - 1`, let `P*ₙ` be the shifted Legendre polynomial, and let `R = (P*ₙ + P*ₙ₊₁) / 2`.
Then `R(0) = 1`, `R(1) = 0`, and `R` is orthogonal on `[0, 1]` to the polynomials of degree less
than `n`. Integration by parts therefore turns the jump term of the dG equation into an integral
against `R'`, and the dG equation says that `V = U - (U(0) - 1) R` satisfies `V' = -z U` as an
identity of polynomials. Hence `V' + z V = -z (U(0) - 1) R`, with `V(0) = 1` and `V(1) = U(1)`.
Since `V` has degree at most `n + 1`,

`z^(n+2) V = -z (U(0) - 1) ∑_{j ≤ n+1} (-1)^j z^(n+1-j) R⁽ʲ⁾`.

At `0` the sum is a multiple of the Padé denominator at `-z`, and at `1` it is the same multiple
of the numerator. The quotient of the two identities is the result.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 12 (pp. 206 and 211, for `q = 2`).
-/

public section

noncomputable section

open Polynomial MeasureTheory Set Finset
open scoped Nat

namespace TauCeti

/-! ### The Radau polynomial -/

/-- The polynomial of degree `n + 1` with value `1` at `0` and `0` at `1` that is orthogonal on
`[0, 1]` to the polynomials of degree less than `n`. -/
private def radau (n : ℕ) : ℝ[X] :=
  C (1 / 2) * ((shiftedLegendre n).map (Int.castRingHom ℝ) +
    (shiftedLegendre (n + 1)).map (Int.castRingHom ℝ))

private theorem eval_zero_radau (n : ℕ) : (radau n).eval 0 = 1 := by
  have h (m : ℕ) : ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval 0 = 1 := by
    simp
  rw [radau, eval_mul, eval_add, eval_C, h, h]
  norm_num

private theorem eval_one_radau (n : ℕ) : (radau n).eval 1 = 0 := by
  have h (m : ℕ) : ((shiftedLegendre m).map (Int.castRingHom ℝ)).eval 1 = (-1) ^ m := by
    simp
  rw [radau, eval_mul, eval_add, eval_C, h, h]
  ring

private theorem natDegree_radau_le (n : ℕ) : (radau n).natDegree ≤ n + 1 := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le ?_ ?_)
  · exact natDegree_map_le.trans (by simp)
  · exact natDegree_map_le.trans (by simp)

private theorem integral_eval_mul_radau {n : ℕ} {p : ℝ[X]} (hp : p.degree < n) :
    ∫ t in (0 : ℝ)..1, p.eval t * (radau n).eval t = 0 := by
  have h0 := integral_eval_mul_shiftedLegendre_eq_zero p hp
  have h1 := integral_eval_mul_shiftedLegendre_eq_zero p
    (hp.trans_le (by exact_mod_cast n.le_succ) : p.degree < (n + 1 : ℕ))
  simp only [radau, eval_mul, eval_add, eval_C, mul_left_comm (p.eval _), mul_add (p.eval _)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h0, h1, add_zero, mul_zero]

/-- Integration by parts: on the polynomials of degree at most `n`, integration over `[0, 1]`
against the derivative of `radau n` is minus the evaluation at `0`. -/
private theorem integral_derivative_radau_mul {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n + 1) :
    ∫ t in (0 : ℝ)..1, (derivative (radau n)).eval t * p.eval t = -p.eval 0 := by
  have hdeg : (derivative p).degree < n := by
    rcases eq_or_ne (derivative p) 0 with h | h
    · rw [h, degree_zero]
      exact WithBot.bot_lt_coe n
    · exact (degree_derivative_lt fun h0 ↦ h (by rw [h0, derivative_zero])).trans_le
        (degree_le_of_natDegree_le (by omega))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ p.hasDerivAt t) (fun t _ ↦ (radau n).hasDerivAt t)
    ((derivative p).continuous.intervalIntegrable _ _)
    ((derivative (radau n)).continuous.intervalIntegrable _ _)
  rw [integral_eval_mul_radau hdeg, eval_zero_radau, eval_one_radau] at hparts
  simp only [mul_comm ((derivative (radau n)).eval _)]
  linarith

/-- The dG equation as an identity of polynomials: `U - (U(0) - 1) R` has derivative `-z U`, for
`R = radau n`. -/
private theorem derivative_sub_radau {n : ℕ} {z : ℝ} {U : ℝ[X]} (hU : IsDGHeatStep (n + 1) z U) :
    derivative (U - C (U.eval 0 - 1) * radau n) = -(C z * U) := by
  obtain ⟨hdeg, h⟩ := isDGHeatStep_iff.1 hU
  set κ := U.eval 0 - 1
  set f : ℝ[X] := derivative U + C z * U - C κ * derivative (radau n) with hf
  -- `f` has degree at most `n` and is orthogonal to itself.
  suffices hf0 : f = 0 by
    rw [derivative_sub, derivative_C_mul]
    linear_combination hf0
  have hfdeg : f.natDegree < n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · exact natDegree_add_le_of_degree_le ((natDegree_derivative_le U).trans (by omega))
        ((natDegree_C_mul_le _ _).trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans
        (Nat.sub_le_of_le_add (natDegree_radau_le n)))
  by_contra hne
  have hpos := (OrthogonalPolynomials.isOrthogonalityMeasure_volume_restrict_Icc
    (zero_lt_one (α := ℝ))).pairing_self_pos hne
  rw [OrthogonalPolynomials.pairing_def, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one] at hpos
  have hzero : ∫ t in (0 : ℝ)..1, f.eval t * f.eval t = 0 := by
    have h1 := h f hfdeg
    have h2 := integral_derivative_radau_mul hfdeg
    rw [intervalIntegral.integral_congr (g := fun t ↦
      (U.derivative.eval t + z * U.eval t) * f.eval t -
        κ * ((derivative (radau n)).eval t * f.eval t)) fun t _ ↦ by
          simp only [hf, eval_sub, eval_add, eval_mul, eval_C]; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, h2]
    linarith
  exact hpos.ne' hzero

/-! ### The derivatives of the Radau polynomial at the end points -/

private theorem ascFactorial_eq_div (n j : ℕ) :
    ((n + 1).ascFactorial j : ℝ) = (n + j)! / n ! := by
  rw [eq_div_iff (Nat.cast_ne_zero.2 n.factorial_ne_zero), mul_comm]
  exact_mod_cast n.factorial_mul_ascFactorial j

private theorem eval_iterate_derivative_map_shiftedLegendre (n j : ℕ) (a : ℤ) :
    (derivative^[j] ((shiftedLegendre n).map (Int.castRingHom ℝ))).eval (a : ℝ) =
      ((derivative^[j] (shiftedLegendre n)).eval a : ℤ) := by
  rw [iterate_derivative_map, ← eq_intCast (Int.castRingHom ℝ) a, eval_map_apply, eq_intCast]

private theorem eval_iterate_derivative_radau (n j : ℕ) (a : ℤ) :
    (derivative^[j] (radau n)).eval (a : ℝ) =
      (((derivative^[j] (shiftedLegendre n)).eval a : ℤ) +
        ((derivative^[j] (shiftedLegendre (n + 1))).eval a : ℤ)) / 2 := by
  rw [radau, iterate_derivative_C_mul, iterate_map_add, eval_mul, eval_add, eval_C,
    eval_iterate_derivative_map_shiftedLegendre, eval_iterate_derivative_map_shiftedLegendre]
  ring

private theorem eval_zero_iterate_derivative_radau (n j : ℕ) :
    (derivative^[j] (radau n)).eval 0 = (-1) ^ j * (n + 1).choose j * ((n + j)! / n !) := by
  have h : (n.choose j * (n + 1) : ℝ) = (n + 1).choose j * (n + 1 - j) := by
    rcases le_or_gt j (n + 1) with hj | hj
    · have := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n j)
      push_cast [Nat.cast_sub hj] at this
      exact this
    · simp [Nat.choose_eq_zero_of_lt hj, Nat.choose_eq_zero_of_lt (n.lt_succ_self.trans hj)]
  have hR := eval_iterate_derivative_radau n j 0
  rw [eval_zero_iterate_derivative_shiftedLegendre,
    eval_zero_iterate_derivative_shiftedLegendre] at hR
  push_cast at hR
  rw [hR, ascFactorial_eq_div, ascFactorial_eq_div, Nat.add_right_comm n 1 j, Nat.factorial_succ,
    Nat.factorial_succ]
  have := Nat.factorial_ne_zero n
  push_cast
  field_simp
  linear_combination h

private theorem eval_one_iterate_derivative_radau_succ (n j : ℕ) :
    (derivative^[j + 1] (radau n)).eval 1 =
      -((-1) ^ n * n.choose j * ((n + 1 + j)! / n !)) := by
  have h : ((n + 1) * n.choose j : ℝ) = (n + 1).choose (j + 1) * (j + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have h' : ((n + 1).choose (j + 1) : ℝ) = n.choose j + n.choose (j + 1) := by
    exact_mod_cast Nat.choose_succ_succ n j
  have hR := eval_iterate_derivative_radau n (j + 1) 1
  rw [eval_one_iterate_derivative_shiftedLegendre,
    eval_one_iterate_derivative_shiftedLegendre] at hR
  push_cast at hR
  rw [hR, ascFactorial_eq_div, ascFactorial_eq_div, ← add_assoc (n + 1) j 1,
    ← Nat.add_right_comm n j 1, ← add_assoc n j 1, Nat.factorial_succ (n + j + 1),
    Nat.factorial_succ n]
  have := Nat.factorial_ne_zero n
  push_cast
  field_simp
  linear_combination (-1) ^ n * (h - (n + 1 : ℝ) * h')

/-! ### The Padé numerator and denominator -/

/-- The sum `∑ (-1)^j z^(n+1-j) R⁽ʲ⁾`, for `R = radau n`, at `0` is a multiple of the Padé
denominator. -/
private theorem factorial_mul_sum_eval_zero_radau (n : ℕ) (z : ℝ) :
    ((n ! * ∑ j ∈ range (n + 1 + 1),
        (-1) ^ j * z ^ (n + 1 - j) * (derivative^[j] (radau n)).eval 0 : ℝ) : ℂ) =
      (n + (n + 1))! * (padeDen n (n + 1)).eval (-(z : ℂ)) := by
  rw [factorial_mul_eval_padeDen]
  conv_rhs => rw [← sum_range_reflect]
  rw [mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [eval_zero_iterate_derivative_radau, Nat.add_sub_cancel, Nat.choose_symm hj, neg_neg,
    show n + (n + 1) - (n + 1 - j) = n + j by omega]
  push_cast
  field_simp
  linear_combination
    (z : ℂ) ^ (n + 1 - j) * (n + 1).choose j *
      (pow_mul_pow_eq_one j (by norm_num : (-1 : ℂ) * -1 = 1))

/-- The sum `∑ (-1)^j z^(n+1-j) R⁽ʲ⁾`, for `R = radau n`, at `1` is the same multiple of
the Padé numerator. -/
private theorem factorial_mul_sum_eval_one_radau (n : ℕ) (z : ℝ) :
    ((n ! * ∑ j ∈ range (n + 1 + 1),
        (-1) ^ j * z ^ (n + 1 - j) * (derivative^[j] (radau n)).eval 1 : ℝ) : ℂ) =
      (n + (n + 1))! * (padeNum n (n + 1)).eval (-(z : ℂ)) := by
  rw [factorial_mul_eval_padeNum]
  conv_rhs => rw [← sum_range_reflect]
  rw [sum_range_succ', Function.iterate_zero, id_eq, eval_one_radau, mul_zero, add_zero,
    mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hsign : (-1 : ℂ) ^ (j + 1) * -(-1) ^ n = (-1) ^ (n - j) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left, pow_add, pow_succ]
    linear_combination (-1 : ℂ) ^ i * (pow_mul_pow_eq_one j (by norm_num : (-1 : ℂ) * -1 = 1))
  rw [eval_one_iterate_derivative_radau_succ, Nat.add_sub_cancel, Nat.choose_symm hj,
    Nat.add_sub_add_right, show n + (n + 1) - (n - j) = n + 1 + j by omega, neg_pow (z : ℂ),
    ← hsign]
  push_cast
  field_simp

/-- The denominator does not vanish and the product form of the identity holds, for degree less
than `n + 1`. -/
private theorem ne_zero_and_eval_one_mul {n : ℕ} {z : ℝ} {U : ℝ[X]}
    (hU : IsDGHeatStep (n + 1) z U) :
    (padeDen n (n + 1)).eval (-(z : ℂ)) ≠ 0 ∧
      ((U.eval 1 : ℝ) : ℂ) * (padeDen n (n + 1)).eval (-(z : ℂ)) =
        (padeNum n (n + 1)).eval (-(z : ℂ)) := by
  set κ := U.eval 0 - 1 with hκ
  set V := U - C κ * radau n with hV
  have hV0 : V.eval 0 = 1 := by simp [hV, hκ, eval_zero_radau]
  have hV1 : V.eval 1 = U.eval 1 := by simp [hV, eval_one_radau]
  have hder : derivative V = -(C z * U) := derivative_sub_radau hU
  rcases eq_or_ne z 0 with rfl | hz
  · have hconst := eq_C_of_derivative_eq_zero (by simpa using hder : derivative V = 0)
    have : U.eval 1 = 1 := by rw [← hV1, ← hV0, hconst, eval_C, eval_C]
    simp [this]
  have hdeg : V.natDegree ≤ n + 1 := (natDegree_sub_le _ _).trans (max_le
    (isDGHeatStep_iff.1 hU).1.le ((natDegree_C_mul_le _ _).trans (natDegree_radau_le n)))
  have hode : derivative V + C z * V = C (-(z * κ)) * radau n := by
    rw [hder, hV, C_neg, C_mul]
    ring
  have hsum (a : ℝ) : -(z * κ) * ∑ j ∈ range (n + 1 + 1),
      (-1) ^ j * z ^ (n + 1 - j) * (derivative^[j] (radau n)).eval a =
        z ^ (n + 1 + 1) * V.eval a := by
    have h := congrArg (eval a) (sum_iterate_derivative_derivative_add_C_mul V z (n + 1 + 1))
    rw [hode, iterate_derivative_eq_zero (Nat.lt_succ_of_le hdeg), mul_zero, sub_zero, eval_mul,
      eval_C, eval_finsetSum] at h
    rw [← h, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [iterate_derivative_C_mul, eval_mul, eval_C, eval_pow, eval_neg, eval_one,
      Nat.add_sub_cancel]
    ring
  have h0 := hsum 0
  have h1 := hsum 1
  rw [hV0, mul_one] at h0
  rw [hV1] at h1
  have hD := factorial_mul_sum_eval_zero_radau n z
  have hN := factorial_mul_sum_eval_one_radau n z
  set S₀ := ∑ j ∈ range (n + 1 + 1),
    (-1) ^ j * z ^ (n + 1 - j) * (derivative^[j] (radau n)).eval 0
  set S₁ := ∑ j ∈ range (n + 1 + 1),
    (-1) ^ j * z ^ (n + 1 - j) * (derivative^[j] (radau n)).eval 1
  have hne : -(z * κ) * S₀ ≠ 0 := h0 ▸ pow_ne_zero _ hz
  have hS : S₁ = U.eval 1 * S₀ :=
    mul_left_cancel₀ (left_ne_zero_of_mul hne) (by linear_combination h1 - U.eval 1 * h0)
  have hF : ((n + (n + 1))! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  refine ⟨fun h ↦ ?_, mul_left_cancel₀ hF ?_⟩
  · rw [h, mul_zero, Complex.ofReal_eq_zero] at hD
    exact right_ne_zero_of_mul hne
      ((mul_eq_zero.1 hD).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero))
  · rw [← hN, mul_left_comm, ← hD, hS]
    push_cast
    ring

/-! ### The outgoing value -/

/-- If the discontinuous Galerkin step of degree less than `q` with parameter `z` exists, then the
denominator of the `[(q - 1)/q]` Padé approximant of the exponential does not vanish at `-z`.
There is no sign condition on `z`. -/
theorem eval_padeDen_neg_ne_zero_of_isDGHeatStep {q : ℕ} {z : ℝ} {U : ℝ[X]}
    (hU : IsDGHeatStep q z U) : (padeDen (q - 1) q).eval (-(z : ℂ)) ≠ 0 := by
  obtain _ | n := q
  · exact absurd (isDGHeatStep_iff.1 hU).1 (Nat.not_lt_zero _)
  · exact (ne_zero_and_eval_one_mul hU).1

/-- The outgoing value `U(1)` of the discontinuous Galerkin step of degree less than `q` with
parameter `z` is the value at `-z` of the `[(q - 1)/q]` Padé approximant of the exponential, with
numerator of degree `q - 1` and denominator of degree `q`. This holds for every real `z` for which
the step exists. -/
theorem ofReal_eval_one_of_isDGHeatStep {q : ℕ} {z : ℝ} {U : ℝ[X]} (hU : IsDGHeatStep q z U) :
    ((U.eval 1 : ℝ) : ℂ) =
      (padeNum (q - 1) q).eval (-(z : ℂ)) / (padeDen (q - 1) q).eval (-(z : ℂ)) := by
  obtain _ | n := q
  · exact absurd (isDGHeatStep_iff.1 hU).1 (Nat.not_lt_zero _)
  · exact eq_div_of_mul_eq (ne_zero_and_eval_one_mul hU).1 (ne_zero_and_eval_one_mul hU).2

end TauCeti
