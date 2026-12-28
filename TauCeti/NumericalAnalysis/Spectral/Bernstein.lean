/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Fourier.MeanSquare

/-!
# Bernstein's inequality in `L²` for trigonometric polynomials

The trigonometric polynomial of degree `N` with coefficients `c : ℤ → ℂ` is
`fourierPoly N c x = ∑_{|j| ≤ N} c_j e^{ijx}`. Its derivatives are again trigonometric
polynomials, `φ^{(m)} = ∑_{|j| ≤ N} (ij)^m c_j e^{ijx}`, and Parseval's identity for finite sums
`∫₀^{2π} |φ|² = 2π ∑_{|j| ≤ N} |c_j|²` is the case of a full period of the mean-square identity
`TauCeti.ofReal_intervalIntegral_norm_sum_mul_exp_sq`. Hence **Bernstein's inequality in `L²`**:
`∫₀^{2π} |φ^{(m)}|² ≤ N^{2m} ∫₀^{2π} |φ|²`, the inverse inequality of Fourier spectral methods.

## Main results

* `TauCeti.fourierPoly`: the trigonometric polynomial `∑_{|j| ≤ N} c_j e^{ijx}`, with
  `TauCeti.fourierPoly_def`, `TauCeti.differentiable_fourierPoly` and
  `TauCeti.continuous_fourierPoly`;
* `TauCeti.fourierPoly_periodic`, `TauCeti.fourierPoly_neg_right`: it is `2π`-periodic, and
  reflecting the variable reflects the coefficients;
* `TauCeti.iteratedDeriv_fourierPoly`: its `m`-th derivative has coefficients `(ij)^m c_j`;
* `TauCeti.integral_norm_fourierPoly_sq`: `∫₀^{2π} |φ|² = 2π ∑_{|j| ≤ N} |c_j|²`;
* `TauCeti.bernstein_fourierPoly`: `∫₀^{2π} |φ^{(m)}|² ≤ N^{2m} ∫₀^{2π} |φ|²`.

## References

* J. Shen, T. Tang, L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011, Lemma 2.5, (2.44), p. 33.
* C. Canuto, M. Y. Hussaini, A. Quarteroni, T. A. Zang, *Spectral Methods: Fundamentals in Single
  Domains*, Springer, 2006, (5.1.5), p. 268.
-/

public section

noncomputable section

open Complex Finset
open scoped Real ComplexConjugate

namespace TauCeti

/-- The trigonometric polynomial `x ↦ ∑_{|j| ≤ N} c_j e^{ijx}`. -/
def fourierPoly (N : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(N : ℤ)) N, c j * exp (j * x * I)

/-- `fourierPoly N c x` is the sum `∑_{|j| ≤ N} c_j e^{ijx}`. -/
theorem fourierPoly_def (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierPoly N c x = ∑ j ∈ Icc (-(N : ℤ)) N, c j * exp (j * x * I) := (rfl)

/-- The derivative of `∑_{|j| ≤ N} c_j e^{ijx}` is `∑_{|j| ≤ N} ij c_j e^{ijx}`. -/
theorem hasDerivAt_fourierPoly (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    HasDerivAt (fourierPoly N c) (fourierPoly N (fun j ↦ j * I * c j) x) x := by
  have h (j : ℤ) : HasDerivAt (fun y : ℝ ↦ c j * exp (j * y * I))
      (j * I * c j * exp (j * x * I)) x := by
    have := ((((hasDerivAt_id' x).ofReal_comp).const_mul (j : ℂ)).mul_const I).cexp.const_mul (c j)
    convert this using 1
    push_cast
    ring
  exact HasDerivAt.fun_sum fun j _ ↦ h j

/-- A trigonometric polynomial is differentiable. -/
@[fun_prop]
theorem differentiable_fourierPoly (N : ℕ) (c : ℤ → ℂ) : Differentiable ℝ (fourierPoly N c) :=
  fun x ↦ (hasDerivAt_fourierPoly N c x).differentiableAt

/-- A trigonometric polynomial is continuous. -/
@[fun_prop]
theorem continuous_fourierPoly (N : ℕ) (c : ℤ → ℂ) : Continuous (fourierPoly N c) :=
  (differentiable_fourierPoly N c).continuous

/-- A trigonometric polynomial is `2π`-periodic. -/
theorem fourierPoly_periodic (N : ℕ) (c : ℤ → ℂ) :
    Function.Periodic (fourierPoly N c) (2 * π) := fun x ↦ by
  rw [fourierPoly_def, fourierPoly_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℂ) * ((x + 2 * π : ℝ) : ℂ) * I = j * x * I + j * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Reflecting the variable of a trigonometric polynomial reflects its coefficients. -/
theorem fourierPoly_neg_right (N : ℕ) (c : ℤ → ℂ) (x : ℝ) :
    fourierPoly N c (-x) = fourierPoly N (fun j ↦ c (-j)) x := by
  rw [fourierPoly_def, fourierPoly_def]
  refine sum_nbij' (fun j ↦ -j) (fun j ↦ -j) ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-- The `m`-th derivative of `∑_{|j| ≤ N} c_j e^{ijx}` is `∑_{|j| ≤ N} (ij)^m c_j e^{ijx}`. -/
theorem iteratedDeriv_fourierPoly (N : ℕ) (c : ℤ → ℂ) (m : ℕ) :
    iteratedDeriv m (fourierPoly N c) = fourierPoly N fun j ↦ (j * I) ^ m * c j := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', funext fun x ↦ (hasDerivAt_fourierPoly N c x).deriv, ih]
    congr 1
    funext j
    ring

/-- **Parseval's identity for trigonometric polynomials**:
`∫₀^{2π} |∑_{|j| ≤ N} c_j e^{ijx}|² dx = 2π ∑_{|j| ≤ N} |c_j|²`. -/
theorem integral_norm_fourierPoly_sq (N : ℕ) (c : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..2 * π, ‖fourierPoly N c x‖ ^ 2 =
      2 * π * ∑ j ∈ Icc (-(N : ℤ)) N, ‖c j‖ ^ 2 := by
  apply ofReal_injective
  -- Over a full period every phase `e^{2πij}` equals `1`, so the boundary terms cancel.
  have he (j : ℤ) : exp ((j : ℂ) * ((2 * π : ℝ) : ℂ) * I) = 1 := by
    convert exp_int_mul_two_pi_mul_I j using 2
    push_cast
    ring
  have h := ofReal_intervalIntegral_norm_sum_mul_exp_sq (Icc (-(N : ℤ)) N) c (fun j ↦ (j : ℝ))
    Int.cast_injective.injOn 0 (2 * π)
  simp only [he, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one, sub_self, zero_div,
    add_zero, sub_zero, ofReal_intCast] at h
  simp only [fourierPoly_def]
  rw [h]
  push_cast
  ring

/-- **Bernstein's inequality in `L²`**: for a trigonometric polynomial `φ` of degree `N`,
`∫₀^{2π} |φ^{(m)}|² ≤ N^{2m} ∫₀^{2π} |φ|²`. -/
theorem bernstein_fourierPoly (N : ℕ) (c : ℤ → ℂ) (m : ℕ) :
    ∫ x in (0 : ℝ)..2 * π, ‖iteratedDeriv m (fourierPoly N c) x‖ ^ 2 ≤
      (N : ℝ) ^ (2 * m) * ∫ x in (0 : ℝ)..2 * π, ‖fourierPoly N c x‖ ^ 2 := by
  rw [iteratedDeriv_fourierPoly, integral_norm_fourierPoly_sq, integral_norm_fourierPoly_sq,
    mul_left_comm]
  gcongr 2 * π * ?_
  rw [mul_sum]
  gcongr with j hj
  simp only [norm_mul, norm_pow, norm_I, norm_intCast, mul_pow, one_pow, mul_one, ← pow_mul,
    mul_comm m 2]
  gcongr
  exact_mod_cast abs_le.2 (mem_Icc.1 hj)

end TauCeti
