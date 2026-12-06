/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bernstein's inequality in `L²` for trigonometric polynomials

The trigonometric polynomial of degree `N` with coefficients `c : ℤ → ℂ` is
`fourierPoly N c x = ∑_{|j| ≤ N} c_j e^{ijx}`. Its derivatives are again trigonometric
polynomials, `φ^{(m)} = ∑_{|j| ≤ N} (ij)^m c_j e^{ijx}`, and by the orthogonality of the
exponentials on `[0, 2π]` (Parseval's identity for finite sums)
`∫₀^{2π} |φ|² = 2π ∑_{|j| ≤ N} |c_j|²`. Hence **Bernstein's inequality in `L²`**:
`∫₀^{2π} |φ^{(m)}|² ≤ N^{2m} ∫₀^{2π} |φ|²`, the inverse inequality of Fourier spectral methods.

## Main results

* `TauCeti.fourierPoly`: the trigonometric polynomial `∑_{|j| ≤ N} c_j e^{ijx}`;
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

/-- **Orthogonality of the exponentials**: `∫₀^{2π} e^{ikx} dx` is `2π` for `k = 0` and `0`
otherwise (the case `α = 0` of `TauCeti.integral_cexp_intCast_mul_mul_I_arc`). -/
private theorem integral_cexp_intCast_mul_mul_I_zero_two_pi (k : ℤ) :
    ∫ x in (0 : ℝ)..2 * π, exp (k * x * I) = if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · simp [hk]
  · simpa using integral_cexp_intCast_mul_mul_I_arc 0 hk

/-- **Parseval's identity for trigonometric polynomials**:
`∫₀^{2π} |∑_{|j| ≤ N} c_j e^{ijx}|² dx = 2π ∑_{|j| ≤ N} |c_j|²`. -/
theorem integral_norm_fourierPoly_sq (N : ℕ) (c : ℤ → ℂ) :
    ∫ x in (0 : ℝ)..2 * π, ‖fourierPoly N c x‖ ^ 2 =
      2 * π * ∑ j ∈ Icc (-(N : ℤ)) N, ‖c j‖ ^ 2 := by
  apply ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt (x : ℝ) : ((‖fourierPoly N c x‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Icc (-(N : ℤ)) N,
      ∑ l ∈ Icc (-(N : ℤ)) N, c j * conj (c l) * exp ((j - l : ℤ) * x * I) := by
    rw [ofReal_pow, ← mul_conj', fourierPoly, map_sum, sum_mul_sum]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← exp_conj, mul_mul_mul_comm, ← exp_add]
    simp only [map_mul, conj_ofReal, conj_I, map_intCast]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
      ∑ l ∈ Icc (-(N : ℤ)) N, c j * conj (c l) * exp ((j - l : ℤ) * x * I)).intervalIntegrable _ _,
    show ((2 * π * ∑ j ∈ Icc (-(N : ℤ)) N, ‖c j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Icc (-(N : ℤ)) N, c j * conj (c j) * (2 * π : ℂ) by
        push_cast
        rw [mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [mul_conj']
        ring]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ (by fun_prop : Continuous fun x : ℝ ↦
    c j * conj (c l) * exp ((j - l : ℤ) * x * I)).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_cexp_intCast_mul_mul_I_zero_two_pi,
    sub_eq_zero,
    mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp only [hj, ↓reduceIte]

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
  rw [norm_mul, mul_pow, norm_pow, norm_mul, norm_I, mul_one, norm_intCast, ← pow_mul,
    mul_comm m 2]
  gcongr
  have := mem_Icc.1 hj
  rw [← Int.cast_natCast, ← Int.cast_abs]
  exact_mod_cast abs_le.2 this

end TauCeti
