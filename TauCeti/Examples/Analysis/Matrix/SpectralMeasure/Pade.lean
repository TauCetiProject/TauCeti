/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.Pade
public import TauCeti.Examples.Analysis.Matrix.SpectralMeasure.JFraction
import Mathlib.Tactic.NormNum

/-!
# Checks for the Padé property of the convergents

For `A = diag(1, 2, 4)` and `b = (1, 1, 1)` the moments `b* A^j b` are `1 + 2^j + 4^j`, that is
`3, 7, 21, 73, 273, …`. Times the total mass `3`, the second convergent of the J-fraction of the
spectral measure of `A` at `b` is `w (3 - (59/7) w) / (1 - (36/7) w + 5 w²)`, in the variable
`w = 1/z`. The quotient `(3 - (59/7) w) / (1 - (36/7) w + 5 w²)` is the Baker approximant `[1/2]` of
`3 + 7 w + 21 w² + 73 w³ + 273 w⁴ + ⋯`: it matches the series through `w³`. It does not match at
`w⁴`, where the denominator times the series has the coefficient `273 - (36/7) 73 + 5 · 21 = 18/7`,
the squared norm of the monic orthogonal polynomial of degree `2`.
-/

public section

open Matrix MeasureTheory Polynomial TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.SpectralGaussQuadrature

private theorem two_le_encard_support : ((1 + 1 : ℕ) : ℕ∞) ≤ specMeasure.support.encard := by
  rw [encard_support]
  norm_num

private theorem reverse_monic_two :
    (monic specMeasure 2).reverse = 1 - C (36 / 7) * X + C 5 * X ^ 2 := by
  have h : monic specMeasure 2 = X ^ 2 - C (36 / 7) * X ^ 1 + C 5 := by
    rw [monic_two_eq]
    refine Polynomial.funext fun x ↦ ?_
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  rw [reverse, natDegree_monic, h, reflect_add, reflect_sub, reflect_monomial, reflect_C_mul_X_pow,
    reflect_C]
  simp

private theorem reverse_corecursive_two :
    (corecursive (alpha specMeasure) (beta specMeasure) 2).reverse = 1 - C (59 / 21) * X := by
  rw [corecursive_two, alpha_one, reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C,
    pow_one]

/-- The Baker approximant `[1/2]` of `3 + 7 w + 21 w² + 73 w³ + ⋯` is
`(3 - (59/7) w) / (1 - (36/7) w + 5 w²)`, read off the second convergent of the J-fraction. -/
theorem isBakerPade_two :
    PowerSeries.IsBakerPade (PowerSeries.mk fun j ↦ (1 + 2 ^ j + 4 ^ j : ℝ)) 1 2
      (C 3 * (1 - C (59 / 21) * X)) (1 - C (36 / 7) * X + C 5 * X ^ 2) := by
  have h := isBakerPade_moment_of_le_encard integrable_pow two_le_encard_support
  rw [one_add_one_eq_two, reverse_monic_two, reverse_corecursive_two, measureReal_univ] at h
  simpa only [integral_pow] using h

/-- The squared norm of the monic orthogonal polynomial of degree `2` is `h₂ = 18/7`. -/
theorem normSq_monic_two : normSq specMeasure (monic specMeasure) 2 = 18 / 7 := by
  have h1 := beta_one
  have h2 := beta_two
  rw [beta_succ, normSq_monic_zero, measureReal_univ, div_eq_iff (by norm_num)] at h1
  rw [beta_succ, h1, div_eq_iff (by norm_num)] at h2
  rw [h2]
  norm_num

/-- The Baker approximant `[1/2]` does not match the series at `w⁴`: the coefficient of the residual
there is `18/7`. -/
theorem coeff_four_residual :
    PowerSeries.coeff 4 (PowerSeries.mk (fun j ↦ (1 + 2 ^ j + 4 ^ j : ℝ)) *
        ((1 - C (36 / 7) * X + C 5 * X ^ 2 : ℝ[X]) : PowerSeries ℝ) -
      ((C 3 * (1 - C (59 / 21) * X) : ℝ[X]) : PowerSeries ℝ)) = 18 / 7 := by
  have h := coeff_moment_mul_reverse_monic_of_le_encard integrable_pow two_le_encard_support
  rw [one_add_one_eq_two, reverse_monic_two, reverse_corecursive_two, measureReal_univ,
    normSq_monic_two] at h
  simpa only [integral_pow, Nat.reduceMul] using h

end TauCeti.Examples.SpectralGaussQuadrature
