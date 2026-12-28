/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.SpectralQuadrature
public import TauCeti.Analysis.SpecialFunctions.Legendre.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two-point Gauss–Legendre rule

For Lebesgue measure on `[-1, 1]`, the two nodes are `±1/√3` and both weights
are one. The first diagonal entries of powers of the Jacobi matrix therefore
give the normalized moments through degree three, but give `1/9` in degree
four instead of `1/5`.
-/

public section

open MeasureTheory Polynomial ProbabilityTheory
open TauCeti.OrthogonalPolynomials

namespace TauCeti.Examples.GaussLegendre

/-- The monic quadratic for Lebesgue measure on `[-1, 1]`. -/
theorem monic_two :
    monic legendreMeasure 2 = X ^ 2 - C (1 / 3 : ℝ) := by
  rw [monic_def, Fin.sum_univ_two]
  norm_num [monic_one, pairing_def, smul_eq_C_mul, ← pow_succ, integral_legendreMeasure,
    integral_id, integral_pow]
  norm_num [legendreMeasure_def, Measure.real, Real.volume_Icc]

/-- The two Gauss–Legendre nodes in increasing order. -/
theorem zeros_two :
    zeros legendreMeasure 2 0 = -(1 / Real.sqrt 3) ∧
    zeros legendreMeasure 2 1 = 1 / Real.sqrt 3 := by
  have hμ := isOrthogonalityMeasure_volume_restrict_Icc (a := -1) (b := 1) (by norm_num)
  rw [← legendreMeasure_def] at hμ
  have h (i : Fin 2) :
      zeros legendreMeasure 2 i = 1 / Real.sqrt 3 ∨
      zeros legendreMeasure 2 i = -(1 / Real.sqrt 3) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simpa [monic_two, sub_eq_zero] using hμ.eval_monic_zeros 2 i
  have hlt := hμ.zeros_strictMono 2 (show (0 : Fin 2) < 1 by decide)
  have hpos : 0 < 1 / Real.sqrt 3 := by positivity
  grind

/-- Each node of the two-point Gauss–Legendre rule has weight one. -/
theorem christoffelNumber_two (i : Fin 2) :
    christoffelNumber legendreMeasure 2 i = 1 := by
  have hμ := isOrthogonalityMeasure_volume_restrict_Icc (a := -1) (b := 1) (by norm_num)
  rw [← legendreMeasure_def] at hμ
  have hsum := sum_christoffelNumber hμ (n := 2) (by decide)
  have hlin := hμ.integral_eq_sum_christoffelNumber (n := 2) (q := X) (by simp)
  have h₁ : (∫ x, x ∂legendreMeasure) = 0 := by
    rw [integral_legendreMeasure, integral_id]
    norm_num
  rw [Fin.sum_univ_two] at hsum
  conv_rhs at hsum => norm_num [legendreMeasure_def, Measure.real, Real.volume_Icc]
  simp only [Fin.sum_univ_two, eval_X, h₁, zeros_two.1, zeros_two.2] at hlin
  field_simp at hlin
  fin_cases i <;> norm_num <;> linarith

/-- For the two-point rule, the first diagonal entry of every Jacobi matrix
power is the arithmetic mean of the corresponding powers of the two nodes. -/
theorem jacobiMatrix_pow_apply_zero (k : ℕ) :
    (orthonormalJacobiMatrix legendreMeasure 2 ^ k) 0 0 =
      ((-(1 / Real.sqrt 3)) ^ k + (1 / Real.sqrt 3) ^ k) / 2 := by
  have hμ := isOrthogonalityMeasure_volume_restrict_Icc (a := -1) (b := 1) (by norm_num)
  rw [← legendreMeasure_def] at hμ
  have h := moment_gaussMeasure hμ (n := 2) (by decide) k
  norm_num [moment_def, hμ.integral_gaussMeasure, Fin.sum_univ_two, christoffelNumber_two,
    zeros_two.1, zeros_two.2] at h
  norm_num [legendreMeasure_def, Measure.real, Real.volume_Icc] at h ⊢
  linarith

/-- The first diagonal entries of `J₂^k` for `k = 0, …, 4` are `1, 0, 1/3, 0, 1/9`.
By `moment_eq_jacobiMatrix_pow`, the first four are the normalized moments.
The normalized fourth moment is `1/5`. -/
theorem jacobiMatrix_powers_and_normalized_fourth_moment :
    (fun k : Fin 5 ↦
      (orthonormalJacobiMatrix legendreMeasure 2 ^ (k : ℕ)) 0 0) =
        ![1, 0, 1 / 3, 0, 1 / 9] ∧
    moment id 4 legendreMeasure / moment id 0 legendreMeasure = 1 / 5 := by
  constructor
  · have h₄ : Real.sqrt 3 ^ 4 = 9 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    funext k
    fin_cases k <;> norm_num [jacobiMatrix_pow_apply_zero, neg_pow, h₄]
  · simp only [moment_def, Pi.pow_apply, id_eq, pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [integral_legendreMeasure, integral_pow]
    norm_num [legendreMeasure_def, Measure.real, Real.volume_Icc]

end TauCeti.Examples.GaussLegendre
