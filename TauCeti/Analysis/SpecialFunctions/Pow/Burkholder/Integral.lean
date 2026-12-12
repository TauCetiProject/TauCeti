/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.Osekowski
public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Majorization

/-!
# Mellin representations of the radial Burkholder function

For `1 < p < 2` and `2 < p`, the radial function `burkholderU` is a positive multiple
of the Mellin integral of Osękowski's rescaled kernel. The exact normalization factors
connect scalar kernel integrals to the concavity and supporting bounds used in
Hilbert-space differential subordination. Both formulas hold for real `x`, `y` with
`0 ≤ x + y`; absolute convergence is supplied by
`integrableOn_rpow_mul_osekKernel_div`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.5, Propositions 4.5.19–4.5.22.
* A. Osękowski, *Sharp Martingale and Semimartingale Inequalities*, Birkhäuser, 2012.
-/

public section

namespace TauCeti

open Set MeasureTheory

/-- For `1 < p < 2` and real `x`, `y` with `0 ≤ x + y`, the radial Burkholder
function is a positive multiple of the Mellin integral of the lower kernel. -/
theorem burkholderU_eq_mul_integral_of_lt_two {p x y : ℝ} (hp : 1 < p) (h₂ : p < 2)
    (hxy : 0 ≤ x + y) :
    burkholderU p x y = p ^ (3 - p) * (2 - p) / 2 *
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ congrArg (t ^ (p - 1) * ·) (osekKernel_div_of_lt_two h₂ ht)),
    integral_osekowski_lt_two hp h₂ hxy, burkholderU_of_le_two hp h₂.le]
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < 2 - p := by linarith
  have hshift : 3 - p = (2 - p) + 1 := by ring
  rw [hshift, Real.rpow_add_one hp₀.ne']
  field_simp [hp₀.ne', hp₁.ne', hp₂.ne']

/-- For `2 < p` and real `x`, `y` with `0 ≤ x + y`, the radial Burkholder function
is a positive multiple of the Mellin integral of the upper kernel. -/
theorem burkholderU_eq_mul_integral_of_gt_two {p x y : ℝ} (hp : 2 < p) (hxy : 0 ≤ x + y) :
    burkholderU p x y = p ^ (3 - p) * (p - 1) ^ p * (p - 2) / 2 *
      ∫ t in Ioi (0 : ℝ), t ^ (p - 1) * osekKernel p (x / t) (y / t) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t ht ↦ congrArg (t ^ (p - 1) * ·) (osekKernel_div_of_two_le hp.le ht)),
    integral_osekowski_gt_two hp hxy, burkholderU_of_two_le hp.le, burkholderPhi_def]
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hp₂ : 0 < p - 2 := by linarith
  have hpow : p ^ (3 - p) = p / p ^ (p - 2) := by
    have hshift : 3 - p = 1 - (p - 2) := by ring
    rw [hshift, Real.rpow_sub hp₀, Real.rpow_one]
  have hpow' : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
    rw [← Real.rpow_add_one hp₁.ne', sub_add_cancel]
  rw [hpow, hpow']
  field_simp [hp₀.ne', hp₁.ne', hp₂.ne',
    Real.rpow_ne_zero hp₀.le hp₀.ne']
  ring

end TauCeti
