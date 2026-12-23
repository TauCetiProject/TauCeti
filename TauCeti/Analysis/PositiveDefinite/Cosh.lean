/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.AddGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cosh
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Positive definiteness of hyperbolic cosine quotients

The multiplier `cosh (a x) / cosh (b x)` preserves positive definiteness exactly when
`|a| ≤ |b|`. For `b = 1/2` this is the strip of parameters used in Odlyzko's positivity
criterion for discriminant bounds (A. M. Odlyzko, *Bounds for discriminants and related
estimates for class numbers, regulators and zeros of zeta functions*, §2, p. 122).

In Euler's product each quotient of factors is a convex combination of the constant one
and a rescaling of the characteristic function of the standard Laplace distribution.
The latter is evaluated by `TauCeti.Probability.charFun_laplaceMeasure`.
-/

public section

open Filter Real
open scoped ComplexOrder

namespace TauCeti

/-- The Lorentzian is positive definite. At width zero the displayed quotient vanishes. -/
theorem isPositiveDefiniteSub_sq_div_sq_add_sq (c : ℝ) :
    IsPositiveDefiniteSub fun x : ℝ ↦ ((c ^ 2 / (c ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · simpa [hc] using (isPositiveDefiniteSub_zero (G := ℝ))
  have hp := isPositiveDefiniteSub_charFun (μ := Probability.laplaceMeasure 0 |c|⁻¹)
  refine Eq.mp (congrArg IsPositiveDefiniteSub ?_) hp
  funext x
  rw [Probability.charFun_laplaceMeasure (inv_pos.mpr (abs_pos.mpr hc))]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [inv_pow, sq_abs, inv_mul_eq_div, one_add_div (pow_ne_zero 2 hc), one_div, inv_div]

-- The centered Laplace law at scale 1/c gives the values 1 at zero and 1/2 at c.
example {c : ℝ} (hc : 0 < c) :
    MeasureTheory.charFun (Probability.laplaceMeasure 0 c⁻¹) 0 = 1 := by
  simp [Probability.charFun_laplaceMeasure (inv_pos.mpr hc)]

example {c : ℝ} (hc : 0 < c) :
    MeasureTheory.charFun (Probability.laplaceMeasure 0 c⁻¹) c = 1 / 2 := by
  rw [Probability.charFun_laplaceMeasure (inv_pos.mpr hc)]
  simp [hc.ne', one_add_one_eq_two]

/-- A quotient of quadratic Euler factors with ordered scales is positive definite. -/
theorem isPositiveDefiniteSub_one_add_sq_div_one_add_sq {a b : ℝ} (h : |a| ≤ |b|) :
    IsPositiveDefiniteSub fun x : ℝ ↦
      (((1 + (a * x) ^ 2) / (1 + (b * x) ^ 2) : ℝ) : ℂ) := by
  by_cases hb : b = 0
  · subst b
    have ha : a = 0 := by simpa using h
    simpa [ha] using (isPositiveDefiniteSub_const (G := ℝ) (k := 1) zero_le_one)
  have hr : 0 ≤ 1 - (a / b) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_ne_zero hb)]
    exact sq_le_sq.mpr h
  have hp := (isPositiveDefiniteSub_const (G := ℝ)
    (Complex.zero_le_real.mpr (sq_nonneg (a / b)))).add
      (((isPositiveDefiniteSub_sq_div_sq_add_sq 1).comp_smul b).real_smul hr)
  refine Eq.mp (congrArg IsPositiveDefiniteSub ?_) hp
  funext x
  simp only [smul_eq_mul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_inj, one_pow]
  field_simp
  ring

/-- The hyperbolic cosine quotient is positive definite exactly when the numerator's
absolute scale is at most the denominator's. Equality gives the constant function one. -/
theorem isPositiveDefiniteSub_cosh_mul_div_cosh_mul_iff {a b : ℝ} :
    (IsPositiveDefiniteSub fun x : ℝ ↦ ((cosh (a * x) / cosh (b * x) : ℝ) : ℂ)) ↔
      |a| ≤ |b| := by
  constructor
  · intro hp
    by_contra! h
    obtain ⟨x, hx⟩ := ((tendsto_cosh_mul_div_cosh_mul_atTop h).eventually
      (eventually_gt_atTop 1)).exists
    have hle := hp.norm_apply_le_map_zero_re x
    simp only [mul_zero, cosh_zero, div_one, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs] at hle
    exact hx.not_ge ((le_abs_self _).trans hle)
  · intro h
    let r (j : ℕ) : ℝ := 2 / ((2 * j + 1) * π)
    let F (j : ℕ) (x : ℝ) : ℂ :=
      (((1 + (r j * (a * x)) ^ 2) / (1 + (r j * (b * x)) ^ 2) : ℝ) : ℂ)
    have hp (j : ℕ) : IsPositiveDefiniteSub (F j) := by
      simpa only [F, smul_eq_mul, mul_left_comm (r j)] using
        (isPositiveDefiniteSub_one_add_sq_div_one_add_sq h).comp_smul (r j)
    refine IsPositiveDefiniteSub.of_tendsto (l := atTop)
      (F := fun n : ℕ ↦ fun x ↦ ∏ j ∈ Finset.range n, F j x)
      (Eventually.of_forall fun _ ↦ IsPositiveDefiniteSub.prod fun j _ ↦ hp j) fun x ↦ ?_
    have hl := (hasProd_euler_cosh_prod (a * x)).div₀ (hasProd_euler_cosh_prod (b * x))
      (cosh_pos _).ne'
    simpa only [F, r, Complex.ofReal_prod] using
      tendsto_ofReal_iff.mpr hl.tendsto_prod_nat

end TauCeti
