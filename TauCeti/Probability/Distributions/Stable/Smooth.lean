/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Analysis.Bochner.CharFun.Smooth
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Smooth densities of scalar stable laws

The modulus of a positive-scale stable characteristic function is `exp (-|s t| ^ α)`.
Every natural polynomial weight remains integrable, so Fourier differentiation makes the
existing inversion density `stablePDFReal` smooth. This holds at shape one and at full
skewness, where formulas for the characteristic exponent require separate branches.

The smoothness statement also covers invalid parameters and zero scale: the chosen density
vanishes there. At valid shape and zero scale the law is Dirac, and this zero function is
not a density of that law.

The weighted integrability proof uses the two-sided Gamma integrability criterion, and the
smoothness proof uses `MeasureTheory.Measure.contDiff_charFunDensity`.

For valid parameters the first weighted integral of the characteristic function `φ` is
`∫ |t| |φ(t)| dt = 2 Γ(2/α) / (α s²)`, the case `n = 1` of
`TauCeti.Probability.integral_norm_pow_mul_norm_charFun_stableMeasure`. So the density `g` is
Lipschitz with constant `Γ(2/α) / (π α s²)`, and for `s > 0` the mass of an interval `[u, v]`,
`u ≤ v`, is `(v - u) g(u)` with an error of at most `Γ(2/α) / (2 π α s²) (v - u)²`.

## Main results

* `TauCeti.Probability.contDiff_stablePDFReal`: the stable density is smooth.
* `TauCeti.Probability.lipschitzWith_stablePDFReal`: a Lipschitz constant for the density.
* `TauCeti.Probability.abs_stableMeasure_real_Icc_sub_mul_stablePDFReal_le`: the mass of an
  interval under a stable law of positive scale, with an error quadratic in its length.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, section 3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff Real

namespace TauCeti.Probability

variable {α β : ℝ}

/-- Every natural polynomial weight of a positive-scale stable characteristic function is
integrable. Invalid shapes give the zero characteristic function. -/
theorem integrable_norm_pow_mul_norm_charFun_stableMeasure (α β : ℝ) {s : ℝ≥0}
    (hs : 0 < s) (m : ℝ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ ‖t‖ ^ n * ‖charFun (stableMeasure α β s m) t‖) := by
  by_cases h : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  · have hs' : (s : ℝ) ≠ 0 := (NNReal.coe_pos.2 hs).ne'
    have hint := (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff h.1.1
      (q := (n : ℝ))).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hscaled := (hint.comp_mul_left' hs').const_mul ((s : ℝ) ^ n)⁻¹
    refine hscaled.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [norm_charFun_stableMeasure h.1 h.2]
    simp only [Real.rpow_natCast, abs_mul, abs_of_nonneg s.coe_nonneg, mul_pow,
      Real.norm_eq_abs]
    field_simp [hs']
  · simp_rw [stableMeasure_of_not_valid h, charFun_zero_measure, norm_zero, mul_zero]
    exact integrable_zero _ _ _

/-- The chosen stable density is smooth in its sample point for every parameter value.
For positive scale it is a density of the stable law; for zero scale it is identically zero. -/
@[fun_prop]
theorem contDiff_stablePDFReal (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    ContDiff ℝ ∞ (stablePDFReal α β s m) := by
  by_cases hs : s = 0
  · subst s
    simpa only [funext (stablePDFReal_zero_scale α β m)] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)))
  · rw [funext (stablePDFReal_def α β s m)]
    exact Measure.contDiff_charFunDensity fun n _ ↦
      integrable_norm_pow_mul_norm_charFun_stableMeasure α β (pos_iff_ne_zero.2 hs) m n

/-- The first weight of `integrable_norm_pow_mul_norm_charFun_stableMeasure`. -/
private theorem integrable_norm_mul_norm_charFun_stableMeasure (α β : ℝ) {s : ℝ≥0} (hs : 0 < s)
    (m : ℝ) : Integrable fun t : ℝ ↦ ‖t‖ * ‖charFun (stableMeasure α β s m) t‖ := by
  simpa using integrable_norm_pow_mul_norm_charFun_stableMeasure α β hs m 1

/-- The first weight of `integral_norm_pow_mul_norm_charFun_stableMeasure`. -/
private theorem integral_norm_mul_norm_charFun_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1)
    (s : ℝ≥0) (m : ℝ) :
    ∫ t : ℝ, ‖t‖ * ‖charFun (stableMeasure α β s m) t‖ =
      2 / α * Real.Gamma (2 / α) / (s : ℝ) ^ 2 := by
  simpa [one_add_one_eq_two] using integral_norm_pow_mul_norm_charFun_stableMeasure hα hβ s m 1

/-- **The stable density is Lipschitz**, with constant `Γ(2/α) / (π α s²)`. For invalid parameters
and at scale zero the density is `0`. -/
theorem lipschitzWith_stablePDFReal (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    LipschitzWith (Real.toNNReal (Real.Gamma (2 / α) / (π * α * s ^ 2)))
      (stablePDFReal α β s m) := by
  by_cases hv : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  swap
  · rw [funext (stablePDFReal_of_not_valid hv s m)]
    exact (LipschitzWith.const 0).weaken zero_le
  rcases eq_zero_or_pos s with rfl | hs
  · rw [funext (stablePDFReal_zero_scale α β m)]
    exact (LipschitzWith.const 0).weaken zero_le
  have h := Measure.lipschitzWith_charFunDensity
    (integrable_norm_mul_norm_charFun_stableMeasure α β hs m)
  rw [integral_norm_mul_norm_charFun_stableMeasure hv.1 hv.2,
    ← funext (stablePDFReal_def α β s m)] at h
  convert h using 2
  field_simp

/-- **The mass of a short interval under a stable law.** For positive scale and `u ≤ v`, the mass of
`[u, v]` differs from `(v - u) g(u)`, where `g` is the density, by at most
`Γ(2/α) / (2 π α s²) (v - u)²`. For invalid parameters with `0 ≤ α` the law and `g` are zero. -/
theorem abs_stableMeasure_real_Icc_sub_mul_stablePDFReal_le (hα : 0 ≤ α) (β : ℝ) {s : ℝ≥0}
    (hs : 0 < s) (m : ℝ) {u v : ℝ} (huv : u ≤ v) :
    |(stableMeasure α β s m).real (Icc u v) - (v - u) * stablePDFReal α β s m u| ≤
      Real.Gamma (2 / α) / (2 * π * α * s ^ 2) * (v - u) ^ 2 := by
  by_cases hv : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  swap
  · simp only [stablePDFReal_of_not_valid hv, stableMeasure_of_not_valid hv, measureReal_zero,
      Pi.zero_apply, mul_zero, sub_self, abs_zero]
    positivity
  rw [stablePDFReal_def]
  refine (Measure.abs_measureReal_Icc_sub_mul_charFunDensity_le
    (integrable_norm_mul_norm_charFun_stableMeasure α β hs m) huv).trans_eq ?_
  rw [integral_norm_mul_norm_charFun_stableMeasure hv.1 hv.2]
  field_simp
  ring

end TauCeti.Probability
