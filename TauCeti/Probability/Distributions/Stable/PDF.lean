/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# The density of a scalar stable law

A stable law `stableMeasure α β s m` with positive scale `s` has characteristic function `φ` of
modulus `|φ(t)| = exp (-|s t| ^ α)`, which is integrable on the real line. Fourier inversion
(`MeasureTheory.Measure.eq_withDensity_charFunDensity`) therefore gives the law a bounded
continuous density

`f(x) = (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt`,

defined here as `stablePDFReal α β s m`. It is nonnegative and continuous for all parameters and,
for valid shapes and positive scale, bounded by `Γ(1/α) / (π α s)`, the value of `(2π)⁻¹ ∫ |φ|`.

For invalid shapes the law is zero and so is its density. At scale zero the law of a valid shape
is a Dirac mass, which has no density; its characteristic function is not integrable and
`stablePDFReal` vanishes.

## Main definitions

* `TauCeti.Probability.stablePDFReal`: the real density of a stable law.
* `TauCeti.Probability.stablePDF`: its `ℝ≥0∞`-valued companion.

## Main results

* `TauCeti.Probability.stablePDFReal_eq`: the density written through the stable characteristic
  exponent.
* `TauCeti.Probability.stablePDFReal_of_invalid` and `TauCeti.Probability.stablePDFReal_zero_scale`:
  the density vanishes for invalid shapes and at scale zero.
* `TauCeti.Probability.stablePDFReal_neg_skew` and `TauCeti.Probability.stablePDF_neg_skew`:
  reflection of the density.
* `TauCeti.Probability.stablePDFReal_add_location`: changing the location translates the density.
* `TauCeti.Probability.integrable_charFun_stableMeasure`: positive-scale stable characteristic
  functions are integrable.
* `TauCeti.Probability.integral_norm_pow_mul_norm_charFun_stableMeasure`: for valid shapes,
  `∫ |t|ⁿ |φ(t)| dt = 2 Γ((n + 1)/α) / (α s ^ (n + 1))`;
  `TauCeti.Probability.integral_norm_charFun_stableMeasure` is the case `n = 0`.
* `TauCeti.Probability.stableMeasure_eq_withDensity`: for positive scale the law is
  `volume.withDensity (stablePDF α β s m)`.
* `TauCeti.Probability.stablePDFReal_two` and `TauCeti.Probability.stablePDFReal_one_zero`: the
  normal density at `α = 2`, `|β| ≤ 1` and the Cauchy density at `α = 1`, `β = 0`.
* `TauCeti.Probability.integrable_stablePDFReal`: the chosen real density is integrable for every
  parameter value.
* `TauCeti.Probability.stablePDFReal_nonneg`, `TauCeti.Probability.continuous_stablePDFReal` and
  `TauCeti.Probability.stablePDFReal_le`: nonnegativity, continuity and the uniform bound.
* `TauCeti.Probability.stablePDFReal_zero_skew_self` and
  `TauCeti.Probability.iSup_stablePDFReal_zero_skew`: for skewness `0` the uniform bound is attained
  at the location, so it is the largest value of the density.
* `TauCeti.Probability.stablePDFReal_affine`: the density of an affine image of a stable law.
* `TauCeti.Probability.norm_stablePDFReal_le_integral`: the bound `(2π)⁻¹ ∫ ‖φ‖` (Bochner
  integral) for every parameter value.
* `TauCeti.Probability.mutuallySingular_stableMeasure_zero_scale`: a zero-scale stable law is
  singular with respect to Lebesgue measure.
* `TauCeti.Probability.not_isDegenerate_stableMeasure`: a stable law of positive scale is not a
  point mass.
* `TauCeti.Probability.tendsto_stablePDFReal_cocompact`: the density tends to zero at infinity.
* `TauCeti.Probability.hasPDF_of_hasLaw_stableMeasure`,
  `TauCeti.Probability.pdf_eq_stablePDF_of_hasLaw_stableMeasure` and
  `TauCeti.Probability.rnDeriv_stableMeasure`: the density interfaces.

## References

* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer,
  2020, chapter 1 and section 3.2.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley (1971), Section XV.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal ENNReal Real

namespace TauCeti.Probability

variable {α β : ℝ} {s : ℝ≥0}

/-! ### The characteristic function -/

/-- The characteristic function of a stable law of valid shape has modulus
`exp (-|s t| ^ α)`. -/
theorem norm_charFun_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) (s : ℝ≥0) (m t : ℝ) :
    ‖charFun (stableMeasure α β s m) t‖ = Real.exp (-|s * t| ^ α) := by
  rw [charFun_stableMeasure hα hβ, Complex.norm_exp, add_re,
    stableCharacteristicExponent_re hα.1.ne']
  simp

/-- The weighted integrals of the characteristic function `φ` of a stable law are
`∫ |t|ⁿ |φ(t)| dt = 2 Γ((n + 1)/α) / (α s ^ (n + 1))`. At scale zero `|φ| = 1`, the integral
diverges, and both sides are `0` by convention. -/
theorem integral_norm_pow_mul_norm_charFun_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1)
    (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    ∫ t : ℝ, ‖t‖ ^ n * ‖charFun (stableMeasure α β s m) t‖ =
      2 / α * Real.Gamma ((n + 1) / α) / (s : ℝ) ^ (n + 1) := by
  have hint (t : ℝ) : ‖t‖ ^ n * ‖charFun (stableMeasure α β s m) t‖ =
      |t| ^ (n : ℝ) * Real.exp (-(s : ℝ) ^ α * |t| ^ α) := by
    rw [norm_charFun_stableMeasure hα hβ, Real.rpow_natCast, Real.norm_eq_abs, Real.abs_mul_rpow,
      NNReal.abs_eq, neg_mul]
  simp_rw [hint]
  rcases eq_or_ne s 0 with rfl | hs
  · have h := (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := n) (b := 0) hα.1).not.2
      (by simp)
    simpa [Real.zero_rpow hα.1.ne'] using integral_undef h
  · have hs' : 0 < (s : ℝ) := by positivity
    have hpow : ((s : ℝ) ^ α) ^ (-((n : ℝ) + 1) / α) = ((s : ℝ) ^ (n + 1))⁻¹ := by
      rw [← Real.rpow_mul hs'.le, mul_div_cancel₀ _ hα.1.ne', Real.rpow_neg hs'.le]
      norm_cast
    rw [integral_abs_rpow_mul_exp_neg_mul_abs_rpow hα.1 (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity), hpow]
    ring

/-- The integral of the modulus of the characteristic function `φ` of a stable law is
`∫ |φ(t)| dt = 2 Γ(1/α) / (α s)`. At scale zero both sides are `0` by convention. -/
theorem integral_norm_charFun_stableMeasure (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) (s : ℝ≥0) (m : ℝ) :
    ∫ t : ℝ, ‖charFun (stableMeasure α β s m) t‖ = 2 / α * Real.Gamma α⁻¹ / s := by
  simpa using integral_norm_pow_mul_norm_charFun_stableMeasure hα hβ s m 0

/-- A stable law of positive scale has an integrable characteristic function. For invalid
shapes the law and its characteristic function are zero. -/
theorem integrable_charFun_stableMeasure (α β : ℝ) (hs : 0 < s) (m : ℝ) :
    Integrable (charFun (stableMeasure α β s m)) := by
  by_cases h : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  · have hint : Integrable fun t : ℝ ↦ Real.exp (-|(s : ℝ) * t| ^ α) := by
      have h0 := (integrable_abs_rpow_mul_exp_neg_abs_rpow_iff h.1.1 (q := 0)).2 (by norm_num)
      simp only [Real.rpow_zero, one_mul] at h0
      exact h0.comp_mul_left' (NNReal.coe_pos.2 hs).ne'
    exact hint.mono' continuous_charFun.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (norm_charFun_stableMeasure h.1 h.2 s m t).le)
  · rw [stableMeasure_of_not_valid h]
    exact (integrable_zero ℝ ℂ volume).congr (ae_of_all _ fun _ ↦ charFun_zero_measure.symm)

/-! ### The density -/

/-- The density of the stable law `stableMeasure α β s m`: the Fourier inversion
`x ↦ (2π)⁻¹ * Re ∫ t, exp (-i t x) * φ(t) dt` of its characteristic function `φ`. It is a density
of the law for positive scale (`stableMeasure_eq_withDensity`) and vanishes for invalid shapes
and at scale zero. -/
def stablePDFReal (α β : ℝ) (s : ℝ≥0) (m x : ℝ) : ℝ :=
  (stableMeasure α β s m).charFunDensity x

/-- The `ℝ≥0∞`-valued density of the stable law. -/
def stablePDF (α β : ℝ) (s : ℝ≥0) (m x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (stablePDFReal α β s m x)

theorem stablePDFReal_def (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α β s m x = (stableMeasure α β s m).charFunDensity x := by
  rw [stablePDFReal]

theorem stablePDF_eq_ofReal (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    stablePDF α β s m x = ENNReal.ofReal (stablePDFReal α β s m x) := by
  rw [stablePDF]

/-- For valid shapes, the stable density is the Fourier inversion of
`t ↦ exp (i m t + Ψ_{α,β}(s t))`. -/
theorem stablePDFReal_eq (hα : α ∈ Ioc 0 2) (hβ : |β| ≤ 1) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α β s m x = (2 * π)⁻¹ * (∫ t : ℝ, cexp (-(t * x * I)) *
      cexp ((m * t : ℝ) * I + stableCharacteristicExponent α β (s * t))).re := by
  simp_rw [stablePDFReal_def, Measure.charFunDensity_def, charFun_stableMeasure hα hβ]

/-- For invalid shapes the stable density vanishes. -/
@[simp]
theorem stablePDFReal_of_invalid (h : α ≤ 0 ∨ 2 < α ∨ 1 < |β|) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α β s m x = 0 := by
  simp [stablePDFReal_def, Measure.charFunDensity_def, stableMeasure_of_invalid h,
    charFun_zero_measure]

/-- Failure of the combined shape and skewness validity condition gives the zero density. -/
-- The disjunctive variant is the simp rule; this hypothesis is not in simp normal form.
theorem stablePDFReal_of_not_valid (h : ¬(α ∈ Ioc 0 2 ∧ |β| ≤ 1)) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α β s m x = 0 :=
  stablePDFReal_of_invalid
    (by simpa only [mem_Ioc, not_and_or, not_lt, not_le, or_assoc] using h) s m x

/-- Changing the location translates the stable density. -/
theorem stablePDFReal_add_location (α β : ℝ) (s : ℝ≥0) (m a x : ℝ) :
    stablePDFReal α β s (m + a) x = stablePDFReal α β s m (x - a) := by
  have hmap : stableMeasure α β s (m + a) = (stableMeasure α β s m).map (· + a) := by
    simpa [add_comm] using (stableMeasure_map_affine (α := α) (β := β) (s := s) (m := m) (a := a)
      (b := 1) (.inl one_ne_zero)).symm
  rw [stablePDFReal_def, hmap, Measure.charFunDensity_map_add_const, stablePDFReal_def]

/-- At scale zero the stable density vanishes. For a valid shape the law is a Dirac mass, whose
characteristic function has modulus one and is not integrable; for an invalid shape the law is
zero. -/
@[simp]
theorem stablePDFReal_zero_scale (α β m x : ℝ) : stablePDFReal α β 0 m x = 0 := by
  by_cases hv : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  · obtain ⟨hα, hβ⟩ := hv
    rw [stablePDFReal_def, stableMeasure_zero_scale hα hβ, Measure.charFunDensity_dirac,
      Pi.zero_apply]
  · exact stablePDFReal_of_not_valid hv 0 m x

/-- At scale zero the stable density vanishes. -/
@[simp]
theorem stablePDF_zero_scale (α β m : ℝ) : stablePDF α β 0 m = 0 := by
  ext x
  simp [stablePDF_eq_ofReal]

/-- For invalid shapes the stable density vanishes. -/
@[simp]
theorem stablePDF_of_invalid (h : α ≤ 0 ∨ 2 < α ∨ 1 < |β|) (s : ℝ≥0) (m : ℝ) :
    stablePDF α β s m = 0 := by
  ext x
  simp [stablePDF_eq_ofReal, stablePDFReal_of_invalid h]

/-- Reflection of the sample point and of the location negates the skewness in the stable density.
This holds for all parameters. -/
theorem stablePDFReal_neg_skew (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α (-β) s m x = stablePDFReal α β s (-m) (-x) := by
  have hchar (t : ℝ) :
      charFun (stableMeasure α (-β) s m) (-t) = charFun (stableMeasure α β s (-m)) t := by
    rw [← neg_neg m, ← stableMeasure_map_neg, neg_neg]
    simpa using charFun_map_mul (μ := stableMeasure α β s (-m)) (-1) (-t)
  rw [stablePDFReal_def, stablePDFReal_def, Measure.charFunDensity_def, Measure.charFunDensity_def,
    ← integral_neg_eq_self]
  simp only [hchar, Complex.ofReal_neg, neg_mul, mul_neg]

/-- Reflection of the sample point and of the location negates the skewness in the `ℝ≥0∞`-valued
stable density. This holds for all parameters. -/
theorem stablePDF_neg_skew (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    stablePDF α (-β) s m x = stablePDF α β s (-m) (-x) := by
  rw [stablePDF_eq_ofReal, stablePDFReal_neg_skew, stablePDF_eq_ofReal]

/-- The stable density is nonnegative. -/
theorem stablePDFReal_nonneg (α β : ℝ) (s : ℝ≥0) (m x : ℝ) : 0 ≤ stablePDFReal α β s m x :=
  Measure.charFunDensity_nonneg x

@[simp]
theorem toReal_stablePDF (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    (stablePDF α β s m x).toReal = stablePDFReal α β s m x :=
  ENNReal.toReal_ofReal (stablePDFReal_nonneg α β s m x)

/-- The density of the affine image `x ↦ a + b * x` of a stable law, whose parameters are those of
`TauCeti.Probability.stableMeasure_map_affine`: it is `|b|⁻¹ * f((x - a) / b)`, where `f` is the
density of the original law. This holds for all shapes and scales. For `b = 0` both sides are `0`:
the image is a point mass or zero. -/
theorem stablePDFReal_affine (α β : ℝ) (s : ℝ≥0) (m a b x : ℝ) :
    stablePDFReal α (Real.sign b * β) (‖b‖₊ * s) (a + b * m) x =
      |b|⁻¹ * stablePDFReal α β s m ((x - a) / b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [stablePDFReal_def, stablePDFReal_def, ← stableMeasure_map_affine (.inl hb),
    Measure.charFunDensity_map_affine]

/-- The stable density is continuous for all parameters. -/
@[fun_prop]
theorem continuous_stablePDFReal (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    Continuous (stablePDFReal α β s m) :=
  Measure.continuous_charFunDensity

/-- The stable density tends to `0` at infinity for all parameters. -/
theorem tendsto_stablePDFReal_cocompact (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    Filter.Tendsto (stablePDFReal α β s m) (Filter.cocompact ℝ) (nhds 0) :=
  Measure.tendsto_charFunDensity_cocompact

@[fun_prop]
theorem measurable_stablePDFReal (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    Measurable (stablePDFReal α β s m) :=
  (continuous_stablePDFReal α β s m).measurable

@[fun_prop]
theorem measurable_stablePDF (α β : ℝ) (s : ℝ≥0) (m : ℝ) : Measurable (stablePDF α β s m) :=
  (measurable_stablePDFReal α β s m).ennreal_ofReal

/-- The stable density is uniformly bounded for every parameter value, by `(2π)⁻¹` times the
Bochner integral `∫ t, ‖φ t‖` of the modulus of its characteristic function `φ`. For positive
scale this integral is the `L¹` norm of `φ`; it vanishes when `φ` is not integrable (valid
parameters at scale zero) and when `φ = 0` (invalid parameters). -/
theorem norm_stablePDFReal_le_integral (α β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    ‖stablePDFReal α β s m x‖ ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖charFun (stableMeasure α β s m) t‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stablePDFReal_nonneg α β s m x), stablePDFReal_def]
  exact Measure.charFunDensity_le _ x

/-- **The stable density is bounded.** For `0 < α ≤ 2` and valid skewness it is at most
`Γ(1/α) / (π α s)`, which is `(2π)⁻¹ ∫ |φ|` for positive scale. For invalid parameters the density
vanishes and the right-hand side is nonnegative for `0 ≤ α`. At scale zero the density vanishes
(`stablePDFReal_zero_scale`) and the right-hand side vanishes by the division-by-zero
convention. -/
theorem stablePDFReal_le (hα : 0 ≤ α) (β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    stablePDFReal α β s m x ≤ Real.Gamma α⁻¹ / (π * α * s) := by
  by_cases hv : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  · refine (Measure.charFunDensity_le _ x).trans_eq ?_
    rw [integral_norm_charFun_stableMeasure hv.1 hv.2]
    field_simp
  · rw [stablePDFReal_of_not_valid hv]
    exact div_nonneg (Real.Gamma_nonneg_of_nonneg (inv_nonneg.2 hα)) (by positivity)

/-- For `0 ≤ α`, the norm of the stable density is at most `Γ(1/α) / (π α s)`. -/
theorem norm_stablePDFReal_le (hα : 0 ≤ α) (β : ℝ) (s : ℝ≥0) (m x : ℝ) :
    ‖stablePDFReal α β s m x‖ ≤ Real.Gamma α⁻¹ / (π * α * s) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stablePDFReal_nonneg α β s m x)]
  exact stablePDFReal_le hα β s m x

/-- The density of a symmetric stable law takes the value `Γ(1/α) / (π α s)` at the location. By
`stablePDFReal_le` this is its largest value. At `α = 0` and at scale zero both sides are `0`. -/
theorem stablePDFReal_zero_skew_self (hα : α ∈ Icc 0 2) (s : ℝ≥0) (m : ℝ) :
    stablePDFReal α 0 s m m = Real.Gamma α⁻¹ / (π * α * s) := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · simp [stablePDFReal_of_invalid]
  have hα' : α ∈ Ioc 0 2 := ⟨hα0, hα.2⟩
  have hm : stablePDFReal α 0 s m m = stablePDFReal α 0 s 0 0 := by
    simpa using stablePDFReal_add_location α 0 s 0 m m
  -- At location `0` the characteristic function `φ` is equal to its modulus.
  have hφ (t : ℝ) : charFun (stableMeasure α 0 s 0) t = ‖charFun (stableMeasure α 0 s 0) t‖ := by
    rw [norm_charFun_stableMeasure hα' (by simp),
      charFun_stableMeasure_zero_skew_zero_location hα']
  have hint : (∫ t, charFun (stableMeasure α 0 s 0) t).re = 2 / α * Real.Gamma α⁻¹ / s := by
    rw [integral_congr_ae (ae_of_all _ hφ), integral_complex_ofReal, ofReal_re,
      integral_norm_charFun_stableMeasure hα' (by simp)]
  rw [hm, stablePDFReal_def, Measure.charFunDensity_def]
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, hint]
  field_simp

/-- The largest value of the density of a symmetric stable law is `Γ(1/α) / (π α s)`. At `α = 0` and
at scale zero the density vanishes and the right-hand side is `0`. -/
theorem iSup_stablePDFReal_zero_skew (hα : α ∈ Icc 0 2) (s : ℝ≥0) (m : ℝ) :
    ⨆ x, stablePDFReal α 0 s m x = Real.Gamma α⁻¹ / (π * α * s) := by
  have h : IsGreatest (range (stablePDFReal α 0 s m)) (Real.Gamma α⁻¹ / (π * α * s)) :=
    ⟨⟨m, stablePDFReal_zero_skew_self hα s m⟩, forall_mem_range.2 (stablePDFReal_le hα.1 0 s m)⟩
  exact h.isLUB.iSup_eq

/-! ### The law as a measure with density -/

/-- **Stable laws of positive scale have a density.** The law is Lebesgue measure weighted by
`stablePDF`. This holds for invalid shapes too, where both sides vanish. -/
theorem stableMeasure_eq_withDensity (α β : ℝ) (hs : 0 < s) (m : ℝ) :
    stableMeasure α β s m = volume.withDensity (stablePDF α β s m) := by
  simp_rw [funext (stablePDF_eq_ofReal α β s m), stablePDFReal_def]
  exact Measure.eq_withDensity_charFunDensity (integrable_charFun_stableMeasure α β hs m)

/-- **Stable laws of positive scale have a real-valued density.** The law is Lebesgue measure
weighted by `ENNReal.ofReal ∘ stablePDFReal`. -/
theorem stableMeasure_eq_withDensity_ofReal (α β : ℝ) (hs : 0 < s) (m : ℝ) :
    stableMeasure α β s m =
      volume.withDensity fun x ↦ ENNReal.ofReal (stablePDFReal α β s m x) := by
  rw [stableMeasure_eq_withDensity α β hs, funext (stablePDF_eq_ofReal α β s m)]

/-- At `α = 2` the stable density is the normal density with mean `m` and variance `2 s²`. At scale
zero both sides are `0`. -/
@[simp]
theorem stablePDFReal_two (hβ : |β| ≤ 1) (s : ℝ≥0) (m : ℝ) :
    stablePDFReal 2 β s m = gaussianPDFReal m (2 * s ^ 2) := by
  rw [funext (stablePDFReal_def 2 β s m), stableMeasure_two hβ, charFunDensity_gaussianReal]

/-- At `α = 1` and skewness `0` the stable density is the Cauchy density. At scale zero both sides
are `0`. -/
@[simp]
theorem stablePDFReal_one_zero (s : ℝ≥0) (m : ℝ) :
    stablePDFReal 1 0 s m = cauchyPDFReal m s := by
  rcases eq_zero_or_pos s with rfl | hs
  · ext x
    simp
  refine continuous_eq_of_withDensity_ofReal_eq (ν := volume) (continuous_stablePDFReal 1 0 s m)
    (contDiff_cauchyPDFReal m s (n := 0)).continuous (stablePDFReal_nonneg 1 0 s m)
    (fun x ↦ (cauchyPDF_pos m hs.ne' x).le) ?_
  rw [← stableMeasure_eq_withDensity_ofReal 1 0 hs, stableMeasure_one_zero,
    cauchyMeasure_of_scale_ne_zero m hs.ne', funext (cauchyPDF_def m s)]

/-- At `α = 2` the `ℝ≥0∞`-valued stable density is the normal density with mean `m` and variance
`2 s²`. -/
@[simp]
theorem stablePDF_two (hβ : |β| ≤ 1) (s : ℝ≥0) (m : ℝ) :
    stablePDF 2 β s m = gaussianPDF m (2 * s ^ 2) := by
  ext x
  rw [stablePDF_eq_ofReal, stablePDFReal_two hβ, gaussianPDF]

/-- At `α = 1` and skewness `0` the `ℝ≥0∞`-valued stable density is the Cauchy density. -/
@[simp]
theorem stablePDF_one_zero (s : ℝ≥0) (m : ℝ) : stablePDF 1 0 s m = cauchyPDF m s := by
  ext x
  rw [stablePDF_eq_ofReal, stablePDFReal_one_zero, cauchyPDF_def]

/-- The chosen real stable density is integrable for every parameter value. At zero scale and
at invalid parameters this uses the library's zero-density convention. -/
theorem integrable_stablePDFReal (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    Integrable (stablePDFReal α β s m) := by
  rcases eq_zero_or_pos s with rfl | hs
  · exact (integrable_zero ℝ ℝ volume).congr
      (ae_of_all _ fun x ↦ (stablePDFReal_zero_scale α β m x).symm)
  · exact MeasureTheory.integrable_of_eq_withDensity
      (stableMeasure_eq_withDensity_ofReal α β hs m)
      (measurable_stablePDFReal α β s m).aemeasurable
      (.of_forall fun x ↦ stablePDFReal_nonneg α β s m x)

/-- A positive-scale stable law is absolutely continuous with respect to Lebesgue measure.
This includes invalid shapes, for which the stable law is the zero measure. -/
theorem stableMeasure_absolutelyContinuous (hs : 0 < s) :
    stableMeasure α β s m ≪ volume := by
  rw [stableMeasure_eq_withDensity α β hs]
  exact MeasureTheory.withDensity_absolutelyContinuous volume (stablePDF α β s m)

/-- A positive-scale stable law gives every singleton zero mass. -/
@[simp]
theorem stableMeasure_singleton (hs : 0 < s) (x : ℝ) :
    stableMeasure α β s m {x} = 0 :=
  stableMeasure_absolutelyContinuous hs (measure_singleton x)

/-- A stable law of positive scale is not a point mass. -/
theorem not_isDegenerate_stableMeasure (hs : 0 < s) (m : ℝ) :
    ¬ IsDegenerate (stableMeasure α β s m) := by
  have : NullSingletonClass (stableMeasure α β s m) := ⟨stableMeasure_singleton hs⟩
  exact Measure.not_isDegenerate_of_nullSingletonClass _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m : ℝ}

/-- A random variable with a positive-scale stable law has a density. -/
theorem hasPDF_of_hasLaw_stableMeasure (hs : 0 < s) (hX : HasLaw X (stableMeasure α β s m) P) :
    HasPDF X P volume :=
  HasLaw.hasPDF (by rwa [stableMeasure_eq_withDensity α β hs] at hX)
    (measurable_stablePDF α β s m).aemeasurable

/-- Every zero-scale stable measure is singular with respect to Lebesgue measure. For invalid
shape or skewness parameters, this is the singularity of the zero measure. -/
theorem mutuallySingular_stableMeasure_zero_scale (α β m : ℝ) :
    stableMeasure α β 0 m ⟂ₘ volume := by
  by_cases h : α ∈ Ioc 0 2 ∧ |β| ≤ 1
  · rw [stableMeasure_zero_scale h.1 h.2]
    exact mutuallySingular_dirac m volume
  · rw [stableMeasure_of_not_valid h]
    exact Measure.MutuallySingular.zero_left

/-- The Radon–Nikodym derivative of a stable law against Lebesgue measure is `stablePDF`. At
scale zero the law is a Dirac mass or zero, so both sides vanish almost everywhere. -/
theorem rnDeriv_stableMeasure (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    (stableMeasure α β s m).rnDeriv volume =ᵐ[volume] stablePDF α β s m := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [stablePDF_zero_scale]
    exact (mutuallySingular_stableMeasure_zero_scale α β m).rnDeriv_ae_eq_zero
  · rw [stableMeasure_eq_withDensity α β hs]
    exact Measure.rnDeriv_withDensity volume (measurable_stablePDF α β s m)

/-- The density of a random variable with a stable law is `stablePDF`. At scale zero the law is
singular, so both sides vanish almost everywhere. -/
theorem pdf_eq_stablePDF_of_hasLaw_stableMeasure (hX : HasLaw X (stableMeasure α β s m) P) :
    pdf X P volume =ᵐ[volume] stablePDF α β s m := by
  rw [pdf_def, hX.map_eq]
  exact rnDeriv_stableMeasure α β s m

end TauCeti.Probability
