/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Gaussian.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Inequalities
import TauCeti.Analysis.SpecialFunctions.Erf.Series
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.Cdf.Density

/-!
# The cumulative distribution function of a real Gaussian law

This file computes `ProbabilityTheory.cdf (gaussianReal m v)` in closed form.  For a nonzero
variance the answer is `(1 + erf ((x - m) / √(2 * v))) / 2`, and at the singular boundary
`v = 0` the law is a Dirac mass, with the step-function cdf.

The computation goes through the interval integral of `gaussianPDFReal`, which is an affine
change of variables away from the integral defining `TauCeti.Real.erf`; the improper integral
over `Set.Iic x` is then the limit of those interval integrals, using
`TauCeti.Real.tendsto_erf_atBot` for the contribution at `-∞`.

## Main declarations

* `TauCeti.Probability.intervalIntegral_gaussianPDFReal` — the Gaussian density integrates to a
  difference of
  error-function values.
* `TauCeti.Probability.integral_Iic_gaussianPDFReal` — the same over a left half-line.
* `TauCeti.Probability.cdf_gaussianReal_eq` — the closed-form cdf for a nonzero variance.
* `TauCeti.Probability.cdf_gaussianReal_zero_one` — the standard Gaussian cdf.
* `TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one` — standardization `Φ ((x - m) / √v)`.
* `TauCeti.Probability.cdf_gaussianReal_zero` — the cdf at the singular boundary `v = 0`.
* `TauCeti.Probability.cdf_gaussianReal_zero_one_neg` — the symmetry `Φ (-x) = 1 - Φ x` of the
  standard Gaussian cdf.
* `TauCeti.Probability.one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div` — reflection of the
  upper-tail ratio as `Φ(-x) / φ(-x)`.
* `TauCeti.Probability.gaussianReal_preimage_Ioo_pos`,
  `TauCeti.Probability.measureReal_gaussianReal_preimage_Iic_lt`,
  `TauCeti.Probability.measureReal_gaussianReal_pos` — for a nonzero variance every
  nondegenerate interval with extended bounds has positive mass.
* `TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one` — the mass of an interval with
  finite bounds as a difference of standard Gaussian cdf values.
* `TauCeti.Probability.cdf_gaussianReal_self` — for a nonzero variance the cdf equals `1 / 2` at
  the mean.
* `TauCeti.Probability.cdf_gaussianReal_pos`, `TauCeti.Probability.cdf_gaussianReal_lt_one` — for
  a nonzero variance the cdf takes values strictly between `0` and `1`.
* `TauCeti.Probability.strictMono_cdf_gaussianReal` — for a nonzero variance the cdf is strictly
  increasing.
* `TauCeti.Probability.two_mul_cdf_gaussianReal_sub_one_mem_Ioo` — for a nonzero variance the
  mass of an interval centered at the mean lies strictly between `0` and `1`.
* `TauCeti.Probability.cdf_gaussianReal_sub_eq_intervalIntegral` — for a nonzero variance the
  increment of the cdf over `a..b` is the integral of the Gaussian density.
* `TauCeti.Probability.hasDerivAt_cdf_gaussianReal` — the cdf has the Gaussian density as its
  derivative.
* `TauCeti.Probability.lipschitzWith_cdf_gaussianReal` — the cdf is `(√(2 π v))⁻¹`-Lipschitz.
* `IsCompact.exists_two_sub_two_mul_cdf_lt_cdf_sub` — for `δ > 0`, uniformly over a compact
  set of levels `c`, the standard Gaussian mass outside a large interval `[-M, M]` is smaller than
  the increments of `Φ` over `[c, c + δ]` and `[c - δ, c]`.
* `TauCeti.Probability.hasDerivAt_measureReal_gaussianReal_preimage_Iic`,
  `TauCeti.Probability.hasDerivAt_measureReal_gaussianReal` — as a function of the mean, the mass
  up to an extended bound, and the mass of an interval with extended bounds, have the Gaussian
  densities at the bounds (`TauCeti.Probability.gaussianPDFRealEReal`) as derivative.
* `TauCeti.Probability.measureReal_Ioi_gaussianReal` — the upper tail, in terms of
  `TauCeti.Real.erfc`.
* `TauCeti.Probability.one_sub_cdf_gaussianReal_eq_erfc` — the standard Gaussian upper tail
  `1 − Φ(r) = erfc (r/√2)/2`, the `erfc` counterpart of `cdf_gaussianReal_zero_one`.
* `TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf` and
  `TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf` — the open and closed upper tails in
  terms of the standard Gaussian cdf, and
  `TauCeti.Probability.measureReal_Ici_gaussianReal_eq_one_sub_cdf`, the closed upper tail as
  `1 − Φ((x − m)/√v)`, together with closed-ray positivity
  `TauCeti.Probability.gaussianReal_Iic_pos` and `TauCeti.Probability.gaussianReal_Ici_pos`.
* `TauCeti.Probability.mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal` — a lower bound
  for the upper tail to the right of the mean, by the density at a later point.
* `TauCeti.Probability.gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi` — the corresponding
  lower bound for the upper tail of the absolute value of a standard Gaussian.
* `TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le` — the two-sided tail bound
  `P(|X - m| ≥ t) ≤ exp (-t² / (2v))`, without the factor `2` of the sub-Gaussian bound.
* `TauCeti.Probability.one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div` — Mills' ratio bound
  `1 − Φ(r) < φ(r)/r` for `r > 0`, where `Φ = cdf (gaussianReal 0 1)` and
  `φ = gaussianPDFReal 0 1`.
* `TauCeti.Probability.mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf` — the lower Mills
  ratio bound `r φ(r) ≤ (1 + r²)(1 − Φ(r))`.
* `TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two` and
  `TauCeti.Probability.one_sub_cdf_gaussianReal_lt_exp_div_two` — the bound
  `1 − Φ(r) ≤ e^{−r²/2}/2` for `r ≥ 0`, strict for `r > 0`; at `r = 0` both sides are `1/2`.
* `TauCeti.Probability.gaussianPDFReal_div_two_mul_le_one_sub_cdf` — the tail lower bound
  `φ(r)/(2r) ≤ 1 − Φ(r)` for `r ≥ 1`.
* `TauCeti.Probability.one_sub_cdf_abs_div_gaussianPDFReal_le` and
  `TauCeti.Probability.abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le` — the Gaussian tail ratio
  satisfies `(1 − Φ(|w|))/φ(w) ≤ √(π/2)` and `|w| (1 − Φ(|w|))/φ(w) ≤ 1`.
* `TauCeti.Probability.hasDerivAt_cdf_div_gaussianPDFReal`,
  `TauCeti.Probability.one_add_mul_cdf_div_gaussianPDFReal_nonneg` and
  `TauCeti.Probability.monotone_cdf_div_gaussianPDFReal` — the ratio `Φ/φ` has derivative
  `1 + w Φ(w)/φ(w) ≥ 0`, so it is monotone.
* `TauCeti.Probability.one_lt_cdf_add_gaussianPDFReal_div`,
  `TauCeti.Probability.hasDerivAt_cdf_add_gaussianPDFReal_div`,
  `TauCeti.Probability.strictAntiOn_cdf_add_gaussianPDFReal_div`,
  `TauCeti.Probability.tendsto_cdf_add_gaussianPDFReal_div_atTop`,
  `TauCeti.Probability.tendsto_mul_cdf_add_gaussianPDFReal_div_nhdsNE_zero`,
  `TauCeti.Probability.tendsto_cdf_add_gaussianPDFReal_div_nhdsGT_zero`,
  `TauCeti.Probability.bijOn_cdf_add_gaussianPDFReal_div` and
  `TauCeti.Probability.existsUnique_cdf_add_gaussianPDFReal_div_eq` — on `(0, ∞)`,
  `s ↦ Φ(s) + φ(s)/s` has derivative `-φ(s)/s² < 0` and decreases strictly from `+∞` at `0⁺` to
  `1` at `+∞`, mapping `(0, ∞)` bijectively onto `(1, ∞)`.
* `TauCeti.Probability.cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four` — the bound
  `Φ(z) (1 − Φ(z)) ≤ e^{−z²/2}/4`, with equality at `z = 0`.
* `TauCeti.Probability.mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half` and
  `TauCeti.Probability.cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one` — for
  `0 ≤ r` with `r² ≤ 6`, the partial sums of the alternating series
  `Φ(r) − 1/2 = (r / √(2π)) ∑ₙ (-1)ⁿ (r²/2)ⁿ / (n! (2n + 1))` with an even or odd number of terms
  bound `Φ(r) − 1/2` from below or above.
* `TauCeti.Probability.sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub` and
  `TauCeti.Probability.cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal` — the mean-value bounds
  `(b − a) φ_{m,v}(b) ≤ Φ_{m,v}(b) − Φ_{m,v}(a) ≤ (b − a) φ_{m,v}(a)` for `m ≤ a ≤ b`, where the
  density decreases.
* `TauCeti.Probability.sum_sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub` and
  `TauCeti.Probability.cdf_gaussianReal_sub_le_sum_sub_mul_gaussianPDFReal` — the same bounds
  summed over a grid `m ≤ a₀ ≤ ⋯ ≤ aₙ`, as lower and upper Riemann sums of the density.
* `TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal` — the random-variable corollary.

## References

* A. Cianchi, N. Fusco, F. Maggi and A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  Amer. J. Math. 133 (2011), 131–186, Lemma 3.4, inequality (3.2).
* M. Ledoux, *Concentration of measure and logarithmic Sobolev inequalities*, Séminaire de
  Probabilités XXXIII, Lecture Notes in Math. 1709, Springer, 1999, inequality (1.6), the bound
  `1 − Φ(r) ≤ e^{−r²/2}`.
* NIST Digital Library of Mathematical Functions, §7.8.
* The upper bound `Φ(b) ≤ Φ(a) + (b − a) φ(a)` for the standard Gaussian, and its summation over a
  grid, also appear in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Certificates/Smoothing/PhiBounds.lean`, `stdNormalCDF_panel`, BSD-3 licensed).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace TauCeti.Probability

/-- On an interval, the Gaussian density integrates to the difference of two error-function
values. Both sides vanish at zero variance; otherwise the affine change of variables
`t ↦ (t - m) / √(2 * v)` turns the integral into the one defining `TauCeti.Real.erf`. -/
theorem intervalIntegral_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (a b : ℝ) :
    (∫ t in a..b, gaussianPDFReal m v t) =
      (Real.erf ((b - m) / √(2 * (v : ℝ))) - Real.erf ((a - m) / √(2 * (v : ℝ)))) / 2 := by
  by_cases hv : v = 0
  · subst v
    simp
  set c : ℝ := √(2 * (v : ℝ)) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * (v : ℝ) := Real.sq_sqrt (by positivity)
  -- Rewrite the density as a scalar multiple of the standard Gaussian kernel.
  have hdens : ∀ t : ℝ,
      gaussianPDFReal m v t = (√(2 * π * (v : ℝ)))⁻¹ * rexp (-((t - m) / c) ^ 2) := fun t => by
    rw [gaussianPDFReal, div_pow, hc2, neg_div]
  simp only [hdens]
  rw [intervalIntegral.integral_const_mul]
  -- Change variables.
  have h1 : (∫ t in a..b, rexp (-((t - m) / c) ^ 2)) =
      ∫ y in (a - m)..(b - m), rexp (-(y / c) ^ 2) :=
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => rexp (-(y / c) ^ 2)) m
  have h2 : (∫ y in (a - m)..(b - m), rexp (-(y / c) ^ 2)) =
      c • ∫ s in ((a - m) / c)..((b - m) / c), rexp (-s ^ 2) :=
    intervalIntegral.integral_comp_div (f := fun s : ℝ => rexp (-s ^ 2)) hc.ne'
  have h3 : (∫ s in ((a - m) / c)..((b - m) / c), rexp (-s ^ 2)) =
      (∫ s in (0 : ℝ)..((b - m) / c), rexp (-s ^ 2)) -
        ∫ s in (0 : ℝ)..((a - m) / c), rexp (-s ^ 2) :=
    (intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun s : ℝ => rexp (-s ^ 2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => rexp (-s ^ 2)).intervalIntegrable _ _)).symm
  have herf : ∀ z : ℝ, (∫ s in (0 : ℝ)..z, rexp (-s ^ 2)) = √π / 2 * Real.erf z := fun z => by
    rw [Real.erf_def]; field_simp
  -- The remaining constant is `1 / 2`.
  have hcs : c * √π = √(2 * π * (v : ℝ)) := by
    rw [hcdef, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [h1, h2, h3, herf, herf, smul_eq_mul]
  rw [eq_div_iff (two_ne_zero), ← hcs]
  field_simp

/-- Over a left half-line, the Gaussian density integrates to
`(1 + erf ((x - m) / √(2 * v))) / 2`. -/
theorem integral_Iic_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (∫ t in Iic x, gaussianPDFReal m v t) = (1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2 := by
  have hc : 0 < √(2 * (v : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
    (f := gaussianPDFReal m v) x (integrable_gaussianPDFReal m v).integrableOn
    (a := id) tendsto_id
  have hy : Tendsto (fun y : ℝ => (y - m) / √(2 * (v : ℝ))) atBot atBot :=
    Tendsto.atBot_div_const hc <| by
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_right (f := fun y : ℝ => y) (l := atBot) (-m) tendsto_id
  have hlim' : Tendsto (fun y : ℝ => ∫ t in y..x, gaussianPDFReal m v t) atBot
      (𝓝 ((1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2)) := by
    have h := ((tendsto_const_nhds (x := Real.erf ((x - m) / √(2 * (v : ℝ)))) (f := atBot)).sub
      (Real.tendsto_erf_atBot.comp hy)).div_const 2
    convert h.congr fun y => (intervalIntegral_gaussianPDFReal m (v := v) y x).symm using 2
    ring
  exact tendsto_nhds_unique hlim hlim'

/-- The cumulative distribution function of a Gaussian law with nonzero variance. -/
theorem cdf_gaussianReal_eq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = (1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2 := by
  rw [cdf_eq_real, measureReal_gaussianReal_eq_setIntegral m hv]
  exact integral_Iic_gaussianPDFReal m hv x

/-- The cumulative distribution function of the standard Gaussian law. -/
theorem cdf_gaussianReal_zero_one (x : ℝ) :
    cdf (gaussianReal 0 1) x = (1 + Real.erf (x / √2)) / 2 := by
  simpa using cdf_gaussianReal_eq 0 one_ne_zero x

/-- A Gaussian cumulative distribution function of nonzero variance is the standard one at the
standardized argument: `P(X ≤ x) = Φ ((x - m) / √v)` for `X ∼ N(m, v)`. -/
theorem cdf_gaussianReal_eq_cdf_zero_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = cdf (gaussianReal 0 1) ((x - m) / √(v : ℝ)) := by
  rw [cdf_gaussianReal_eq m hv, cdf_gaussianReal_zero_one, div_div, Real.sqrt_mul zero_le_two,
    mul_comm √2]

/-- At positive variance, the open interval with extended bounds `l < r` has positive Gaussian
mass. -/
theorem gaussianReal_preimage_Ioo_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal}
    (hlr : l < r) : 0 < gaussianReal m v (Real.toEReal ⁻¹' Ioo l r) := by
  have := (gaussianReal_absolutelyContinuous' m hv).isOpenPosMeasure
  obtain ⟨x, hlx, hxr⟩ := EReal.lt_iff_exists_real_btwn.1 hlr
  exact (isOpen_Ioo.preimage continuous_coe_real_ereal).measure_pos _ ⟨x, hlx, hxr⟩

/-- At positive variance, the Gaussian mass up to an extended bound is strictly increasing in
the bound. -/
theorem measureReal_gaussianReal_preimage_Iic_lt {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal}
    (hlr : l < r) :
    (gaussianReal m v).real (Real.toEReal ⁻¹' Iic l) <
      (gaussianReal m v).real (Real.toEReal ⁻¹' Iic r) := by
  have hpos : 0 < (gaussianReal m v).real (Real.toEReal ⁻¹' Ioo l r) :=
    ENNReal.toReal_pos (gaussianReal_preimage_Ioo_pos m hv hlr).ne' (measure_ne_top _ _)
  have hle : (gaussianReal m v).real (Real.toEReal ⁻¹' Ioo l r) ≤
      (gaussianReal m v).real (Real.toEReal ⁻¹' Iic r \ Real.toEReal ⁻¹' Iic l) := by
    rw [← preimage_sdiff, Iic_sdiff_Iic]
    exact measureReal_mono (preimage_mono Ioo_subset_Ioc_self)
  rw [measureReal_sdiff (preimage_mono (Iic_subset_Iic.2 hlr.le))
    (measurableSet_Iic.preimage measurable_coe_real_ereal)] at hle
  linarith

/-- At the singular boundary `v = 0` the Gaussian law is a Dirac mass, and its cumulative
distribution function is the corresponding step function. -/
theorem cdf_gaussianReal_zero (m x : ℝ) :
    cdf (gaussianReal m 0) x = if m ≤ x then 1 else 0 := by
  rw [gaussianReal_zero_var, cdf_eq_real, measureReal_def, Measure.dirac_apply]
  by_cases h : m ≤ x <;> simp [h]

/-- The standard Gaussian cumulative distribution function is symmetric about zero:
`Φ (-x) = 1 - Φ x`. -/
theorem cdf_gaussianReal_zero_one_neg (x : ℝ) :
    cdf (gaussianReal 0 1) (-x) = 1 - cdf (gaussianReal 0 1) x := by
  rw [cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one, neg_div, Real.erf_neg]
  ring

/-- The standard Gaussian upper-tail ratio is the reflection of the cdf-to-density ratio. -/
theorem one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div (x : ℝ) :
    (1 - cdf (gaussianReal 0 1) x) / gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) (-x) / gaussianPDFReal 0 1 (-x) := by
  rw [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_neg]

/-- A Gaussian law with nonzero variance has its mean as median: its cumulative distribution
function takes the value `1 / 2` at the mean. -/
@[simp]
theorem cdf_gaussianReal_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (gaussianReal m v) m = 1 / 2 := by
  simp [cdf_gaussianReal_eq m hv, Real.erf_zero]

/-- The cumulative distribution function of a Gaussian law with nonzero variance is positive. -/
theorem cdf_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < cdf (gaussianReal m v) x := by
  rw [cdf_gaussianReal_eq m hv]
  linarith [Real.neg_one_lt_erf ((x - m) / √(2 * (v : ℝ)))]

/-- The cumulative distribution function of a Gaussian law with nonzero variance is less than
one. -/
theorem cdf_gaussianReal_lt_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x < 1 := by
  rw [cdf_gaussianReal_eq m hv]
  linarith [Real.erf_lt_one ((x - m) / √(2 * (v : ℝ)))]

/-- The cumulative distribution function of a Gaussian law with nonzero variance is strictly
increasing. -/
theorem strictMono_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal m v)) :=
  strictMono_cdf_of_eq_withDensity (by rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def])
    (measurable_gaussianPDFReal m v).aemeasurable fun t ↦ gaussianPDFReal_pos m v t hv

/-- To the right of the mean, twice a Gaussian cdf of nonzero variance minus one lies strictly
between `0` and `1`. This is the mass of the interval centered at the mean with right endpoint
`x`. -/
theorem two_mul_cdf_gaussianReal_sub_one_mem_Ioo {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ}
    (hx : m < x) : 2 * cdf (gaussianReal m v) x - 1 ∈ Ioo (0 : ℝ) 1 := by
  have h := strictMono_cdf_gaussianReal m hv hx
  rw [cdf_gaussianReal_self m hv] at h
  constructor <;> linarith [cdf_gaussianReal_lt_one m hv x]

/-- The increment of a Gaussian cdf of nonzero variance over `a..b` is the integral of the
Gaussian density over `a..b`, for endpoints in either order. -/
theorem cdf_gaussianReal_sub_eq_intervalIntegral (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    cdf (gaussianReal m v) b - cdf (gaussianReal m v) a = ∫ t in a..b, gaussianPDFReal m v t :=
  cdf_sub_cdf_eq_integral_of_eq_withDensity
    (by rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def])
    (measurable_gaussianPDFReal m v).aemeasurable
    (ae_of_all _ (gaussianPDFReal_nonneg m v)) a b

/-- The cumulative distribution function of a Gaussian law with nonzero variance has the Gaussian
density as its derivative. -/
theorem hasDerivAt_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (cdf (gaussianReal m v)) (gaussianPDFReal m v x) x :=
  hasDerivAt_cdf_of_eq_withDensity (by rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def])
    (measurable_gaussianPDFReal m v).aemeasurable (ae_of_all _ (gaussianPDFReal_nonneg m v))
    (by rw [gaussianPDFReal_def]; fun_prop)

/-- For a nonzero variance `v`, the cumulative distribution function of `N(m, v)` is
`(√(2 π v))⁻¹`-Lipschitz, the constant being the maximum of the density. -/
theorem lipschitzWith_cdf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    LipschitzWith (√(2 * π * v))⁻¹.toNNReal (cdf (gaussianReal m v)) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hasDerivAt_cdf_gaussianReal m hv x)
    |>.differentiableAt) fun x => ?_
  rw [(hasDerivAt_cdf_gaussianReal m hv x).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (gaussianPDFReal_nonneg m v x), Real.coe_toNNReal _ (by positivity)]
  exact gaussianPDFReal_le m v x

/-- For `δ > 0` and a compact set `K`, a single `M ≥ 0` makes the standard Gaussian mass
`2 - 2 * Φ M` outside `[-M, M]` smaller than every increment `Φ (c + δ) - Φ c` and
`Φ c - Φ (c - δ)` with `c ∈ K`, where `Φ = cdf (gaussianReal 0 1)`. -/
theorem _root_.IsCompact.exists_two_sub_two_mul_cdf_lt_cdf_sub {K : Set ℝ} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, 0 ≤ M ∧ ∀ c ∈ K,
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) (c + δ) - cdf (gaussianReal 0 1) c ∧
      2 - 2 * cdf (gaussianReal 0 1) M <
        cdf (gaussianReal 0 1) c - cdf (gaussianReal 0 1) (c - δ) := by
  set Φ := cdf (gaussianReal 0 1)
  have hΦm : StrictMono Φ := strictMono_cdf_gaussianReal 0 one_ne_zero
  have hΦc : Continuous Φ := (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous
  obtain ⟨a, ha, hga⟩ := hK.exists_forall_le' (a := 0)
    (f := fun c ↦ min (Φ (c + δ) - Φ c) (Φ c - Φ (c - δ))) (by fun_prop)
    fun c _ ↦ lt_min (sub_pos.2 (hΦm (by linarith))) (sub_pos.2 (hΦm (by linarith)))
  obtain ⟨M, hM, hM0⟩ : ∃ M, 1 - a / 2 < Φ M ∧ 0 ≤ M :=
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds (by linarith))).and
      (eventually_ge_atTop 0)).exists
  refine ⟨M, hM0, fun c hc ↦ ?_⟩
  have hgc := hga c hc
  exact ⟨by linarith [min_le_left (Φ (c + δ) - Φ c) (Φ c - Φ (c - δ))],
    by linarith [min_le_right (Φ (c + δ) - Φ c) (Φ c - Φ (c - δ))]⟩

/-- At positive variance, every set containing the open interval with extended bounds `l < r` has
positive Gaussian mass. -/
theorem measureReal_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal} {s : Set ℝ}
    (hlr : l < r) (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) : 0 < (gaussianReal m v).real s :=
  ENNReal.toReal_pos ((gaussianReal_preimage_Ioo_pos m hv hlr).trans_le (measure_mono hs₁)).ne'
    (measure_ne_top _ _)

/-- At positive variance, the Gaussian mass of a set between the open and the closed interval
with finite bounds `l ≤ r` is a difference of standard Gaussian cdf values. -/
theorem measureReal_gaussianReal_eq_cdf_zero_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {l r : ℝ}
    {s : Set ℝ} (hlr : l ≤ r) (hs₁ : Ioo l r ⊆ s) (hs₂ : s ⊆ Icc l r) :
    (gaussianReal m v).real s = cdf (gaussianReal 0 1) ((r - m) / √(v : ℝ)) -
      cdf (gaussianReal 0 1) ((l - m) / √(v : ℝ)) := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  rw [Measure.measureReal_eq_sub_of_preimage_Ioo_subset (l := l) (r := r)
      (EReal.coe_le_coe_iff.2 hlr)
      (by rwa [EReal.preimage_coe_Ioo]) (by rwa [EReal.preimage_coe_Icc])]
  simp only [EReal.preimage_coe_Iic, ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m hv]

/-- At positive variance, the Gaussian mass up to an extended bound `e`, as a function of the
mean, has derivative minus the Gaussian density at `e`. -/
theorem hasDerivAt_measureReal_gaussianReal_preimage_Iic {v : ℝ≥0} (hv : v ≠ 0) (e : EReal)
    (μ : ℝ) :
    HasDerivAt (fun μ => (gaussianReal μ v).real (Real.toEReal ⁻¹' Iic e))
      (-gaussianPDFRealEReal μ v e) μ := by
  induction e with
  | bot =>
    have h : Real.toEReal ⁻¹' Iic ⊥ = ∅ := by
      ext x
      simp
    simp only [h, measureReal_empty, gaussianPDFRealEReal_bot, neg_zero]
    exact hasDerivAt_const μ 0
  | top => simpa using hasDerivAt_const μ (1 : ℝ)
  | coe x =>
    have hcdf : (fun μ => (gaussianReal μ v).real (Real.toEReal ⁻¹' Iic (x : EReal))) =
        fun μ => cdf (gaussianReal 0 v) (x - μ) := by
      funext μ
      rw [EReal.preimage_coe_Iic, ← cdf_eq_real, cdf_gaussianReal_eq μ hv,
        cdf_gaussianReal_eq 0 hv, sub_zero]
    rw [hcdf, gaussianPDFRealEReal_coe, ← zero_add μ, ← gaussianPDFReal_sub, zero_add]
    simpa [Function.comp_def] using (hasDerivAt_cdf_gaussianReal 0 hv (x - μ)).comp μ
      ((hasDerivAt_id' μ).const_sub x)

/-- At positive variance, the Gaussian mass of a set between the open and the closed interval with
extended bounds `l ≤ r`, as a function of the mean, has derivative the difference of the Gaussian
densities at the two bounds. -/
theorem hasDerivAt_measureReal_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) {l r : EReal} {s : Set ℝ}
    (hlr : l ≤ r) (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r)
    (μ : ℝ) :
    HasDerivAt (fun μ => (gaussianReal μ v).real s)
      (gaussianPDFRealEReal μ v l - gaussianPDFRealEReal μ v r) μ := by
  have hmass (μ : ℝ) := by
    have := nullSingletonClass_gaussianReal (μ := μ) hv
    exact Measure.measureReal_eq_sub_of_preimage_Ioo_subset (μ := gaussianReal μ v) hlr hs₁
      hs₂
  simp_rw [hmass]
  convert (hasDerivAt_measureReal_gaussianReal_preimage_Iic hv r μ).sub
    (hasDerivAt_measureReal_gaussianReal_preimage_Iic hv l μ) using 1
  ring

/-- The upper tail of a Gaussian law with nonzero variance is half the complementary error
function. -/
theorem measureReal_Ioi_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ioi x) = Real.erfc ((x - m) / √(2 * (v : ℝ))) / 2 := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_gaussianReal_eq m hv x, Real.erfc_def]
  ring

/-- The upper tail of a Gaussian law with nonzero variance is a value of the standard Gaussian
cumulative distribution function: `P(X > x) = Φ ((m - x) / √v)` for `X ∼ N(m, v)`. -/
theorem measureReal_Ioi_gaussianReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ioi x) = cdf (gaussianReal 0 1) ((m - x) / √(v : ℝ)) := by
  have harg : (m - x) / √(v : ℝ) / √2 = -((x - m) / √(2 * (v : ℝ))) := by
    rw [Real.sqrt_mul zero_le_two, div_div, mul_comm, ← neg_div, neg_sub]
  rw [measureReal_Ioi_gaussianReal m hv x, cdf_gaussianReal_zero_one, harg, Real.erf_neg,
    Real.erfc_def]
  ring

/-- At positive variance, the closed upper tail `Ici x` of `gaussianReal m v` equals
`Φ ((m - x) / √v)` where `Φ = cdf (gaussianReal 0 1)`. -/
theorem measureReal_Ici_gaussianReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ici x) = cdf (gaussianReal 0 1) ((m - x) / √(v : ℝ)) := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal m v) (a := x)),
    measureReal_Ioi_gaussianReal_eq_cdf m hv x]

/-- At positive variance, the closed upper tail `Ici x` of `gaussianReal m v` is a standard
Gaussian upper tail: `P(X ≥ x) = 1 - Φ ((x - m) / √v)` for `X ∼ N(m, v)`. -/
theorem measureReal_Ici_gaussianReal_eq_one_sub_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal m v).real (Ici x) = 1 - cdf (gaussianReal 0 1) ((x - m) / √(v : ℝ)) := by
  rw [measureReal_Ici_gaussianReal_eq_cdf m hv, ← neg_sub, neg_div, cdf_gaussianReal_zero_one_neg]

/-- At positive variance, every closed lower ray `Iic x` has positive Gaussian measure. -/
theorem gaussianReal_Iic_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < gaussianReal m v (Iic x) := by
  have hpre : Real.toEReal ⁻¹' Ioo ⊥ (x : EReal) ⊆ Iic x := fun y hy ↦
    (EReal.coe_lt_coe_iff.1 hy.2).le
  exact (gaussianReal_preimage_Ioo_pos m hv (EReal.bot_lt_coe x)).trans_le (measure_mono hpre)

/-- At positive variance, every closed upper ray `Ici x` has positive Gaussian measure. -/
theorem gaussianReal_Ici_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < gaussianReal m v (Ici x) := by
  have hpre : Real.toEReal ⁻¹' Ioo (x : EReal) ⊤ ⊆ Ici x := fun y hy ↦
    (EReal.coe_lt_coe_iff.1 hy.1).le
  exact (gaussianReal_preimage_Ioo_pos m hv (EReal.coe_lt_top x)).trans_le (measure_mono hpre)

/-- Over a right half-line, a Gaussian density of nonzero variance integrates to a value of the
standard Gaussian cumulative distribution function:
`∫ t in Ioi x, N(m, v)(t) = Φ ((m - x) / √v)`. -/
theorem integral_Ioi_gaussianPDFReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    ∫ t in Ioi x, gaussianPDFReal m v t = cdf (gaussianReal 0 1) ((m - x) / √(v : ℝ)) := by
  rw [← measureReal_Ioi_gaussianReal_eq_cdf m hv, measureReal_gaussianReal_eq_setIntegral m hv]

/-- A lower bound for the upper tail of a Gaussian law: beyond a point `s` to the right of the
mean, the interval `(s, s + t]` alone carries mass at least its length `t` times the density at
its right end (for `t < 0` the left side is nonpositive and the bound is trivial). -/
theorem mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal {m s t : ℝ} (v : ℝ≥0)
    (hs : m ≤ s) : t * gaussianPDFReal m v (s + t) ≤ (gaussianReal m v).real (Ioi s) := by
  rcases lt_or_ge t 0 with ht | ht
  · exact (mul_nonpos_of_nonpos_of_nonneg ht.le (gaussianPDFReal_nonneg m v _)).trans
      measureReal_nonneg
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianPDFReal_zero_var, Pi.zero_apply, mul_zero]
    exact measureReal_nonneg
  have hst : s ≤ s + t := le_add_of_nonneg_right ht
  calc t * gaussianPDFReal m v (s + t)
      = gaussianPDFReal m v (s + t) * volume.real (Ioc s (s + t)) := by
        rw [Real.volume_real_Ioc_of_le hst, add_sub_cancel_left, mul_comm]
    _ ≤ ∫ x in Ioc s (s + t), gaussianPDFReal m v x :=
        setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne
          (fun x hx => antitoneOn_gaussianPDFReal m v (hs.trans hx.1.le) (hs.trans hst) hx.2)
          (integrable_gaussianPDFReal m v).integrableOn
    _ = (gaussianReal m v).real (Ioc s (s + t)) := by
        rw [measureReal_gaussianReal_eq_setIntegral m hv]
    _ ≤ (gaussianReal m v).real (Ioi s) := measureReal_mono Ioc_subset_Ioi_self

/-- The absolute value of a standard Gaussian exceeds `s ≥ 0` with probability at least the
standard Gaussian density at `s + 1`. -/
theorem gaussianPDFReal_add_one_le_measureReal_map_abs_Ioi {s : ℝ} (hs : 0 ≤ s) :
    gaussianPDFReal 0 1 (s + 1) ≤ ((gaussianReal 0 1).map fun x => |x|).real (Ioi s) := by
  have h := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal (m := 0) 1 hs (t := 1)
  rw [one_mul] at h
  rw [map_measureReal_apply continuous_abs.measurable measurableSet_Ioi]
  exact h.trans (measureReal_mono fun x (hx : s < x) => hx.trans_le (le_abs_self x))

/-- **Two-sided Gaussian tail bound.** For `t ≥ 0`, `gaussianReal m v` gives mass at most
`exp (-t² / (2v))` to `{x | t ≤ |x - m|}`. The two tails are each `erfc (t / √(2v)) / 2`, and
`erfc y ≤ exp (-y²)` for `y ≥ 0`, so unlike the sub-Gaussian bound there is no factor `2`. -/
theorem measureReal_gaussianReal_abs_sub_ge_le (m : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal m v).real {x | t ≤ |x - m|} ≤ Real.exp (-t ^ 2 / (2 * v)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · have : m ∉ {x | t ≤ |x - m|} := by simpa using ht
    rw [gaussianReal_zero_var, measureReal_def, Measure.dirac_apply, Set.indicator_of_notMem this]
    positivity
  have := nullSingletonClass_gaussianReal (μ := m) hv
  -- The tails `{t ≤ x - m}` and `{t ≤ -(x - m)}` of `|x - m|` are `Ici (m + t)` and `Iic (m - t)`.
  have hup_eq : {x : ℝ | t ≤ x - m} = Ici (m + t) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici]
    constructor <;> intro h <;> linarith
  have hlow_eq : {x : ℝ | t ≤ -(x - m)} = Iic (m - t) := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic]
    constructor <;> intro h <;> linarith
  have hup : (gaussianReal m v).real (Ici (m + t)) = Real.erfc (t / √(2 * (v : ℝ))) / 2 := by
    rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal m v)),
      measureReal_Ioi_gaussianReal m hv, add_sub_cancel_left]
  -- By symmetry about the mean, both tails are `Φ (-t / √v)`.
  have hlow : (gaussianReal m v).real (Iic (m - t)) = (gaussianReal m v).real (Ici (m + t)) := by
    rw [← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one m hv,
      measureReal_Ici_gaussianReal_eq_cdf m hv, sub_sub_cancel_left, sub_add_cancel_left]
  calc (gaussianReal m v).real {x | t ≤ |x - m|}
      ≤ (gaussianReal m v).real {x | t ≤ x - m} + (gaussianReal m v).real {x | t ≤ -(x - m)} :=
        TauCeti.measureReal_le_abs_le_add
    _ = Real.erfc (t / √(2 * (v : ℝ))) := by
      rw [hup_eq, hlow_eq, hlow, hup]
      ring
    _ ≤ Real.exp (-t ^ 2 / (2 * v)) := by
      refine (Real.erfc_le_exp_neg_sq (by positivity)).trans_eq ?_
      rw [div_pow, Real.sq_sqrt (by positivity), neg_div]

/-- The upper tail of the standard Gaussian law is half the complementary error function at
`r/√2`. -/
theorem one_sub_cdf_gaussianReal_eq_erfc (r : ℝ) :
    1 - cdf (gaussianReal 0 1) r = Real.erfc (r / √2) / 2 := by
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_Ioi_gaussianReal 0 one_ne_zero]
  norm_num

/-- **Mills' ratio bound** for the standard Gaussian law: for `r > 0`, the upper tail
`1 − Φ(r)` is strictly smaller than `φ(r)/r`. This is `TauCeti.Real.erfc_lt_exp_neg_sq_div` at
`r/√2`. -/
theorem one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div {r : ℝ} (hr : 0 < r) :
    1 - cdf (gaussianReal 0 1) r < gaussianPDFReal 0 1 r / r := by
  have h := Real.erfc_lt_exp_neg_sq_div (div_pos hr (by positivity : (0 : ℝ) < √2))
  rw [Real.div_sqrt_sq zero_le_two, ← neg_div] at h
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  simp only [one_sub_cdf_gaussianReal_eq_erfc, gaussianPDFReal_def, NNReal.coe_one, mul_one,
    sub_zero]
  rw [Real.sqrt_mul zero_le_two]
  calc Real.erfc (r / √2) / 2
      < Real.exp (-r ^ 2 / 2) / (√π * (r / √2)) / 2 := by gcongr
    _ = (√2 * √π)⁻¹ * Real.exp (-r ^ 2 / 2) / r := by
        field_simp
        linear_combination h2

/-- **The lower Mills ratio bound** for the standard Gaussian law: `r φ(r) ≤ (1 + r²)(1 − Φ(r))`
for every `r`, that is, `1 − Φ(r) ≥ r φ(r) / (1 + r²)`. For `r > 0` this is the first two
inequalities of DLMF 7.8.5 at `r/√2`; for `r ≤ 0` the left side is nonpositive. -/
theorem mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf (r : ℝ) :
    r * gaussianPDFReal 0 1 r ≤ (1 + r ^ 2) * (1 - cdf (gaussianReal 0 1) r) := by
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (gaussianPDFReal_nonneg 0 1 r)).trans
      (mul_nonneg (by positivity) (sub_nonneg.2 (cdf_le_one _ _)))
  -- DLMF 7.8.5 at `x = r/√2` gives `x²/(2x² + 1) ≤ x (√π/2) e^{x²} erfc x`.
  have hx : 0 < r / √2 := by positivity
  have h := (Real.mul_millsRatio_bounds hx.le).1.trans (Real.mul_millsRatio_bounds hx.le).2.1
  have hsq : (r / √2) ^ 2 = r ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  rw [div_le_iff₀ (by positivity), hsq] at h
  have hx2 : 2 * (r / √2) = r * √2 := by rw [mul_div_left_comm, Real.div_sqrt]
  have he : Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  -- Multiplying by `4 e^{-r²/2} > 0` and cancelling `r > 0` clears the exponentials.
  have hA : 2 * r * Real.exp (-r ^ 2 / 2) ≤ √2 * √π * Real.erfc (r / √2) * (1 + r ^ 2) := by
    refine le_of_mul_le_mul_left ?_ hr
    linear_combination (4 * Real.exp (-r ^ 2 / 2)) * h +
      (r * √2 * √π * Real.erfc (r / √2) * (1 + r ^ 2)) * he +
      (√π * Real.erfc (r / √2) * (1 + r ^ 2) * Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2 / 2)) * hx2
  -- Dividing `hA` by `2 √2 √π > 0` gives the claim.
  rw [one_sub_cdf_gaussianReal_eq_erfc]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul zero_le_two, mul_left_comm r, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The standard Gaussian upper tail is at most half the Gaussian factor: for `r ≥ 0`,
`1 − Φ(r) ≤ e^{−r²/2}/2`, with equality at `r = 0`. This is `TauCeti.Real.erfc_le_exp_neg_sq` at
`r/√2`. -/
theorem one_sub_cdf_gaussianReal_le_exp_div_two {r : ℝ} (hr : 0 ≤ r) :
    1 - cdf (gaussianReal 0 1) r ≤ Real.exp (-r ^ 2 / 2) / 2 := by
  have h := Real.erfc_le_exp_neg_sq (div_nonneg hr (Real.sqrt_nonneg 2))
  rw [Real.div_sqrt_sq zero_le_two, ← neg_div] at h
  rw [one_sub_cdf_gaussianReal_eq_erfc]
  gcongr

/-- For `r > 0` the bound `1 − Φ(r) ≤ e^{−r²/2}/2` is strict. -/
theorem one_sub_cdf_gaussianReal_lt_exp_div_two {r : ℝ} (hr : 0 < r) :
    1 - cdf (gaussianReal 0 1) r < Real.exp (-r ^ 2 / 2) / 2 := by
  have h := Real.erfc_lt_exp_neg_sq (div_pos hr (by positivity : (0 : ℝ) < √2))
  rw [Real.div_sqrt_sq zero_le_two, ← neg_div] at h
  rw [one_sub_cdf_gaussianReal_eq_erfc]
  gcongr

/-- A lower bound for the standard Gaussian upper tail: for `r ≥ 1`, `φ(r) / (2r) ≤ 1 − Φ(r)`.
This is the lower Mills ratio bound together with `1 + r² ≤ 2r²`. -/
theorem gaussianPDFReal_div_two_mul_le_one_sub_cdf {r : ℝ} (hr : 1 ≤ r) :
    gaussianPDFReal 0 1 r / (2 * r) ≤ 1 - cdf (gaussianReal 0 1) r := by
  have hM := mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf r
  have hF : 0 ≤ 1 - cdf (gaussianReal 0 1) r := sub_nonneg.2 (cdf_le_one _ _)
  have hr0 : 0 < r := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (hM.trans ?_) hr0
  nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hr) hF]

/-- **Mills' ratio bound at the mode.** The standard Gaussian tail ratio satisfies
`(1 - Φ(|w|)) / φ(w) ≤ √(π/2)`, with equality at `w = 0`. -/
theorem one_sub_cdf_abs_div_gaussianPDFReal_le (w : ℝ) :
    (1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w ≤ √(π / 2) := by
  have h := one_sub_cdf_gaussianReal_le_exp_div_two (abs_nonneg w)
  rw [sq_abs, neg_div] at h
  rw [div_le_iff₀ (gaussianPDFReal_pos 0 1 w one_ne_zero), gaussianPDFReal_zero_one]
  -- `√(π/2) / √(2π) = 1/2`.
  have hc : √(π / 2) * (√(2 * π))⁻¹ = 1 / 2 := by
    have hsq : π / 2 * (2 * π)⁻¹ = (1 / 2) ^ 2 := by field_simp
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hsq]
    exact Real.sqrt_sq (by norm_num)
  calc 1 - cdf (gaussianReal 0 1) |w| ≤ exp (-(w ^ 2 / 2)) / 2 := h
    _ = √(π / 2) * ((√(2 * π))⁻¹ * exp (-(w ^ 2 / 2))) := by rw [← mul_assoc, hc]; ring

/-- **Mills' inequality.** The standard Gaussian tail ratio satisfies
`|w| (1 - Φ(|w|)) / φ(w) ≤ 1`. -/
theorem abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le (w : ℝ) :
    |w| * ((1 - cdf (gaussianReal 0 1) |w|) / gaussianPDFReal 0 1 w) ≤ 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h := one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div (abs_pos.2 hw)
  have hφ : gaussianPDFReal 0 1 |w| = gaussianPDFReal 0 1 w := by
    rcases abs_choice w with h' | h' <;> simp [h', gaussianPDFReal_zero_neg]
  rw [hφ, lt_div_iff₀ (abs_pos.2 hw)] at h
  rw [mul_div_assoc', div_le_one (gaussianPDFReal_pos 0 1 w one_ne_zero)]
  linarith

/-- The ratio `Φ/φ` of the standard Gaussian cdf and density has derivative `1 + w Φ(w)/φ(w)`. -/
theorem hasDerivAt_cdf_div_gaussianPDFReal (w : ℝ) :
    HasDerivAt (fun x => cdf (gaussianReal 0 1) x / gaussianPDFReal 0 1 x)
      (1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w)) w := by
  have hφ := gaussianPDFReal_pos 0 1 w one_ne_zero
  convert (hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).div
    (hasDerivAt_gaussianPDFReal 0 1 w) hφ.ne' using 1
  rw [sub_zero, NNReal.coe_one, div_one]
  field_simp
  ring

/-- **Mills' inequality on the left half-line.** For every `w`, `0 ≤ 1 + w Φ(w)/φ(w)`; for
`w < 0` this is `|w| Φ(w) ≤ φ(w)`. -/
theorem one_add_mul_cdf_div_gaussianPDFReal_nonneg (w : ℝ) :
    0 ≤ 1 + w * (cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w) := by
  rcases le_total 0 w with hw | hw
  · exact add_nonneg zero_le_one (mul_nonneg hw
      (div_nonneg (cdf_nonneg _ _) (gaussianPDFReal_nonneg 0 1 w)))
  · have h := abs_mul_one_sub_cdf_abs_div_gaussianPDFReal_le w
    rw [abs_of_nonpos hw, ← gaussianPDFReal_zero_neg 1 w,
      one_sub_cdf_div_gaussianPDFReal_eq_cdf_neg_div, neg_neg] at h
    linarith

/-- The ratio `Φ/φ` of the standard Gaussian cdf and density is monotone. -/
theorem monotone_cdf_div_gaussianPDFReal :
    Monotone fun w => cdf (gaussianReal 0 1) w / gaussianPDFReal 0 1 w :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_cdf_div_gaussianPDFReal
    one_add_mul_cdf_div_gaussianPDFReal_nonneg

/-- For `s > 0`, `1 < Φ(s) + φ(s)/s`: this is Mills' ratio bound `1 − Φ(s) < φ(s)/s` rearranged. -/
theorem one_lt_cdf_add_gaussianPDFReal_div {s : ℝ} (hs : 0 < s) :
    1 < cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s := by
  linarith [one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div hs]

/-- For `s ≠ 0`, `s ↦ Φ(s) + φ(s)/s` has derivative `-φ(s)/s²`. -/
theorem hasDerivAt_cdf_add_gaussianPDFReal_div {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun u => cdf (gaussianReal 0 1) u + gaussianPDFReal 0 1 u / u)
      (-(gaussianPDFReal 0 1 s / s ^ 2)) s := by
  refine ((hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).fun_add
    ((hasDerivAt_gaussianPDFReal 0 1 s).fun_div (hasDerivAt_id' s) hs)).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  field_simp
  ring

/-- The function `s ↦ Φ(s) + φ(s)/s` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_cdf_add_gaussianPDFReal_div :
    StrictAntiOn (fun s => cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hs => (hasDerivAt_cdf_add_gaussianPDFReal_div hs.ne').continuousAt.continuousWithinAt)
    fun s hs => ?_
  rw [interior_Ioi] at hs
  rw [(hasDerivAt_cdf_add_gaussianPDFReal_div hs.ne').deriv, neg_neg_iff_pos]
  exact div_pos (gaussianPDFReal_pos 0 1 s one_ne_zero) (pow_pos hs 2)

/-- As `s → +∞`, `Φ(s) + φ(s)/s` tends to `1`. -/
theorem tendsto_cdf_add_gaussianPDFReal_div_atTop :
    Tendsto (fun s => cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s) atTop (𝓝 1) := by
  have hφ := ((tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact).mul
    tendsto_inv_atTop_zero
  have h := (tendsto_cdf_atTop (gaussianReal 0 1)).add hφ
  rw [mul_zero, add_zero] at h
  exact h.congr fun s => by rw [div_eq_mul_inv]

/-- Near zero, `s (Φ(s) + φ(s)/s) = s Φ(s) + φ(s)` tends to `φ(0) = (√(2π))⁻¹` along `𝓝[≠] 0`. -/
theorem tendsto_mul_cdf_add_gaussianPDFReal_div_nhdsNE_zero :
    Tendsto (fun s => s * (cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s))
      (𝓝[≠] 0) (𝓝 (√(2 * π))⁻¹) := by
  have h : Tendsto (fun s => s * cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s) (𝓝 0)
      (𝓝 (0 * cdf (gaussianReal 0 1) 0 + gaussianPDFReal 0 1 0)) :=
    ((continuousAt_id.mul (hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0).continuousAt).add
      (hasDerivAt_gaussianPDFReal 0 1 0).continuousAt).tendsto
  rw [zero_mul, zero_add, gaussianPDFReal_self, NNReal.coe_one, mul_one] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  rw [mul_add, mul_div_cancel₀ _ hs]

/-- As `s → 0⁺`, `Φ(s) + φ(s)/s` tends to `+∞`. -/
theorem tendsto_cdf_add_gaussianPDFReal_div_nhdsGT_zero :
    Tendsto (fun s => cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s)
      (𝓝[>] 0) atTop := by
  have h := (tendsto_mul_cdf_add_gaussianPDFReal_div_nhdsNE_zero.mono_left
    (nhdsGT_le_nhdsNE 0)).pos_mul_atTop (by positivity) tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [mul_comm s, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]

/-- The function `s ↦ Φ(s) + φ(s)/s` maps `(0, ∞)` bijectively onto `(1, ∞)`. -/
theorem bijOn_cdf_add_gaussianPDFReal_div :
    BijOn (fun s => cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s) (Ioi 0) (Ioi 1) := by
  refine ⟨fun _ hs => one_lt_cdf_add_gaussianPDFReal_div hs,
    strictAntiOn_cdf_add_gaussianPDFReal_div.injOn, fun c hc => ?_⟩
  obtain ⟨a, ha, hac⟩ :=
    ((tendsto_cdf_add_gaussianPDFReal_div_nhdsGT_zero.eventually_ge_atTop c).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hbc, hab⟩ :=
    (((tendsto_order.1 tendsto_cdf_add_gaussianPDFReal_div_atTop).2 c hc).and
      (eventually_ge_atTop a)).exists
  have hcont : ContinuousOn
      (fun s => cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s) (Icc a b) :=
    fun _ hu => (hasDerivAt_cdf_add_gaussianPDFReal_div
      (lt_of_lt_of_le hac hu.1).ne').continuousAt.continuousWithinAt
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hab hcont ⟨hbc.le, ha⟩
  exact ⟨u, lt_of_lt_of_le hac hu.1, rfl⟩

/-- Every value `c > 1` is taken by `s ↦ Φ(s) + φ(s)/s` at a unique `s > 0`. -/
theorem existsUnique_cdf_add_gaussianPDFReal_div_eq {c : ℝ} (hc : 1 < c) :
    ∃! s, 0 < s ∧ cdf (gaussianReal 0 1) s + gaussianPDFReal 0 1 s / s = c := by
  obtain ⟨s, hs, rfl⟩ := bijOn_cdf_add_gaussianPDFReal_div.surjOn hc
  exact ⟨s, ⟨hs, rfl⟩, fun u hu => bijOn_cdf_add_gaussianPDFReal_div.injOn hu.1 hs hu.2⟩

/-- `2Φ(t) - 1 - √(2π) t / 4` has derivative `2φ(t) - √(2π)/4`. -/
private theorem hasDerivAt_two_mul_cdf_sub_one_sub_mul (t : ℝ) :
    HasDerivAt (fun t => 2 * cdf (gaussianReal 0 1) t - 1 - √(2 * π) / 4 * t)
      (2 * gaussianPDFReal 0 1 t - √(2 * π) / 4) t :=
  ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_mul 2).sub_const 1).sub
    ((hasDerivAt_id t).const_mul _)).congr_deriv (by rw [mul_one])

/-- The function `2Φ(t) - 1 - √(2π) t / 4` is concave on `[0, ∞)` and vanishes at `0`, so if it is
nonnegative at `t ≥ 0`, it is nonnegative on `[0, t]`. -/
private theorem two_mul_cdf_sub_one_sub_mul_nonneg_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 ≤ 2 * cdf (gaussianReal 0 1) t - 1 - √(2 * π) / 4 * t) :
    0 ≤ 2 * cdf (gaussianReal 0 1) s - 1 - √(2 * π) / 4 * s := by
  set E : ℝ → ℝ := fun t => 2 * cdf (gaussianReal 0 1) t - 1 - √(2 * π) / 4 * t with hE_def
  have hE := hasDerivAt_two_mul_cdf_sub_one_sub_mul
  have hEc : ConcaveOn ℝ (Ici 0) E := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun t _ => (hE t).continuousAt.continuousWithinAt)
      (fun t _ => (hE t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro a ha b _ hab
    rw [(hE a).deriv, (hE b).deriv]
    -- `φ` decreases on `[0, ∞)`.
    have : gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 a := by
      simp only [gaussianPDFReal_zero_one]
      gcongr
      exact ha.le
    linarith
  have hE0 : E 0 = 0 := by simp [hE_def]
  have h := hEc.ge_on_segment (x := 0) (y := t) (z := s) (mem_Ici.2 le_rfl)
    (mem_Ici.2 (hs.trans hst)) (by rw [segment_eq_Icc (hs.trans hst)]; exact ⟨hs, hst⟩)
  rw [hE0] at h
  exact (le_min le_rfl ht).trans h

/-- `e^{-t²/2}/4 - Φ(t) (1 - Φ(t))` has derivative `φ(t) (2Φ(t) - 1 - √(2π) t / 4)`. -/
private theorem hasDerivAt_exp_div_four_sub_cdf_mul_one_sub_cdf (t : ℝ) :
    HasDerivAt
      (fun t => exp (-(t ^ 2 / 2)) / 4 - cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) t))
      (gaussianPDFReal 0 1 t * (2 * cdf (gaussianReal 0 1) t - 1 - √(2 * π) / 4 * t)) t := by
  have hΦ := hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  convert ((hasDerivAt_exp_neg_sq_div_two t).div_const 4).sub (hΦ.mul (hΦ.const_sub 1)) using 1
  rw [exp_neg_sq_div_two_eq_mul_gaussianPDFReal]
  ring

/-- `e^{-t²/2}/4 - Φ(t) (1 - Φ(t))` tends to `0` at `∞`. -/
private theorem tendsto_exp_div_four_sub_cdf_mul_one_sub_cdf :
    Tendsto
      (fun t => exp (-(t ^ 2 / 2)) / 4 - cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) t))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => exp (-(t ^ 2 / 2)) / 4) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(t ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
    simpa using (tendsto_exp_atBot.comp this).div_const 4
  have h2 : Tendsto (fun t => cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) t)) atTop
      (𝓝 0) := by
    simpa using (tendsto_cdf_atTop (gaussianReal 0 1)).mul
      ((tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1)
  simpa using h1.sub h2

/-- For the standard Gaussian law, `Φ(z) (1 - Φ(z)) ≤ e^{-z²/2}/4`, with equality at `z = 0`;
equivalently `(2Φ(z) - 1)² ≥ 1 - e^{-z²/2}`. -/
theorem cdf_gaussianReal_mul_one_sub_cdf_le_exp_div_four (z : ℝ) :
    cdf (gaussianReal 0 1) z * (1 - cdf (gaussianReal 0 1) z) ≤ exp (-z ^ 2 / 2) / 4 := by
  wlog hz : 0 ≤ z generalizing z
  · have h := this (-z) (by linarith)
    rw [cdf_gaussianReal_zero_one_neg, neg_sq] at h
    convert h using 1
    ring
  -- `D = e^{-t²/2}/4 - Φ(1 - Φ)` vanishes at `0` and at `∞` and has derivative `φ E` with
  -- `E t = 2Φ(t) - 1 - √(2π) t / 4`. As `E` is concave on `[0, ∞)` with `E 0 = 0`, `D` increases
  -- while `E ≥ 0` and then decreases to `0`.
  set D : ℝ → ℝ := fun t =>
    exp (-(t ^ 2 / 2)) / 4 - cdf (gaussianReal 0 1) t * (1 - cdf (gaussianReal 0 1) t) with hD_def
  have hD := hasDerivAt_exp_div_four_sub_cdf_mul_one_sub_cdf
  have hDz : 0 ≤ D z := by
    by_cases hEz : 0 ≤ 2 * cdf (gaussianReal 0 1) z - 1 - √(2 * π) / 4 * z
    · have hmon : MonotoneOn D (Icc 0 z) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
          (fun t _ => (hD t).continuousAt.continuousWithinAt)
          (fun t _ => (hD t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            exact mul_nonneg (gaussianPDFReal_nonneg 0 1 t)
              (two_mul_cdf_sub_one_sub_mul_nonneg_of_le ht.1.le ht.2.le hEz))
      have h := hmon ⟨le_rfl, hz⟩ ⟨hz, le_rfl⟩ hz
      have hD0 : D 0 = 0 := by
        simp only [hD_def, cdf_gaussianReal_self 0 one_ne_zero]
        norm_num
      rwa [hD0] at h
    · have hanti : AntitoneOn D (Ici z) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z)
          (fun t _ => (hD t).continuousAt.continuousWithinAt)
          (fun t _ => (hD t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            refine mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg 0 1 t) ?_
            by_contra! hEt
            exact hEz (two_mul_cdf_sub_one_sub_mul_nonneg_of_le hz (le_of_lt ht) hEt.le))
      exact le_of_tendsto tendsto_exp_div_four_sub_cdf_mul_one_sub_cdf
        ((eventually_ge_atTop z).mono fun t ht => hanti (mem_Ici.2 le_rfl) ht ht)
  simp only [hD_def] at hDz
  rw [neg_div]
  linarith

/-- For `0 ≤ r` with `r² ≤ 6`, partial sums with an even number of terms of the alternating series
`Φ(r) − 1/2 = (r / √(2π)) ∑ₙ (-1)ⁿ (r²/2)ⁿ / (n! (2n + 1))` are lower bounds. This is
`TauCeti.Real.mul_sum_range_two_mul_le_erf` at `r/√2`. -/
theorem mul_sum_range_two_mul_le_cdf_gaussianReal_sub_half {r : ℝ} (hr : 0 ≤ r)
    (hr6 : r ^ 2 ≤ 6) (k : ℕ) :
    r / √(2 * π) * ∑ i ∈ Finset.range (2 * k),
        (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1)) ≤
      cdf (gaussianReal 0 1) r - 1 / 2 := by
  have h := TauCeti.Real.mul_sum_range_two_mul_le_erf (x := r / √2) (by positivity)
    (by rw [Real.div_sqrt_sq zero_le_two]; linarith) k
  have hc : r / √(2 * π) = 2 * (r / √2) / √π / 2 := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp
  rw [Real.div_sqrt_sq zero_le_two] at h
  rw [cdf_gaussianReal_zero_one, hc]
  linarith

/-- For `0 ≤ r` with `r² ≤ 6`, partial sums with an odd number of terms of the alternating series
`Φ(r) − 1/2 = (r / √(2π)) ∑ₙ (-1)ⁿ (r²/2)ⁿ / (n! (2n + 1))` are upper bounds. This is
`TauCeti.Real.erf_le_mul_sum_range_two_mul_add_one` at `r/√2`. -/
theorem cdf_gaussianReal_sub_half_le_mul_sum_range_two_mul_add_one {r : ℝ} (hr : 0 ≤ r)
    (hr6 : r ^ 2 ≤ 6) (k : ℕ) :
    cdf (gaussianReal 0 1) r - 1 / 2 ≤
      r / √(2 * π) * ∑ i ∈ Finset.range (2 * k + 1),
        (-1) ^ i * (r ^ 2 / 2) ^ i / (i.factorial * (2 * i + 1)) := by
  have h := TauCeti.Real.erf_le_mul_sum_range_two_mul_add_one (x := r / √2) (by positivity)
    (by rw [Real.div_sqrt_sq zero_le_two]; linarith) k
  have hc : r / √(2 * π) = 2 * (r / √2) / √π / 2 := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp
  rw [Real.div_sqrt_sq zero_le_two] at h
  rw [cdf_gaussianReal_zero_one, hc]
  linarith

/-- Mean-value lower bound for a Gaussian cdf to the right of the mean: since the density
`φ_{m,v}` decreases on `[m, ∞)`, for `m ≤ a ≤ b` the mass of `(a, b]` is at least
`(b - a) φ_{m,v}(b)`. At `v = 0` both sides vanish. -/
theorem sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub (m : ℝ) (v : ℝ≥0) {a b : ℝ}
    (ha : m ≤ a) (hab : a ≤ b) :
    (b - a) * gaussianPDFReal m v b ≤ cdf (gaussianReal m v) b - cdf (gaussianReal m v) a := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [cdf_gaussianReal_zero, cdf_gaussianReal_zero]
    simp [ha, ha.trans hab]
  rw [mul_comm]
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun x _ => (hasDerivAt_cdf_gaussianReal m hv x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_cdf_gaussianReal m hv x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  rw [interior_Icc] at hx
  rw [(hasDerivAt_cdf_gaussianReal m hv x).deriv]
  exact antitoneOn_gaussianPDFReal m v (ha.trans hx.1.le) (ha.trans hab) hx.2.le

/-- Mean-value upper bound for a Gaussian cdf to the right of the mean: since the density
`φ_{m,v}` decreases on `[m, ∞)`, for `m ≤ a ≤ b` the mass of `(a, b]` is at most
`(b - a) φ_{m,v}(a)`. At `v = 0` both sides vanish. -/
theorem cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal (m : ℝ) (v : ℝ≥0) {a b : ℝ}
    (ha : m ≤ a) (hab : a ≤ b) :
    cdf (gaussianReal m v) b - cdf (gaussianReal m v) a ≤ (b - a) * gaussianPDFReal m v a := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [cdf_gaussianReal_zero, cdf_gaussianReal_zero]
    simp [ha, ha.trans hab]
  rw [mul_comm]
  refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x _ => (hasDerivAt_cdf_gaussianReal m hv x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_cdf_gaussianReal m hv x).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  rw [interior_Icc] at hx
  rw [(hasDerivAt_cdf_gaussianReal m hv x).deriv]
  exact antitoneOn_gaussianPDFReal m v ha (ha.trans hx.1.le) hx.1.le

/-- Lower Riemann sum for a Gaussian cdf to the right of the mean: for a grid
`m ≤ a 0 ≤ a 1 ≤ ⋯ ≤ a n`, the increment `Φ_{m,v}(a n) - Φ_{m,v}(a 0)` is at least the sum of
`(a (i + 1) - a i) φ_{m,v}(a (i + 1))`, the density taken at the right endpoint of each panel. -/
theorem sum_sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub (m : ℝ) (v : ℝ≥0) {a : ℕ → ℝ}
    {n : ℕ} (h0 : m ≤ a 0) (ha : MonotoneOn a (Iic n)) :
    ∑ i ∈ Finset.range n, (a (i + 1) - a i) * gaussianPDFReal m v (a (i + 1)) ≤
      cdf (gaussianReal m v) (a n) - cdf (gaussianReal m v) (a 0) := by
  rw [← Finset.sum_range_sub (fun i => cdf (gaussianReal m v) (a i))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact sub_mul_gaussianPDFReal_le_cdf_gaussianReal_sub m v
    (h0.trans (ha (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hi.le) (Nat.zero_le i)))
    (ha (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ)

/-- Upper Riemann sum for a Gaussian cdf to the right of the mean: for a grid
`m ≤ a 0 ≤ a 1 ≤ ⋯ ≤ a n`, the increment `Φ_{m,v}(a n) - Φ_{m,v}(a 0)` is at most the sum of
`(a (i + 1) - a i) φ_{m,v}(a i)`, the density taken at the left endpoint of each panel. -/
theorem cdf_gaussianReal_sub_le_sum_sub_mul_gaussianPDFReal (m : ℝ) (v : ℝ≥0) {a : ℕ → ℝ}
    {n : ℕ} (h0 : m ≤ a 0) (ha : MonotoneOn a (Iic n)) :
    cdf (gaussianReal m v) (a n) - cdf (gaussianReal m v) (a 0) ≤
      ∑ i ∈ Finset.range n, (a (i + 1) - a i) * gaussianPDFReal m v (a i) := by
  rw [← Finset.sum_range_sub (fun i => cdf (gaussianReal m v) (a i))]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact cdf_gaussianReal_sub_le_sub_mul_gaussianPDFReal m v
    (h0.trans (ha (mem_Iic.2 (Nat.zero_le n)) (mem_Iic.2 hi.le) (Nat.zero_le i)))
    (ha (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.le_succ)

/-- A random variable with a Gaussian law of nonzero variance has the error-function cumulative
distribution function. -/
theorem measureReal_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal m v) P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = (1 + Real.erf ((x - m) / √(2 * (v : ℝ)))) / 2 := by
  rw [hX.measureReal_eq (p := fun y : ℝ => y ≤ x) measurableSet_Iic, Set.Iic_def, ← cdf_eq_real]
  exact cdf_gaussianReal_eq m hv x

end TauCeti.Probability
