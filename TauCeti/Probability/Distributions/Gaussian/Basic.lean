/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Closed forms for the real Gaussian density

Mathlib's `ProbabilityTheory.gaussianPDFReal μ v` is stated for a general mean `μ` and variance `v`.
This file records the specialization at the standard parameters `μ = 0`, `v = 1`, where the shift
and the variance both disappear and the density collapses to `(√(2π))⁻¹ · e^{-x²/2}`.

That closed form is what any calculation against the standard Gaussian weight rewrites by, and it
is a statement about the Gaussian distribution alone: it mentions no orthogonal family, so it
belongs here rather than in any of the families that consume it (the Hermite orthogonality
relation and the Gaussian Hermite basis both do).

The file also extends the density to extended real points, by its limit `0` at `±∞`, and
differentiates it in the mean, for formulas over intervals whose bounds may be infinite. It also
differentiates the density in its real argument and turns integrability against `gaussianReal μ v`
into Lebesgue integrability of the density-weighted function, the inputs to Gaussian integration
by parts. Finally, it records the integral form of the Gaussian moment-generating function, which
needs nothing beyond the definition of `gaussianReal`.

## Main statements

* `TauCeti.Probability.gaussianPDFReal_zero_one` — `gaussianPDFReal 0 1 x = (√(2π))⁻¹ · e^{-x²/2}`.
* `TauCeti.Probability.gaussianPDFReal_zero_one_eq_mul_exp_sq` — the same density as a multiple
  of the square of `e^{-x²/4}`.
* `TauCeti.Probability.gaussianPDFReal_toNNReal_inv` — the density in terms of the precision `t`:
  `gaussianPDFReal m (t⁻¹).toNNReal y = (√(2π))⁻¹ · √t · e^{-t (y - m)² / 2}`, for every real `t`.
* `TauCeti.Probability.gaussianReal_zero_inv_two_pi_eq_withDensity` — the centred law of variance
  `1 / (2π)` has the density `e^{-πx²}`.
* `TauCeti.Probability.exp_neg_sq_div_two_eq_mul_gaussianPDFReal` — the same closed form solved
  for the weight: `e^{-x²/2} = √(2π) · gaussianPDFReal 0 1 x`.
* `TauCeti.Probability.exp_neg_sq_mul_one_add_sq_div_two_eq_mul_gaussianPDFReal` — the
  factorization `e^{-h² (1 + t²) / 2} = 2π φ(h) φ(h t)` of the numerator of the integrand
  `e^{-h² (1 + t²) / 2} / (1 + t²)` of Owen's T function.
* `TauCeti.Probability.exp_sq_div_two_mul_sqrt_eq_inv_gaussianPDFReal` — the reciprocal-density
  form `e^{x²/2} √(2π) = (gaussianPDFReal 0 1 x)⁻¹`.
* `TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one` — standardization:
  `gaussianPDFReal m v x = φ ((x - m) / √v) / √v` with `φ = gaussianPDFReal 0 1`.
* `TauCeti.Probability.gaussianPDFReal_mk_sq_mul` — scaling: `gaussianPDFReal m (c² v) x` is
  `gaussianPDFReal 0 v ((x - m) / c) / |c|`; `gaussianPDFReal_zero_toNNReal_sq_mul_mul` is
  its centred form at `c x`, with a real parameter `v`. At `v = 0` both sides are `0`.
  `gaussianPDFReal_toNNReal_mul` rescales the mean and the argument by the standard deviation, and
  `gaussianPDFReal_toNNReal_mul_div` is its form for ratios of densities.
* `TauCeti.Probability.gaussianPDFReal_neg` and `TauCeti.Probability.gaussianPDFReal_zero_neg` —
  reflection `gaussianPDFReal m v (-x) = gaussianPDFReal (-m) v x` and evenness at zero mean.
* `TauCeti.Probability.gaussianPDFReal_comm` — symmetry in the mean and the argument.
* `TauCeti.Probability.antitoneOn_gaussianPDFReal` — the density decreases to the right of the
  mean; `TauCeti.Probability.gaussianPDFReal_le_of_sq_le` — it decreases in the squared distance
  to the mean.
* `TauCeti.Probability.gaussianPDFReal_self`, `TauCeti.Probability.gaussianPDFReal_le_self`,
  `TauCeti.Probability.gaussianPDFReal_le`, `TauCeti.Probability.iSup_gaussianPDFReal`, and
  `TauCeti.Probability.gaussianPDF_le` — the density
  attains its global maximum `(√(2 * π * v))⁻¹` at the mean (with both sides vanishing when
  `v = 0`).
* `TauCeti.Probability.lintegral_eNorm_gaussianPDFReal_le_one` — the density has mass at most `1`
  for every variance; `TauCeti.Probability.integrable_gaussianPDFReal_const_sub` — its reflected
  translates are integrable against every finite measure.
* `TauCeti.Probability.two_mul_gaussianPDFReal_self` — for unit variance, twice that maximum is
  `√(2 / π)`, the mean absolute deviation of the standard Gaussian law.
* `TauCeti.Probability.tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact` — every Gaussian
  density `g` with mean `μ` satisfies `|x - μ| ^ s g(x) → 0` as `|x| → ∞`, for every real `s`; it
  translates Mathlib's `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact` by the mean.
* `TauCeti.Probability.tendsto_gaussianPDFReal_cocompact` and
  `TauCeti.Probability.tendsto_mul_gaussianPDFReal_cocompact` — its consequences `g(x) → 0` and
  `x g(x) → 0` as `|x| → ∞`.
* `TauCeti.Probability.hasDerivAt_gaussianPDFReal` — the derivative of the Gaussian density in
  its real argument is `-(x - μ) / v` times the density, for every variance; and
  `TauCeti.Probability.lipschitzWith_gaussianPDFReal` — the density is Lipschitz with constant
  `(√(2πe) v)⁻¹`.
* `TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul` — at positive
  variance, integrability against `gaussianReal μ v` is equivalent to Lebesgue integrability of
  the function weighted by the density, and
  `TauCeti.Probability.setIntegral_gaussianReal_eq_setIntegral_smul` writes a set integral against
  `gaussianReal μ v` as a set integral against the density.
* `TauCeti.Probability.integral_exp_mul_gaussianReal` — the exponential moment
  `∫ exp (t x) ∂N(μ, v) = exp (μ t + v t² / 2)`, and
  `TauCeti.Probability.integral_exp_mul_sub_gaussianReal`, its normalized form.
* `TauCeti.Probability.hasDerivAt_gaussianPDFRealEReal` — as a function of the mean `μ`, the
  density at an extended point `e` has derivative `(e - μ) / v` times the density.

## Main definitions

* `TauCeti.Probability.gaussianPDFRealEReal` — the Gaussian density at an extended real point,
  set to `0`, its limit, at `±∞`. Formulas for intervals with extended bounds, such as the
  moments of a truncated normal law, evaluate the density at the bounds through it.
-/

public section

namespace TauCeti.Probability

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

/-- The probability-density form of the standard Gaussian weight:
`gaussianPDFReal 0 1 x = (√(2π))⁻¹ · e^{-x²/2}`. -/
theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  simp [gaussianPDFReal, neg_div]

/-- The density `φ(x)` as a multiple of the square of `e^{-x²/4}`. The exponent is half of the one
in `φ(x)`, so bounds on the exponential function near `0`, such as `Real.exp_bound`, apply for
`x² ≤ 4`. -/
theorem gaussianPDFReal_zero_one_eq_mul_exp_sq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 4)) ^ 2 := by
  rw [gaussianPDFReal_zero_one, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

/-- The Gaussian density of mean `m` and precision `t`: at the variance parameter `t⁻¹`, truncated
at `0`, its value at `y` is `(√(2π))⁻¹ · √t · e^{-t (y - m)² / 2}`. For `t ≤ 0` both sides are
`0`. -/
theorem gaussianPDFReal_toNNReal_inv (m t y : ℝ) :
    gaussianPDFReal m (t⁻¹).toNNReal y =
      (√(2 * π))⁻¹ * √t * Real.exp (-(t * (y - m) ^ 2) / 2) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Real.toNNReal_of_nonpos (inv_nonpos.2 ht), Real.sqrt_eq_zero_of_nonpos ht]
  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (inv_nonneg.2 ht.le),
    Real.sqrt_mul (by positivity) t⁻¹, Real.sqrt_inv, mul_inv, inv_inv]
  field_simp

/-- The centred Gaussian law of variance `1 / (2π)` has the density `exp (-πξ²)`. -/
theorem gaussianReal_zero_inv_two_pi_eq_withDensity :
    gaussianReal 0 (2 * NNReal.pi)⁻¹ =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (Real.exp (-(π * ξ ^ 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 (inv_ne_zero (mul_ne_zero two_ne_zero NNReal.pi_ne_zero))]
  congr 1 with ξ
  have hv : (2 * NNReal.pi)⁻¹ = ((2 * π)⁻¹).toNNReal := by
    rw [Real.toNNReal_inv, Real.toNNReal_mul zero_le_two, Real.toNNReal_ofNat, ← NNReal.coe_real_pi,
      Real.toNNReal_coe]
  rw [gaussianPDF, hv, gaussianPDFReal_toNNReal_inv 0 (2 * π) ξ,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 Real.two_pi_pos), one_mul, sub_zero]
  congr 2
  ring

/-- The standard Gaussian weight `e^{-x²/2}` is `√(2π)` times the standard normal density. -/
theorem exp_neg_sq_div_two_eq_mul_gaussianPDFReal (x : ℝ) :
    Real.exp (-(x ^ 2 / 2)) = √(2 * π) * gaussianPDFReal 0 1 x := by
  have hπ : √(2 * π) ≠ 0 := by positivity
  rw [gaussianPDFReal_zero_one]
  field_simp

/-- The weight `e^{-h² (1 + t²) / 2}` is `2π φ(h) φ(h t)`, where `φ = gaussianPDFReal 0 1` is the
standard Gaussian density. It is the numerator of the integrand `e^{-h² (1 + t²) / 2} / (1 + t²)`
of Owen's T function. -/
theorem exp_neg_sq_mul_one_add_sq_div_two_eq_mul_gaussianPDFReal (h t : ℝ) :
    Real.exp (-h ^ 2 * (1 + t ^ 2) / 2) =
      2 * π * gaussianPDFReal 0 1 h * gaussianPDFReal 0 1 (h * t) := by
  have hc : 2 * π * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  have hexp : Real.exp (-h ^ 2 * (1 + t ^ 2) / 2) =
      Real.exp (-(h ^ 2 / 2)) * Real.exp (-((h * t) ^ 2 / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hexp]
  linear_combination (-(Real.exp (-(h ^ 2 / 2)) * Real.exp (-((h * t) ^ 2 / 2)))) * hc

/-- The reciprocal standard Gaussian density is the growing Gaussian weight times `√(2π)`. -/
theorem exp_sq_div_two_mul_sqrt_eq_inv_gaussianPDFReal (x : ℝ) :
    exp (x ^ 2 / 2) * √(2 * π) = (gaussianPDFReal 0 1 x)⁻¹ := by
  simp [gaussianPDFReal_zero_one, exp_neg, mul_comm]

/-- The Gaussian density is symmetric in its mean and its argument. -/
theorem gaussianPDFReal_comm (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x = gaussianPDFReal x v m := by
  rw [gaussianPDFReal, gaussianPDFReal, sub_sq_comm]

/-- Standardization of the Gaussian density: the density of `N(m, v)` at `x` is
`φ ((x - m) / √v) / √v`, where `φ = gaussianPDFReal 0 1` is the standard Gaussian density. At zero
variance both sides vanish. -/
theorem gaussianPDFReal_eq_gaussianPDFReal_zero_one (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x = gaussianPDFReal 0 1 ((x - m) / √(v : ℝ)) / √(v : ℝ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, div_pow, Real.sq_sqrt hv'.le,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  field_simp

/-- Scaling the variance by `c²`: for `c ≠ 0`, the density of `N(m, c² v)` at `x` is
`gaussianPDFReal 0 v ((x - m) / c) / |c|`. -/
theorem gaussianPDFReal_mk_sq_mul {c : ℝ} (hc : c ≠ 0) (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m (.mk (c ^ 2) (sq_nonneg c) * v) x =
      gaussianPDFReal 0 v ((x - m) / c) / |c| := by
  rw [div_eq_inv_mul (x - m), gaussianPDFReal_inv_mul hc, gaussianPDFReal_sub]
  simp [abs_ne_zero.2 hc]

/-- Rescaling `gaussianPDFReal` at mean `0` by `c > 0`: its value at `c x` for the parameter `c² v`
is `c⁻¹` times its value at `x` for the parameter `v`, both parameters being truncated at `0`. For
`v > 0` these are the densities of `N(0, c² v)` and `N(0, v)`; for `v ≤ 0` both sides are `0`. -/
theorem gaussianPDFReal_zero_toNNReal_sq_mul_mul {c : ℝ} (hc : 0 < c) (v x : ℝ) :
    gaussianPDFReal 0 (c ^ 2 * v).toNNReal (c * x) = c⁻¹ * gaussianPDFReal 0 v.toNNReal x := by
  have hv : (c ^ 2 * v).toNNReal = .mk (c ^ 2) (sq_nonneg c) * v.toNNReal := by
    rw [Real.toNNReal_mul (sq_nonneg c), Real.toNNReal_of_nonneg (sq_nonneg c)]
  rw [hv, gaussianPDFReal_mk_sq_mul hc.ne']
  simp [abs_of_pos hc, hc.ne', div_eq_inv_mul]

/-- Dividing the mean and the argument by the standard deviation `√v` of a factor `v ≥ 0` of the
variance: `gaussianPDFReal m (u v) x` is `(√v)⁻¹` times the density of mean `m / √v` and variance
`u` at `x / √v`. For `u ≤ 0` or `v = 0` both sides are `0`. -/
theorem gaussianPDFReal_toNNReal_mul {v : ℝ} (hv : 0 ≤ v) (u m x : ℝ) :
    gaussianPDFReal m (u * v).toNNReal x =
      (√v)⁻¹ * gaussianPDFReal (m / √v) u.toNNReal (x / √v) := by
  rcases hv.eq_or_lt with rfl | hv0
  · simp [gaussianPDFReal_zero_var]
  have hx : √v * (x / √v - m / √v) = x - m := by
    rw [← sub_div, mul_div_cancel₀ _ (sqrt_pos.2 hv0).ne']
  have h := gaussianPDFReal_zero_toNNReal_sq_mul_mul (sqrt_pos.2 hv0) u (x / √v - m / √v)
  rwa [hx, sq_sqrt hv, mul_comm v, gaussianPDFReal_sub, gaussianPDFReal_sub, zero_add,
    zero_add] at h

/-- A ratio of Gaussian densities whose variances have a common factor `v > 0` does not change when
the variances are divided by `v` and the means and arguments by `√v`. -/
theorem gaussianPDFReal_toNNReal_mul_div {v : ℝ} (hv : 0 < v) (u u' m m' x x' : ℝ) :
    gaussianPDFReal m (u * v).toNNReal x / gaussianPDFReal m' (u' * v).toNNReal x' =
      gaussianPDFReal (m / √v) u.toNNReal (x / √v) /
        gaussianPDFReal (m' / √v) u'.toNNReal (x' / √v) := by
  rw [gaussianPDFReal_toNNReal_mul hv.le, gaussianPDFReal_toNNReal_mul hv.le,
    mul_div_mul_left _ _ (inv_ne_zero (sqrt_pos.2 hv).ne')]

/-- Negating the argument of `gaussianPDFReal` negates the mean parameter. -/
theorem gaussianPDFReal_neg (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v (-x) = gaussianPDFReal (-m) v x := by
  simp only [gaussianPDFReal, show -(-x - m) ^ 2 = -(x - -m) ^ 2 by ring]

/-- Any centered Gaussian density is an even function. -/
theorem gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  rw [gaussianPDFReal_neg, neg_zero]

/-- The Gaussian density of `N(m, v)` decreases to the right of its mean. -/
theorem antitoneOn_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    AntitoneOn (gaussianPDFReal m v) (Set.Ici m) := fun x hx y _ hxy => by
  have hx : 0 ≤ x - m := sub_nonneg.2 hx
  simp only [gaussianPDFReal]
  gcongr

/-- The Gaussian density of `N(μ, v)` decreases in the squared distance to the mean. -/
theorem gaussianPDFReal_le_of_sq_le {μ : ℝ} {v : ℝ≥0} {x y : ℝ}
    (h : (x - μ) ^ 2 ≤ (y - μ) ^ 2) : gaussianPDFReal μ v y ≤ gaussianPDFReal μ v x := by
  simp only [gaussianPDFReal]
  gcongr

/-- At its mean `μ`, the Gaussian density equals `(√(2 * π * v))⁻¹` (and `0` when `v = 0`). -/
@[simp]
theorem gaussianPDFReal_self (μ : ℝ) (v : ℝ≥0) :
    gaussianPDFReal μ v μ = (√(2 * π * (v : ℝ)))⁻¹ := by
  simp [gaussianPDFReal]

/-- Twice the peak of a unit-variance Gaussian density is the mean absolute deviation `√(2 / π)`
of the standard Gaussian law. -/
theorem two_mul_gaussianPDFReal_self (μ : ℝ) : 2 * gaussianPDFReal μ 1 μ = √(2 / π) := by
  rw [gaussianPDFReal_self, NNReal.coe_one, mul_one, show (2 : ℝ) / π = 2 ^ 2 / (2 * π) by
    field_simp, sqrt_div (by positivity), sqrt_sq zero_le_two, div_eq_mul_inv]

/-- The Gaussian density of `N(μ, v)` attains its global maximum at the mean `μ`. -/
theorem gaussianPDFReal_le_self (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ gaussianPDFReal μ v μ := by
  rw [gaussianPDFReal_self, gaussianPDFReal]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- Uniform upper bound on the Gaussian density: `gaussianPDFReal μ v x ≤ (√(2 * π * v))⁻¹` for
every variance `v`, including `v = 0` where both sides vanish. -/
theorem gaussianPDFReal_le (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (√(2 * π * (v : ℝ)))⁻¹ :=
  gaussianPDFReal_self μ v ▸ gaussianPDFReal_le_self μ v x

/-- The supremum of the density of `N(μ, v)` is `(√(2 * π * v))⁻¹`, for every variance `v`,
including `v = 0`, where both sides vanish. -/
theorem iSup_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    ⨆ x, gaussianPDFReal μ v x = (√(2 * π * (v : ℝ)))⁻¹ := by
  have h : IsGreatest (Set.range (gaussianPDFReal μ v)) (√(2 * π * (v : ℝ)))⁻¹ :=
    ⟨⟨μ, gaussianPDFReal_self μ v⟩, Set.forall_mem_range.2 (gaussianPDFReal_le μ v)⟩
  exact h.isLUB.iSup_eq

/-- Uniform upper bound on the `ℝ≥0∞`-valued Gaussian density `gaussianPDF`, valid at every
variance `v` (including `v = 0`, where both sides vanish). -/
theorem gaussianPDF_le (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDF μ v x ≤ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ :=
  ENNReal.ofReal_le_ofReal (gaussianPDFReal_le μ v x)

/-- A Gaussian density has mass at most `1`; it has mass `0` when the variance is `0`. -/
theorem lintegral_eNorm_gaussianPDFReal_le_one (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ‖gaussianPDFReal μ v x‖ₑ ≤ 1 := by
  simp only [Real.eNorm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · exact (lintegral_gaussianPDFReal_eq_one μ h).le

/-- Against a finite measure the reflected translates of a Gaussian density are integrable. -/
theorem integrable_gaussianPDFReal_const_sub (ς : Measure ℝ) [IsFiniteMeasure ς] (μ : ℝ) (v : ℝ≥0)
    (x : ℝ) : Integrable (fun y ↦ gaussianPDFReal μ v (x - y)) ς := by
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (√(2 * π * v))⁻¹
    (.of_forall fun y ↦ ?_)
  rw [norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact gaussianPDFReal_le _ _ _

/-- Every Gaussian density decays faster than any power of the distance to its mean:
`|x - μ| ^ s * gaussianPDFReal μ v x → 0` as `|x| → ∞`, for every real exponent `s` (at zero
variance the density vanishes identically).

This is Mathlib's `tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact`, the decay of
`|x| ^ s * exp (-a * x ^ 2)`, at `a = (2 * v)⁻¹`, translated by the mean. -/
theorem tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact (μ : ℝ) (v : ℝ≥0) (s : ℝ) :
    Tendsto (fun x => |x - μ| ^ s * gaussianPDFReal μ v x) (cocompact ℝ) (𝓝 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have h := ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := (2 * (v : ℝ))⁻¹)
    (by positivity) s).comp (Homeomorph.subRight μ).isClosedEmbedding.tendsto_cocompact).const_mul
    (√(2 * π * (v : ℝ)))⁻¹
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, Homeomorph.coe_subRight, gaussianPDFReal]
  ring_nf

/-- Every Gaussian density tends to `0` as `|x| → ∞` (at zero variance it vanishes
identically). The exponent `0` case of `tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact`. -/
theorem tendsto_gaussianPDFReal_cocompact (μ : ℝ) (v : ℝ≥0) :
    Tendsto (gaussianPDFReal μ v) (cocompact ℝ) (𝓝 0) := by
  simpa using tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact μ v 0

/-- Every Gaussian density decays faster than `1 / |x|`: `x * gaussianPDFReal μ v x → 0` as
`|x| → ∞`. The centered weight `(x - μ) * gaussianPDFReal μ v x` is the exponent `1` case of
`tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact`. -/
theorem tendsto_mul_gaussianPDFReal_cocompact (μ : ℝ) (v : ℝ≥0) :
    Tendsto (fun x => x * gaussianPDFReal μ v x) (cocompact ℝ) (𝓝 0) := by
  have h₁ : Tendsto (fun x => (x - μ) * gaussianPDFReal μ v x) (cocompact ℝ) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <|
      (tendsto_rpow_abs_sub_mul_gaussianPDFReal_cocompact μ v 1).congr fun x => by
        rw [rpow_one, norm_mul, norm_eq_abs, norm_eq_abs,
          abs_of_nonneg (gaussianPDFReal_nonneg μ v x)]
  have h := h₁.add ((tendsto_gaussianPDFReal_cocompact μ v).const_mul μ)
  rw [mul_zero, add_zero] at h
  exact h.congr fun x => by ring

/-- The derivative of the Gaussian density in its real argument is `-(x - μ) / v` times the
density. At zero variance both sides vanish. -/
theorem hasDerivAt_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-(x - μ) / (v : ℝ) * gaussianPDFReal μ v x) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  rw [gaussianPDFReal_def]
  -- the derivative of the exponent `-(x - μ) ^ 2 / (2 * v)`
  have hq := (((hasDerivAt_id' x).sub_const μ).fun_pow 2).fun_neg.div_const (2 * (v : ℝ))
  convert hq.exp.const_mul (√(2 * π * (v : ℝ)))⁻¹ using 1
  field_simp
  ring

/-- The Gaussian density of variance `v` is Lipschitz with constant `(√(2πe) v)⁻¹`, the slope at
distance `√v` from the mean. For `v = 0` the density and the constant are `0`. -/
theorem lipschitzWith_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    LipschitzWith (√(2 * π * rexp 1) * v)⁻¹.toNNReal (gaussianPDFReal m v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_gaussianPDFReal m v x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_gaussianPDFReal m v x).deriv, norm_mul, norm_div, norm_neg,
    norm_of_nonneg (gaussianPDFReal_nonneg m v x), norm_of_nonneg v.coe_nonneg, norm_eq_abs]
  -- With `t = |x - m| / √v`, the claim is `t exp (-t ^ 2 / 2) ≤ exp (-1 / 2)`.
  set t := |x - m| / √(v : ℝ)
  have hx : |x - m| = t * √(v : ℝ) := (div_mul_cancel₀ _ (sqrt_pos.2 hv').ne').symm
  have hexp : -(x - m) ^ 2 / (2 * v) = -(t ^ 2 / 2) := by
    rw [← sq_abs, hx, mul_pow, sq_sqrt hv'.le]
    field_simp
  calc |x - m| / v * gaussianPDFReal m v x
      = (√(2 * π) * v)⁻¹ * (t * rexp (-(t ^ 2 / 2))) := by
        rw [gaussianPDFReal, hexp, hx, sqrt_mul (by positivity) (v : ℝ)]
        field_simp
    _ ≤ (√(2 * π) * v)⁻¹ * rexp (-(1 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_two_le t) (by positivity)
    _ = (√(2 * π * rexp 1) * v)⁻¹ := by
        rw [sqrt_mul (by positivity) (rexp 1), ← Real.exp_half, Real.exp_neg]
        field_simp

/-- At positive variance, a function is integrable against `gaussianReal μ v` if and only if its
product with the Gaussian density is Lebesgue integrable. -/
theorem integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → E} :
    MeasureTheory.Integrable g (gaussianReal μ v) ↔
      MeasureTheory.Integrable (fun x => gaussianPDFReal μ v x • g x) := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    MeasureTheory.integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
      (MeasureTheory.ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]

/-- The first moment of the Gaussian density at positive variance is its mean. -/
theorem integral_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, x * gaussianPDFReal μ v x = μ := by
  have h := integral_id_gaussianReal (μ := μ) (v := v)
  rw [integral_gaussianReal_eq_integral_smul hv] at h
  simpa only [smul_eq_mul, mul_comm (gaussianPDFReal μ v _)] using h

/-- At positive variance, a set integral against `gaussianReal μ v` is the Lebesgue set integral
of the function weighted by the Gaussian density: the set-integral form of Mathlib's
`ProbabilityTheory.integral_gaussianReal_eq_integral_smul`. -/
theorem setIntegral_gaussianReal_eq_setIntegral_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ} (hs : MeasurableSet s)
    (g : ℝ → E) :
    ∫ x in s, g x ∂gaussianReal μ v = ∫ x in s, gaussianPDFReal μ v x • g x := by
  rw [gaussianReal_of_var_ne_zero μ hv,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF μ v)
      (MeasureTheory.ae_of_all _ fun _ => gaussianPDF_lt_top) g hs]
  simp only [toReal_gaussianPDF]

/-! ### Exponential moments -/

/-- The exponential moment of a real Gaussian law: the integral form of
`ProbabilityTheory.mgf_fun_id_gaussianReal`. -/
theorem integral_exp_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂gaussianReal μ v = Real.exp (μ * t + v * t ^ 2 / 2) := by
  simpa only [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) t

/-- A Gaussian exponential normalized by its cumulant-generating function has mean one. -/
theorem integral_exp_mul_sub_gaussianReal (μ b : ℝ) (v : ℝ≥0) :
    ∫ y, Real.exp (b * y - (μ * b + (v : ℝ) * b ^ 2 / 2)) ∂gaussianReal μ v = 1 := by
  simp_rw [Real.exp_sub, MeasureTheory.integral_div]
  rw [integral_exp_mul_gaussianReal, div_self (Real.exp_pos _).ne']

/-! ### The Gaussian density at an extended point -/

/-- The Gaussian density of `N(m, v)` at an extended real point: `gaussianPDFReal m v x` at a
real point `x`, and `0`, the limit of the density, at `⊥` and `⊤`. -/
noncomputable def gaussianPDFRealEReal (m : ℝ) (v : ℝ≥0) : EReal → ℝ :=
  EReal.rec 0 (gaussianPDFReal m v) 0

/-- At a real point, `gaussianPDFRealEReal` is the Gaussian density. -/
@[simp]
theorem gaussianPDFRealEReal_coe (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFRealEReal m v x = gaussianPDFReal m v x := (rfl)

/-- At `⊥`, `gaussianPDFRealEReal` vanishes. -/
@[simp]
theorem gaussianPDFRealEReal_bot (m : ℝ) (v : ℝ≥0) : gaussianPDFRealEReal m v ⊥ = 0 := (rfl)

/-- At `⊤`, `gaussianPDFRealEReal` vanishes. -/
@[simp]
theorem gaussianPDFRealEReal_top (m : ℝ) (v : ℝ≥0) : gaussianPDFRealEReal m v ⊤ = 0 := (rfl)

/-- The Gaussian density at an extended real point is nonnegative. -/
theorem gaussianPDFRealEReal_nonneg (m : ℝ) (v : ℝ≥0) (e : EReal) :
    0 ≤ gaussianPDFRealEReal m v e := by
  induction e <;> simp [gaussianPDFReal_nonneg]

/-- The Gaussian density at an extended point `e`, as a function of the mean `μ`, has derivative
`(e - μ) / v` times the density; both vanish at an infinite point and at zero variance. -/
theorem hasDerivAt_gaussianPDFRealEReal (v : ℝ≥0) (e : EReal) (μ : ℝ) :
    HasDerivAt (fun μ => gaussianPDFRealEReal μ v e)
      ((e.toReal - μ) * gaussianPDFRealEReal μ v e / v) μ := by
  rcases eq_or_ne v 0 with rfl | hv
  · induction e <;> simpa [gaussianPDFReal_zero_var] using hasDerivAt_const μ (0 : ℝ)
  induction e with
  | bot => simpa using hasDerivAt_const μ (0 : ℝ)
  | top => simpa using hasDerivAt_const μ (0 : ℝ)
  | coe x =>
    simp only [gaussianPDFRealEReal_coe, EReal.toReal_coe]
    have hshift (m : ℝ) : gaussianPDFReal m v x = gaussianPDFReal 0 v (x - m) := by
      simpa only [zero_add] using (gaussianPDFReal_sub (μ := 0) (v := v) x m).symm
    rw [hshift μ, funext hshift]
    convert (hasDerivAt_gaussianPDFReal 0 v (x - μ)).comp μ
      ((hasDerivAt_id μ).const_sub x) using 1
    · simp only [Function.comp_def]
    · field_simp
      ring

end TauCeti.Probability
