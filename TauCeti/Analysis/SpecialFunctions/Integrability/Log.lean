/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Integral.Prod.Swap

/-!
# Integrability of logarithms

On a finite-dimensional real normed space with an additive Haar measure, every natural power
`x ↦ (log ‖x‖) ^ k` is locally integrable. Its only singularity is at the origin, where it is
dominated by a multiple of `‖x‖ ^ (-1 / 2)`, which is locally integrable in every positive
dimension. In the plane, for `k = 1`, this is the local integrability of the logarithmic
fundamental solution of the Laplacian. On the real line it says that `t ↦ (log t) ^ k` is interval
integrable, as needed for the logarithmic radial integrals defining the polylogarithms.

The principal complex logarithm of a real-meromorphic function `f : ℝ → ℂ` is interval integrable,
even across zeros and poles of `f`: its real part is Mathlib's interval integrable `log ‖f‖` and its
imaginary part is bounded by `π`.

On the half-line `[1, ∞)` the iterated logarithm `t ↦ log (log t)` is locally integrable as well:
its singularity at `t = 1` is integrable, by Mathlib's `Real.integrableOn_log_log_mul_rpow`. This
is the integrability that Abelian arguments against `log log t` need, as in Mertens' theorems.

Near the origin, for `R < c`, every power of the radial profile `log log (c / r)` is integrable on
`(0, R)`, since `|log log (c / r)|` grows at most like `|log r|`, and so is
`(r (log (c / r))^p)⁻¹` for `p > 1`, the derivative of `r ↦ ((p - 1) (log (c / r))^(p - 1))⁻¹`,
which is continuous on `[0, R]`. For `p ≤ 1` and `0 < R < c` it is not integrable on `(0, R)`:
near the origin it dominates `(r log (c / r))⁻¹`, the derivative of `-log log (c / r)`, and
`log log (c / r) → ∞` as `r → 0⁺`. Against the planar polar weight `r dr` these give the radial
integrals behind the unbounded `W^{1,2}` functions `log log (c / ‖z‖)` of the plane: the square
of the profile and the square of its derivative `-(r log (c / r))⁻¹`. These functions are
not essentially bounded: for `c ≠ 0`, on any normed group and against a measure positive on
nonempty open sets and null on points, no function equal to `log log (c / ‖x‖)` almost everywhere
near the origin lies in `L^∞`.

At the borderline `p = 1` integrability fails: `(r (1 - log r))⁻¹` is not interval integrable on
`[0, 1]`, since `-log (1 - log r)` is an antiderivative that tends to `-∞` as `r → 0⁺`. This is
Osgood's condition `∫₀¹ dr / ℓ(r) = ∞` for the log-Lipschitz modulus `ℓ(r) = r (1 - log r)`,
which makes integral curves of log-Lipschitz fields unique.

For a real measure, a finite second moment implies integrability of `log (x² + 1)`.
For a finite measure, that logarithmic moment suffices for integrability of the regularized
kernel `log (x² + t²) / 2` at nonzero height. Taking the absolute-value pushforward of a real
measure preserves integrability and the integral of the real logarithm.

The pair logarithm `log ‖x - y‖` on a seminormed group is symmetric, so its integrability and
integral against `μ ⊗ ν` and `ν ⊗ μ` agree. Against `ρ ⊗ ρ` for a nonnegative combination
`ρ = a • μ + b • ν` it is integrable when it is against `μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`, and its
integral is then the quadratic form in `a` and `b` with these three integrals as coefficients.

A continuous nowhere-vanishing function `g` on a second-countable space with `g → 1` at infinity
has integrable logarithm whenever `1 - g` is integrable, since `|log g| ≤ 2 |1 - g|` where
`g ≥ 1 / 2`.

On the whole real line, `(1 + |y|)⁻²` stays integrable after multiplication by
`1 + log (|y| + 2)`, since `log (|y| + 2) ≤ 2 (1 + |y|) ^ (1/2)` and `(1 + |y|) ^ (-3/2)` is
integrable. Consequently a function `H` with `(1 + |y|)² ‖H y‖ ≤ B` almost everywhere is
integrable, and so is its product with a factor `a` of logarithmic growth
`‖a y‖ ≤ A (1 + log (|y| + 2))`. This is the shape of the integrands along a vertical line in
contour arguments for L-functions: a Mellin transform decaying like `|Im s|⁻²` against a
logarithmic derivative of a gamma factor.

## Main declarations

* `TauCeti.locallyIntegrable_log_norm_pow`: `x ↦ (log ‖x‖) ^ k` is locally integrable.
* `TauCeti.locallyIntegrable_log_norm`: `x ↦ log ‖x‖` is locally integrable.
* `Bornology.IsBounded.memLp_log_norm_restrict`: `x ↦ log ‖x‖` belongs to every finite `Lᵖ`
  space on a bounded set.
* `TauCeti.integrable_log_norm_sub_of_notMem`: the log kernel is integrable against a finite
  measure when the pole lies outside a compact carrier.
* `TauCeti.locallyIntegrable_log_norm_sub`, `TauCeti.locallyIntegrable_log_norm_sub_right`: the
  translated kernels `w ↦ log ‖z - w‖` and `w ↦ log ‖w - z‖` are locally integrable.
* `ContinuousOn.locallyIntegrableOn_of_tendsto_sub_log`: a function that is continuous off `p` with
  a logarithmic singularity at `p` is locally integrable; `ContinuousOn.update_sub_log_norm_sub` is
  the continuity of the function without its logarithm.
* `TauCeti.integrableOn_closedBall_log_norm_sub`, `TauCeti.integrableOn_ball_log_norm_sub`: the
  translated kernel is integrable on every closed and open ball.
* `TauCeti.intervalIntegrable_log_pow`: `t ↦ (log t) ^ k` is interval integrable.
* `TauCeti.integrable_log_abs_sub_restrict_Icc_prod`: `(x, y) ↦ log |x - y|` is integrable
  on bounded rectangles.
* `MeromorphicOn.intervalIntegrable_clog`: `t ↦ Log (f t)` is interval integrable for
  real-meromorphic `f : ℝ → ℂ`; `AnalyticOnNhd.intervalIntegrable_clog` is the analytic case.
* `TauCeti.locallyIntegrableOn_log_log`: `t ↦ log (log t)` is locally integrable on `[1, ∞)`.
* `TauCeti.integrableOn_log_log_const_div_pow`: `(log log (c / r))^k` is integrable on `(0, R)`.
* `TauCeti.integrableOn_inv_mul_log_const_div_rpow`: `(r (log (c / r))^p)⁻¹`, `p > 1`, is
  integrable on `(0, R)`.
* `TauCeti.not_integrableOn_inv_mul_log_const_div_rpow`,
  `TauCeti.integrableOn_inv_mul_log_const_div_rpow_iff`: for `0 < R < c` it is integrable on
  `(0, R)` exactly when `p > 1`.
* `TauCeti.integrableOn_mul_log_log_const_div_pow`,
  `TauCeti.integrableOn_mul_inv_mul_log_const_div_sq`: the planar radial integrands
  `r (log log (c / r))^k` and `r (r log (c / r))⁻²` are integrable on `(0, R)`.
* `TauCeti.not_memLp_top_of_ae_eq_log_log`: a function equal almost everywhere near the origin to
  `log log (c / ‖x‖)` is not in `L^∞`.
* `TauCeti.not_intervalIntegrable_mul_one_sub_log_inv`: `(r (1 - log r))⁻¹` is not interval
  integrable on `[0, 1]` (Osgood's condition for the log-Lipschitz modulus).
* `MeasureTheory.integrable_log_sq_add_one`: a finite second moment implies integrability of
  `log (x² + 1)`.
* `MeasureTheory.integrable_log_sq_add_one_iff_integrable_posLog`: for a finite real measure,
  integrability of `log (x² + 1)` is equivalent to integrability of `Real.posLog`.
* `MeasureTheory.integrable_half_log_add_sq`: a finite measure with integrable `log (x² + 1)`
  integrates the regularized logarithmic kernel at each nonzero height.
* `MeasureTheory.Measure.integrable_log_map_abs_iff`, `MeasureTheory.Measure.integral_log_map_abs`:
  integrability and the integral of `Real.log` are invariant under the absolute-value pushforward.
* `TauCeti.integral_log_norm_sub_prod_swap`, `TauCeti.integrable_log_norm_sub_prod_swap_iff`: the
  pair logarithm is symmetric under swapping the factors of a product measure. On `ℝ` these are
  `MeasureTheory.integral_log_abs_sub_prod_swap` and
  `MeasureTheory.integrable_log_abs_sub_prod_swap_iff`.
* `TauCeti.integrable_log_norm_sub_smul_add_smul_prod`,
  `TauCeti.integral_log_norm_sub_smul_add_smul_prod`: the pair logarithm against the square of a
  combination `a • μ + b • ν`, as a quadratic form in `a` and `b`. On `ℝ` these are
  `MeasureTheory.integrable_log_abs_sub_smul_add_smul_prod` and
  `MeasureTheory.integral_log_abs_sub_smul_add_smul_prod`.
* `TauCeti.integrable_log_of_integrable_one_sub`: a continuous nowhere-vanishing `g` with `g → 1`
  at infinity and `1 - g` integrable has integrable `log g`.
* `TauCeti.integrable_one_add_log_div_one_add_abs_sq`: `(1 + log (|y| + 2)) / (1 + |y|)²` is
  integrable on `ℝ`.
* `TauCeti.integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le`: a product
  `a y * H y` with `‖a y‖ ≤ A (1 + log (|y| + 2))` and `(1 + |y|)² ‖H y‖ ≤ B` almost everywhere is
  integrable.
* `TauCeti.integrable_of_one_add_abs_sq_mul_norm_le`: a function `H` with
  `(1 + |y|)² ‖H y‖ ≤ B` almost everywhere is integrable.
* `Real.intervalIntegrable_log_abs_cos_sub_cos`: `θ ↦ log |cos φ - cos θ|` is interval
  integrable, as the logarithm of the norm of a real-analytic function.

## References

* L. C. Evans, *Partial Differential Equations*, §5.6.3 (the example `log log (1 / |x|)` of an
  unbounded `W^{1,n}` function).
-/

public section

namespace TauCeti

section PairLogarithm

open MeasureTheory
open scoped NNReal

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] {μ ν : Measure E}

/-- The pair logarithm `log ‖x - y‖` has the same integral against `ν ⊗ μ` as against `μ ⊗ ν`. -/
theorem integral_log_norm_sub_prod_swap [SFinite μ] [SFinite ν] :
    ∫ z : E × E, Real.log ‖z.1 - z.2‖ ∂ν.prod μ = ∫ z : E × E, Real.log ‖z.1 - z.2‖ ∂μ.prod ν :=
  integral_prod_swap_comp_sub (f := fun t : E ↦ Real.log ‖t‖) (fun t ↦ by simp only [norm_neg]) μ ν

/-- The pair logarithm `log ‖x - y‖` is integrable against `ν ⊗ μ` exactly when it is
integrable against `μ ⊗ ν`. -/
theorem integrable_log_norm_sub_prod_swap_iff [SFinite μ] [SFinite ν] :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod μ) ↔
      Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν) := by
  rw [← integrable_swap_iff]
  refine integrable_congr (ae_of_all _ fun z ↦ ?_)
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [norm_sub_rev]

/-- For measures `μ` and `ν` on a seminormed group whose pair logarithms are integrable against
`μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`, the pair logarithm is integrable against `ρ ⊗ ρ` for every
nonnegative combination `ρ = a • μ + b • ν`. -/
theorem integrable_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) ((a • μ + b • ν).prod (a • μ + b • ν)) := by
  have hνμ := integrable_log_norm_sub_prod_swap_iff.2 hμν
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right]
  exact ((hμ.smul_measure_nnreal.add_measure
    hνμ.smul_measure_nnreal).smul_measure_nnreal).add_measure
      ((hμν.smul_measure_nnreal.add_measure hν.smul_measure_nnreal).smul_measure_nnreal)

/-- **The logarithmic energy of a combination.** For measures `μ` and `ν` on a seminormed group
whose pair logarithms are integrable against `μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`, the double integral of
`log ‖x - y‖` against `ρ ⊗ ρ` for `ρ = a • μ + b • ν` is the quadratic form
`a² ∫∫ log ‖x - y‖ dμ dμ + 2 a b ∫∫ log ‖x - y‖ dμ dν + b² ∫∫ log ‖x - y‖ dν dν`. -/
theorem integral_log_norm_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod μ))
    (hν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (ν.prod ν))
    (hμν : Integrable (fun z : E × E ↦ Real.log ‖z.1 - z.2‖) (μ.prod ν)) (a b : ℝ≥0) :
    ∫ z, Real.log ‖z.1 - z.2‖ ∂(a • μ + b • ν).prod (a • μ + b • ν) =
      a ^ 2 * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod μ) +
        2 * a * b * (∫ z, Real.log ‖z.1 - z.2‖ ∂μ.prod ν) +
          b ^ 2 * ∫ z, Real.log ‖z.1 - z.2‖ ∂ν.prod ν := by
  set f : E × E → ℝ := fun z ↦ Real.log ‖z.1 - z.2‖
  have hνμ := integrable_log_norm_sub_prod_swap_iff.2 hμν
  -- The square of the combination, grouped by the second factor.
  have hprod : (a • μ + b • ν).prod (a • μ + b • ν) =
      a • (a • μ.prod μ + b • ν.prod μ) + b • (a • μ.prod ν + b • ν.prod ν) := by
    simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right]
  -- The integral against a nonnegative combination of two measures.
  have hcomb {κ₁ κ₂ : Measure (E × E)} (h₁ : Integrable f κ₁) (h₂ : Integrable f κ₂)
      (c d : ℝ≥0) : ∫ z, f z ∂(c • κ₁ + d • κ₂) = c * ∫ z, f z ∂κ₁ + d * ∫ z, f z ∂κ₂ := by
    rw [integral_add_measure h₁.smul_measure_nnreal h₂.smul_measure_nnreal]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rw [hprod, hcomb (hμ.smul_measure_nnreal.add_measure hνμ.smul_measure_nnreal)
      (hμν.smul_measure_nnreal.add_measure hν.smul_measure_nnreal),
    hcomb hμ hνμ, hcomb hμν hν, integral_log_norm_sub_prod_swap (μ := μ) (ν := ν)]
  ring

end PairLogarithm

end TauCeti

namespace MeasureTheory

namespace Measure

/-- Taking the absolute-value pushforward preserves integrability of the real logarithm. -/
@[simp]
theorem integrable_log_map_abs_iff (μ : Measure ℝ) :
    Integrable Real.log (μ.map abs) ↔ Integrable Real.log μ := by
  have hlog : Real.log ∘ abs = Real.log := funext Real.log_abs
  rw [integrable_map_measure Real.measurable_log.aestronglyMeasurable
    continuous_abs.measurable.aemeasurable, hlog]

/-- The logarithmic integral is invariant under the absolute-value pushforward. -/
@[simp]
theorem integral_log_map_abs (μ : Measure ℝ) :
    (∫ x, Real.log x ∂μ.map abs) = ∫ x, Real.log x ∂μ := by
  simpa only [Function.comp_apply, Real.log_abs] using
    (integral_map (μ := μ) continuous_abs.measurable.aemeasurable
      Real.measurable_log.aestronglyMeasurable)

end Measure

variable {μ : Measure ℝ}

/-- A finite second moment implies integrability of the nonnegative logarithm of one plus
the square. -/
theorem integrable_log_sq_add_one (h : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ := by
  refine h.mono ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hle := Real.log_le_sub_one_of_pos hpos
  have hnonneg := Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (sq_nonneg x)]
  linarith

/-- A finite first moment implies integrability of the nonnegative logarithm `log (1 + |x|)`. -/
theorem integrable_log_one_add_abs (h : Integrable (fun x : ℝ ↦ x) μ) :
    Integrable (fun x ↦ Real.log (1 + |x|)) μ := by
  refine h.mono ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |x|)
  have hnonneg := Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg x))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_eq_abs]
  linarith

section PairLogarithm

open scoped NNReal

variable {ν : Measure ℝ}

/-- The pair logarithm `log |x - y|` has the same integral against `ν ⊗ μ` as against `μ ⊗ ν`. -/
theorem integral_log_abs_sub_prod_swap [SFinite μ] [SFinite ν] :
    ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂ν.prod μ = ∫ z : ℝ × ℝ, Real.log |z.1 - z.2| ∂μ.prod ν := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integral_log_norm_sub_prod_swap (μ := μ) (ν := ν)

/-- The pair logarithm `log |x - y|` is integrable against `ν ⊗ μ` exactly when it is
integrable against `μ ⊗ ν`. -/
theorem integrable_log_abs_sub_prod_swap_iff [SFinite μ] [SFinite ν] :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod μ) ↔
      Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integrable_log_norm_sub_prod_swap_iff (μ := μ) (ν := ν)

/-- For measures `μ` and `ν` on `ℝ` whose pair logarithms are integrable against `μ ⊗ μ`,
`ν ⊗ ν` and `μ ⊗ ν`, the pair logarithm is integrable against `ρ ⊗ ρ` for every nonnegative
combination `ρ = a • μ + b • ν`. -/
theorem integrable_log_abs_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) (a b : ℝ≥0) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) ((a • μ + b • ν).prod (a • μ + b • ν)) := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integrable_log_norm_sub_smul_add_smul_prod (μ := μ) (ν := ν)
      (by simpa only [Real.norm_eq_abs] using hμ) (by simpa only [Real.norm_eq_abs] using hν)
      (by simpa only [Real.norm_eq_abs] using hμν) a b

/-- **The logarithmic energy of a combination.** For measures `μ` and `ν` on `ℝ` whose pair
logarithms are integrable against `μ ⊗ μ`, `ν ⊗ ν` and `μ ⊗ ν`, the double integral of
`log |x - y|` against `ρ ⊗ ρ` for `ρ = a • μ + b • ν` is the quadratic form
`a² ∫∫ log |x - y| dμ dμ + 2 a b ∫∫ log |x - y| dμ dν + b² ∫∫ log |x - y| dν dν`. -/
theorem integral_log_abs_sub_smul_add_smul_prod [SFinite μ] [SFinite ν]
    (hμ : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod μ))
    (hν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (ν.prod ν))
    (hμν : Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|) (μ.prod ν)) (a b : ℝ≥0) :
    ∫ z, Real.log |z.1 - z.2| ∂(a • μ + b • ν).prod (a • μ + b • ν) =
      a ^ 2 * (∫ z, Real.log |z.1 - z.2| ∂μ.prod μ) +
        2 * a * b * (∫ z, Real.log |z.1 - z.2| ∂μ.prod ν) +
          b ^ 2 * ∫ z, Real.log |z.1 - z.2| ∂ν.prod ν := by
  simpa only [Real.norm_eq_abs] using
    TauCeti.integral_log_norm_sub_smul_add_smul_prod (μ := μ) (ν := ν)
      (by simpa only [Real.norm_eq_abs] using hμ) (by simpa only [Real.norm_eq_abs] using hν)
      (by simpa only [Real.norm_eq_abs] using hμν) a b

end PairLogarithm

variable [IsFiniteMeasure μ]

/-- For a finite real measure, integrability of `log (x² + 1)` is equivalent to integrability
of the positive part of the logarithm. -/
theorem integrable_log_sq_add_one_iff_integrable_posLog :
    Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ ↔ Integrable Real.posLog μ := by
  constructor
  · intro h
    refine h.mono Real.continuous_posLog.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hle := Real.posLog_le_log_one_add (sq_nonneg x)
    rw [Real.posLog_pow, Nat.cast_two, add_comm] at hle
    rw [Real.norm_of_nonneg Real.posLog_nonneg,
      Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x)))]
    linarith [Real.posLog_nonneg (x := x)]
  · intro h
    refine ((h.const_mul 2).add (integrable_const (Real.log 2))).mono
      ((Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hle := Real.log_one_add_le_posLog (x := x ^ 2)
    rw [Real.posLog_pow, Nat.cast_two, add_comm 1] at hle
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_left (sq_nonneg x))),
      Real.norm_of_nonneg
        (add_nonneg (mul_nonneg zero_le_two Real.posLog_nonneg) (Real.log_nonneg one_le_two))]
    exact hle

/-- For a finite measure with integrable `log (x² + 1)`, the regularized kernel
`log (x² + η²) / 2` is integrable at every nonzero height `η`. -/
theorem integrable_half_log_add_sq (hlog : Integrable (fun x ↦ Real.log (x ^ 2 + 1)) μ)
    {η : ℝ} (hη : η ≠ 0) :
    Integrable (fun x ↦ Real.log (x ^ 2 + η ^ 2) / 2) μ := by
  refine (hlog.add (integrable_const |Real.log (η ^ 2)|)).mono
    (by fun_prop : Measurable (fun x : ℝ ↦ Real.log (x ^ 2 + η ^ 2) / 2)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < x ^ 2 + η ^ 2 := by positivity
  have hlo := Real.log_le_log (by positivity : 0 < η ^ 2)
    (le_add_of_nonneg_left (sq_nonneg x) : η ^ 2 ≤ x ^ 2 + η ^ 2)
  have hhi := Real.log_le_log hpos (y := (x ^ 2 + 1) * max 1 (η ^ 2)) (by
    calc
      x ^ 2 + η ^ 2 ≤ x ^ 2 * max 1 (η ^ 2) + max 1 (η ^ 2) :=
        add_le_add (le_mul_of_one_le_right (sq_nonneg _) (le_max_left _ _)) (le_max_right _ _)
      _ = _ := by ring)
  rw [Real.log_mul (by positivity) (by positivity)] at hhi
  have hmax : Real.log (max 1 (η ^ 2)) ≤ |Real.log (η ^ 2)| := by
    rcases le_total 1 (η ^ 2) with h | h
    · rw [max_eq_right h]
      exact le_abs_self _
    · simp [max_eq_left h]
  have hx : 0 ≤ Real.log (x ^ 2 + 1) := Real.log_nonneg (by nlinarith [sq_nonneg x])
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg hx (abs_nonneg _))]
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (η ^ 2)), abs_nonneg (Real.log (η ^ 2))],
    by linarith [abs_nonneg (Real.log (η ^ 2))]⟩

end MeasureTheory

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

/-- On a finite-dimensional real normed space with an additive Haar measure, every natural power
`x ↦ (log ‖x‖) ^ k` is locally integrable. -/
theorem locallyIntegrable_log_norm_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (k : ℕ) :
    LocallyIntegrable (fun x : E ↦ Real.log ‖x‖ ^ k) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simpa [norm_of_subsingleton] using locallyIntegrable_const (μ := μ) ((0 : ℝ) ^ k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using locallyIntegrable_const (μ := μ) (1 : ℝ)
  -- With `ε = 1 / (2 k)` we have `|log ‖x‖| ≤ ‖x‖ ^ (-ε) / ε + ‖x‖`, hence
  -- `|log ‖x‖| ^ k ≤ 2 ^ (k - 1) * ((2 k) ^ k * ‖x‖ ^ (-1 / 2) + ‖x‖ ^ k)`.
  set ε : ℝ := 1 / (2 * k) with hε_def
  have hε : 0 < ε := by positivity
  have hpow : LocallyIntegrable
      (fun x : E ↦ 2 ^ (k - 1) * (2 * k : ℝ) ^ k * ‖x‖ ^ (-(1 / 2 : ℝ))) μ :=
    locallyIntegrable_of_norm_le_rpow (C := 2 ^ (k - 1) * (2 * k : ℝ) ^ k) (α := 1 / 2)
      Module.finrank_pos
      (by linarith [(Nat.one_le_cast (α := ℝ)).2 (Module.finrank_pos (R := ℝ) (M := E))])
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (by positivity)])
      (by fun_prop : Measurable _).aestronglyMeasurable
  have hpoly : LocallyIntegrable (fun x : E ↦ 2 ^ (k - 1) * ‖x‖ ^ k) μ :=
    (by fun_prop : Continuous fun x : E ↦ (2 : ℝ) ^ (k - 1) * ‖x‖ ^ k).locallyIntegrable
  refine (hpow.add hpoly).mono
    (by fun_prop : Measurable fun x : E ↦ Real.log ‖x‖ ^ k).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have hx := norm_nonneg x
  have hlog : |Real.log ‖x‖| ≤ ‖x‖ ^ (-ε) / ε + ‖x‖ := by
    have hlow := Real.neg_rpow_div_le_log hx hε
    rw [neg_div] at hlow
    rw [abs_le]
    constructor <;> linarith [Real.log_le_self hx, div_nonneg (Real.rpow_nonneg hx (-ε)) hε.le]
  have hrpow : (‖x‖ ^ (-ε) / ε) ^ k = (2 * k : ℝ) ^ k * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [div_pow, ← Real.rpow_natCast (‖x‖ ^ (-ε)) k, ← Real.rpow_mul hx, hε_def, one_div,
      inv_pow, div_inv_eq_mul, mul_comm]
    congr 2
    field_simp
  rw [norm_pow, Real.norm_eq_abs, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  calc |Real.log ‖x‖| ^ k ≤ (‖x‖ ^ (-ε) / ε + ‖x‖) ^ k := pow_le_pow_left₀ (abs_nonneg _) hlog k
    _ ≤ 2 ^ (k - 1) * ((‖x‖ ^ (-ε) / ε) ^ k + ‖x‖ ^ k) := add_pow_le (by positivity) hx k
    _ = _ := by rw [hrpow]; ring

/-- On a bounded set, the logarithm of the norm belongs to every finite `Lᵖ` space. -/
theorem _root_.Bornology.IsBounded.memLp_log_norm_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {K : Set E}
    (hK : Bornology.IsBounded K) {q : ℝ≥0∞} (hqtop : q ≠ ∞) :
    MemLp (fun x : E ↦ Real.log ‖x‖) q (μ.restrict K) := by
  have hint (k : ℕ) :
      Integrable (fun x : E ↦ Real.log ‖x‖ ^ k) (μ.restrict (closure K)) :=
    (locallyIntegrable_log_norm_pow k).integrableOn_isCompact hK.isCompact_closure
  have hmem : MemLp (fun x : E ↦ Real.log ‖x‖) q (μ.restrict (closure K)) := by
    simpa using memLp_pow_of_forall_integrable_pow (fun x _ _ ↦ norm_pow x _) hqtop hint 1
  exact hmem.mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- The singular part of the logarithmic kernel is square integrable over the whole space.
It is supported on the closed unit ball. -/
theorem memLp_two_posLog_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] : MemLp (fun z : E ↦ Real.posLog ‖z‖⁻¹) 2 μ := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).2
  have hloc := locallyIntegrable_log_norm_pow (E := E) (μ := μ) 2
  have h := hloc.integrableOn_isCompact (isCompact_closedBall 0 1)
  rw [← integrable_indicator_iff measurableSet_closedBall] at h
  convert h using 1
  funext z
  rw [Real.posLog_apply, Real.log_inv]
  by_cases hz : ‖z‖ ≤ 1
  · rw [Set.indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using hz),
      max_eq_right (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) hz)), neg_sq]
  · rw [Set.indicator_of_notMem (by simpa [Metric.mem_closedBall, dist_zero_right] using hz),
      max_eq_left (neg_nonpos.mpr (Real.log_nonneg (le_of_not_ge hz))), zero_pow (by decide)]

/-- On a finite-dimensional real normed space with an additive Haar measure, `x ↦ log ‖x‖` is
locally integrable. -/
theorem locallyIntegrable_log_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] :
    LocallyIntegrable (fun x : E ↦ Real.log ‖x‖) μ := by
  simpa using locallyIntegrable_log_norm_pow (μ := μ) 1

/-- The logarithmic kernel is integrable at every point outside a compact carrier. -/
theorem integrable_log_norm_sub_of_notMem {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {z : E} (hz : z ∉ K) : Integrable (fun w ↦ Real.log ‖z - w‖) μ := by
  have hc : ContinuousOn (fun w ↦ Real.log ‖z - w‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn.log fun w hw ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem hw hz).symm)
  exact TauCeti.integrable_of_continuousOn_of_measure_compl_eq_zero hK hμ hc

/-- On a finite-dimensional real normed space with an additive Haar measure, the logarithmic
kernel `w ↦ log ‖z - w‖` with pole `z`, the integrand of logarithmic potentials, is locally
integrable. -/
theorem locallyIntegrable_log_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (z : E) :
    LocallyIntegrable (fun w : E ↦ Real.log ‖z - w‖) μ :=
  locallyIntegrable_log_norm.comp_sub_left z

/-- On a finite-dimensional real normed space with an additive Haar measure, the function
`w ↦ log ‖w - z‖`, with its singularity at `z`, is locally integrable. -/
theorem locallyIntegrable_log_norm_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (z : E) :
    LocallyIntegrable (fun w : E ↦ Real.log ‖w - z‖) μ := by
  simpa only [norm_sub_rev z] using locallyIntegrable_log_norm_sub (μ := μ) z

/-- Removing the logarithm from a function `u` on a set `s` with a logarithmic singularity at `p`,
and filling in the limit at `p`, gives a function continuous on `s`. The limit is taken within
`s \ {p}`, so `p` may be a boundary point of `s`. -/
theorem _root_.ContinuousOn.update_sub_log_norm_sub {E F : Type*} [NormedAddCommGroup E]
    [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {s : Set E} {p : E}
    {c b : F} (hu : ContinuousOn u (s \ {p}))
    (hlog : Tendsto (fun x ↦ u x - Real.log ‖x - p‖ • c) (𝓝[s \ {p}] p) (𝓝 b)) :
    ContinuousOn (Function.update (fun x ↦ u x - Real.log ‖x - p‖ • c) p b) s := by
  refine continuousOn_update_iff.2 ⟨hu.sub (ContinuousOn.smul (fun x hx ↦ ?_) continuousOn_const),
    fun _ ↦ hlog⟩
  exact ((continuous_id.sub continuous_const).norm.continuousAt.log
    (norm_ne_zero_iff.2 (sub_ne_zero.2 hx.2))).continuousWithinAt

/-- On a finite-dimensional real normed space with an additive Haar measure, a function that is
continuous on a measurable set `s` off a point `p` and has a logarithmic singularity at `p` is
locally integrable on `s`. The limit is taken within `s \ {p}`, so `p` may be a boundary point of
`s`. -/
theorem _root_.ContinuousOn.locallyIntegrableOn_of_tendsto_sub_log {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {s : Set E} {p : E} {c b : F} (hu : ContinuousOn u (s \ {p}))
    (hs : MeasurableSet s)
    (hlog : Tendsto (fun x ↦ u x - Real.log ‖x - p‖ • c) (𝓝[s \ {p}] p) (𝓝 b)) :
    LocallyIntegrableOn u s μ := by
  classical
  cases subsingleton_or_nontrivial E
  · exact continuous_of_discreteTopology.continuousOn.locallyIntegrableOn hs
  have hl : LocallyIntegrable (fun x ↦ Real.log ‖x - p‖ • c) μ :=
    fun x ↦ (locallyIntegrable_log_norm_sub_right p x).imp fun _ h ↦ ⟨h.1, h.2.smul_const c⟩
  refine (((hu.update_sub_log_norm_sub hlog).locallyIntegrableOn hs).add
    (hl.locallyIntegrableOn _)).congr ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton p)] with x hx
  simp [Function.update_of_ne hx]

/-- On a finite-dimensional real normed space with an additive Haar measure, the logarithmic
kernel `w ↦ log ‖z - w‖` is integrable on every closed ball. -/
theorem integrableOn_closedBall_log_norm_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (z x : E) (r : ℝ) :
    IntegrableOn (fun w : E ↦ Real.log ‖z - w‖) (Metric.closedBall x r) μ :=
  (locallyIntegrable_log_norm_sub z).integrableOn_isCompact (isCompact_closedBall x r)

/-- On a finite-dimensional real normed space with an additive Haar measure, the logarithmic
kernel `w ↦ log ‖z - w‖` is integrable on every open ball. -/
theorem integrableOn_ball_log_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (z x : E) (r : ℝ) :
    IntegrableOn (fun w : E ↦ Real.log ‖z - w‖) (Metric.ball x r) μ :=
  (integrableOn_closedBall_log_norm_sub z x r).mono_set Metric.ball_subset_closedBall

/-- Every natural power `t ↦ (log t) ^ k` of the real logarithm is interval integrable on every
interval. For `k = 1` this is Mathlib's `intervalIntegrable_log'`. -/
theorem intervalIntegrable_log_pow (k : ℕ) {a b : ℝ} :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ k) volume a b := by
  simpa [Real.norm_eq_abs, Real.log_abs] using
    ((locallyIntegrable_log_norm_pow (E := ℝ) (μ := volume) k).integrableOn_isCompact
      (isCompact_uIcc (a := a) (b := b))).intervalIntegrable

/-- The logarithmic interaction `(x, y) ↦ log |x - y|` is Lebesgue integrable on every
product of two closed bounded real intervals. -/
theorem integrable_log_abs_sub_restrict_Icc_prod (a b c d : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ Real.log |z.1 - z.2|)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc c d)
  let g := (Set.Icc (a - d) (b - c)).indicator Real.log
  have hgOn : IntegrableOn Real.log (Set.Icc (a - d) (b - c)) volume := by
    simpa only [Real.norm_eq_abs, Real.log_abs] using
      (locallyIntegrable_log_norm (E := ℝ) (μ := volume)).integrableOn_isCompact
        (isCompact_Icc (a := a - d) (b := b - c))
  have hg : Integrable g volume := hgOn.integrable_indicator measurableSet_Icc
  have hprod : Integrable (fun z : ℝ × ℝ ↦ g z.2) (ν.prod volume) := hg.comp_snd ν
  have hsub : Integrable (fun z : ℝ × ℝ ↦ g (z.1 - z.2)) (volume.prod ν) :=
    ((measurePreserving_prod_sub_swap volume ν).integrable_comp hprod.aestronglyMeasurable).mpr
      hprod
  refine (hsub.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
  rcases hz with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  have hz' : z.1 - z.2 ∈ Set.Icc (a - d) (b - c) :=
    ⟨sub_le_sub hx₁ hy₂, sub_le_sub hx₂ hy₁⟩
  simp only [g, Set.indicator_of_mem hz', Real.log_abs]

/-- The principal complex logarithm of a real-meromorphic function `f : ℝ → ℂ` is interval
integrable, even across zeros and poles of `f`: its real part `log ‖f‖` has only integrable
logarithmic singularities, and its imaginary part `arg f` is bounded by `π`. -/
theorem _root_.MeromorphicOn.intervalIntegrable_clog {f : ℝ → ℂ} {a b : ℝ}
    (hf : MeromorphicOn f (Set.uIcc a b)) :
    IntervalIntegrable (fun t ↦ Complex.log (f t)) volume a b := by
  -- `f` is continuous off the countable, hence null, set `S` of its non-analytic points.
  set S := {t | AnalyticAt ℝ f t}ᶜ ∩ Set.uIcc a b
  have hS : S.Countable := hf.countable_compl_analyticAt_inter
  have hcont : ContinuousOn f (Set.uIoc a b \ S) := fun t ht ↦
    (of_not_not fun h ↦ ht.2 ⟨h, Set.uIoc_subset_uIcc ht.1⟩ :
      AnalyticAt ℝ f t).continuousAt.continuousWithinAt
  have hmeas :
      AEStronglyMeasurable (fun t ↦ Complex.log (f t)) (volume.restrict (Set.uIoc a b)) := by
    rw [← Measure.restrict_congr_set (sdiff_null_ae_eq_self (hS.measure_zero volume))]
    exact (Complex.measurable_log.comp_aemeasurable
      (hcont.aemeasurable (measurableSet_uIoc.diff hS.measurableSet))).aestronglyMeasurable
  refine (hf.intervalIntegrable_log_norm.norm.add
    (intervalIntegrable_const (c := Real.pi))).mono_fun' hmeas (.of_forall fun t ↦ ?_)
  calc ‖Complex.log (f t)‖ ≤ |(Complex.log (f t)).re| + |(Complex.log (f t)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ‖Real.log ‖f t‖‖ + Real.pi := by
        rw [Complex.log_re, Complex.log_im, Real.norm_eq_abs]
        gcongr
        exact Complex.abs_arg_le_pi _

/-- The principal complex logarithm of a real-analytic function `f : ℝ → ℂ` is interval
integrable, even across zeros of `f`. This is the analytic case of
`MeromorphicOn.intervalIntegrable_clog`. -/
theorem _root_.AnalyticOnNhd.intervalIntegrable_clog {f : ℝ → ℂ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Set.uIcc a b)) :
    IntervalIntegrable (fun t ↦ Complex.log (f t)) volume a b :=
  hf.meromorphicOn.intervalIntegrable_clog

/-- `t ↦ log (log t)` is locally integrable on `[1, ∞)`: its logarithmic singularity at `t = 1`
is integrable. This lets Abelian integrals `∫_1^∞ t ^ (-s) f(t) dt` treat `log (log t)` like any
other locally integrable weight up to the endpoint `t = 1`. -/
theorem locallyIntegrableOn_log_log :
    LocallyIntegrableOn (fun t : ℝ ↦ Real.log (Real.log t)) (Set.Ici 1) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k hk hkc
  obtain ⟨T, hT⟩ := hkc.isBounded.bddAbove
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.log (Real.log t) * t ^ (-(2 : ℝ)))
      (Set.Icc 1 (max T 1)) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
      (Real.integrableOn_log_log_mul_rpow one_lt_two)).mono_set Set.Icc_subset_Ici_self
  refine ((h2.mul_continuousOn (Real.continuous_rpow_const zero_le_two).continuousOn
    isCompact_Icc).mono_set fun x hx ↦ ⟨hk hx, (hT hx).trans (le_max_left _ _)⟩).congr_fun
    (fun t ht ↦ ?_) hkc.measurableSet
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le (hk ht)
  beta_reduce
  rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]

/-- For `R < c` every power of the radial profile `log log (c / r)` is integrable on `(0, R)`:
there `|log log (c / r)| ≤ |log log (c / R)| + |log c| + |log r|`, and the powers of `log r` are
integrable near the origin. -/
theorem integrableOn_log_log_const_div_pow (k : ℕ) {c R : ℝ} (hR : R < c) :
    IntegrableOn (fun r : ℝ => Real.log (Real.log (c / r)) ^ k) (Set.Ioo 0 R) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [Set.Ioo_eq_empty_of_le hR0]
  obtain ⟨K, hK⟩ : ∃ K, K = |Real.log (Real.log (c / R))| + |Real.log c| := ⟨_, rfl⟩
  have hlog : IntegrableOn (fun r : ℝ => Real.log r ^ k) (Set.Icc 0 R) := by
    simpa [Real.norm_eq_abs, Real.log_abs] using
      (locallyIntegrable_log_norm_pow (E := ℝ) (μ := volume) k).integrableOn_isCompact
        isCompact_Icc
  have hdom : IntegrableOn (fun r : ℝ => 2 ^ (k - 1) * (K ^ k + |Real.log r ^ k|))
      (Set.Icc 0 R) :=
    ((integrableOn_const (by simp)).add hlog.abs).const_mul _
  refine (hdom.mono_set Set.Ioo_subset_Icc_self).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun r ⟨h0, hr⟩ => ?_
  have hc : 0 < c := hR0.trans hR
  set L := Real.log (c / r)
  have hℓ : 0 < Real.log (c / R) := Real.log_div_pos hR0 hR
  have hℓL : Real.log (c / R) ≤ L := Real.log_le_log (div_pos hc hR0)
    (div_le_div_of_nonneg_left hc.le h0 hr.le)
  -- `log (log (c / R)) ≤ log L ≤ L = log c - log r`.
  have hup : Real.log L ≤ |Real.log c| + |Real.log r| := by
    have hLr : L = Real.log c - Real.log r := Real.log_div hc.ne' h0.ne'
    linarith [Real.log_le_self (hℓ.trans_le hℓL).le, le_abs_self (Real.log c),
      neg_abs_le (Real.log r)]
  have hlow : Real.log (Real.log (c / R)) ≤ Real.log L := Real.log_le_log hℓ hℓL
  have habs : |Real.log L| ≤ K + |Real.log r| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log (Real.log (c / R))), abs_nonneg (Real.log c),
      abs_nonneg (Real.log r), abs_nonneg (Real.log (Real.log (c / R)))]
  rw [norm_pow, Real.norm_eq_abs, abs_pow]
  calc |Real.log L| ^ k ≤ (K + |Real.log r|) ^ k := pow_le_pow_left₀ (abs_nonneg _) habs k
    _ ≤ 2 ^ (k - 1) * (K ^ k + |Real.log r| ^ k) :=
      add_pow_le (by rw [hK]; positivity) (abs_nonneg _) k

/-- For `R < c` and `p > 1` the function `(r (log (c / r))^p)⁻¹` is integrable on `(0, R)`: it is
the derivative of `r ↦ ((p - 1) (log (c / r))^(p - 1))⁻¹`, which is continuous on `[0, R]` and
vanishes at `0`. -/
theorem integrableOn_inv_mul_log_const_div_rpow {c R p : ℝ} (hR : R < c) (hp : 1 < p) :
    IntegrableOn (fun r : ℝ => (r * Real.log (c / r) ^ p)⁻¹) (Set.Ioo 0 R) := by
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [Set.Ioo_eq_empty_of_le hR0]
  have hc : 0 < c := hR0.trans hR
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  set G : ℝ → ℝ := fun r => ((p - 1) * Real.log (c / r) ^ (p - 1))⁻¹
  have hcont : ContinuousOn G (Set.Icc 0 R) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | h0
    · -- `G 0 = 0`, and `G r → 0` as `r → 0⁺` because `log (c / r) → ∞`.
      have hG0 : G 0 = 0 := by simp [G, Real.zero_rpow hp1.ne']
      refine ContinuousWithinAt.mono ?_ Set.Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hG0]
      have hL : Filter.Tendsto (fun r : ℝ => Real.log (c / r)) (𝓝[>] 0) Filter.atTop := by
        have h : Filter.Tendsto (fun r : ℝ => Real.log c + -Real.log r) (𝓝[>] 0)
            Filter.atTop :=
          Filter.tendsto_atTop_add_const_left _ _
            (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        rw [Real.log_div hc.ne' hr.ne', sub_eq_add_neg]
      exact (((tendsto_rpow_atTop hp1).comp hL).const_mul_atTop hp1).inv_tendsto_atTop
    · have hL : 0 < Real.log (c / r) := Real.log_div_pos h0 (hr.2.trans_lt hR)
      exact ((((continuousAt_const (y := c)).div continuousAt_id h0.ne').log
        (div_pos hc h0).ne').rpow_const (.inl hL.ne') |>.const_mul (p - 1) |>.inv₀
        (mul_pos hp1 (Real.rpow_pos_of_pos hL _)).ne').continuousWithinAt
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt G ((r * Real.log (c / r) ^ p)⁻¹) r := by
    rintro r ⟨h0, hr⟩
    have hL : 0 < Real.log (c / r) := Real.log_div_pos h0 (hr.trans hR)
    have h := (((Real.hasDerivAt_log_const_div hc.ne' h0.ne').rpow_const
      (p := p - 1) (.inl hL.ne')).const_mul (p - 1)).inv
        (mul_pos hp1 (Real.rpow_pos_of_pos hL _)).ne'
    refine h.congr_deriv ?_
    rw [Real.rpow_sub_one hL.ne' (p - 1), Real.rpow_sub_one hL.ne' p]
    have : 0 < Real.log (c / r) ^ p := by positivity
    field_simp
  exact (intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun r hr =>
    inv_nonneg.2 (mul_nonneg hr.1.le (Real.rpow_nonneg (Real.log_div_pos hr.1
      (hr.2.trans hR)).le _))).mono_set Set.Ioo_subset_Ioc_self

open _root_.Set _root_.Asymptotics in
open scoped _root_.Interval in
/-- For `0 < R < c` and `p ≤ 1` the function `(r (log (c / r))^p)⁻¹` is not integrable on
`(0, R)`. Near the origin `log (c / r) ≥ 1`, so it dominates `(r log (c / r))⁻¹`, which is minus
the derivative of `log log (c / r)`, and `log log (c / r) → ∞` as `r → 0⁺`. -/
theorem not_integrableOn_inv_mul_log_const_div_rpow {c R p : ℝ} (hR0 : 0 < R) (hR : R < c)
    (hp : p ≤ 1) :
    ¬ IntegrableOn (fun r : ℝ => (r * Real.log (c / r) ^ p)⁻¹) (Ioo 0 R) := by
  intro hint
  have hc : 0 < c := hR0.trans hR
  set R' := min R (c / Real.exp 1)
  have hR'0 : 0 < R' := lt_min hR0 (div_pos hc (Real.exp_pos 1))
  have hR'R : R' ≤ R := min_le_left _ _
  -- On `(0, R']` the logarithm `log (c / r)` is at least `1`.
  have hL : ∀ r ∈ Ioc 0 R', 1 ≤ Real.log (c / r) := by
    rintro r ⟨h0, hr⟩
    rw [Real.le_log_iff_exp_le (div_pos hc h0), le_div_iff₀ h0, mul_comm,
      ← le_div_iff₀ (Real.exp_pos 1)]
    exact hr.trans (min_le_right _ _)
  -- So `(r log (c / r))⁻¹ ≤ (r (log (c / r))^p)⁻¹` there, and the former is integrable.
  have h1 : IntervalIntegrable (fun r : ℝ => (r * Real.log (c / r))⁻¹) volume 0 R' := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR'0.le]
    refine (hint.mono_set (Ioo_subset_Ioo_right hR'R)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_
    have hLr := hL r (Ioo_subset_Ioc_self hr)
    have hpos : 0 < r * Real.log (c / r) ^ p := mul_pos hr.1 (by positivity)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (mul_nonneg hr.1.le (by linarith)))]
    refine inv_anti₀ hpos (mul_le_mul_of_nonneg_left ?_ hr.1.le)
    simpa using Real.rpow_le_rpow_of_exponent_le hLr hp
  have hI : [[(0 : ℝ), R']] \ {0} = Ioc 0 R' := by rw [uIcc_of_le hR'0.le, Icc_sdiff_left]
  -- On `(0, R']`, `log log (c / r)` has derivative `-(r log (c / r))⁻¹`.
  have hderiv : ∀ᶠ r in 𝓝[[[0, R']] \ {0}] (0 : ℝ),
      HasDerivAt (fun s ↦ Real.log (Real.log (c / s))) (-(r * Real.log (c / r))⁻¹) r := by
    rw [hI]
    filter_upwards [self_mem_nhdsWithin] with r ⟨hr0, hr⟩
    exact Real.hasDerivAt_log_log_const_div hr0.ne' (hr.trans_lt (hR'R.trans_lt hR)).ne
      (by linarith)
  refine not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton
    (f := fun s ↦ Real.log (Real.log (c / s))) hR'0.ne left_mem_uIcc
    (hderiv.mono fun r hr ↦ hr.differentiableAt) ?_ ?_ h1
  · refine tendsto_norm_atTop_atTop.comp
      ((Real.tendsto_log_log_const_div_nhdsNE_zero hc.ne').mono_left (nhdsWithin_mono _ ?_))
    rw [hI]
    exact fun r hr ↦ hr.1.ne'
  · exact ((isBigO_refl _ _).neg_left).congr' (hderiv.mono fun r hr ↦ hr.deriv.symm)
      EventuallyEq.rfl

/-- **Integrability of `(r (log (c / r))^p)⁻¹` near the origin.** For `0 < R < c` the function
`(r (log (c / r))^p)⁻¹` is integrable on `(0, R)` exactly when `p > 1`. -/
theorem integrableOn_inv_mul_log_const_div_rpow_iff {c R p : ℝ} (hR0 : 0 < R) (hR : R < c) :
    IntegrableOn (fun r : ℝ => (r * Real.log (c / r) ^ p)⁻¹) (Set.Ioo 0 R) ↔ 1 < p :=
  ⟨fun h => not_le.1 fun hp => not_integrableOn_inv_mul_log_const_div_rpow hR0 hR hp h,
    integrableOn_inv_mul_log_const_div_rpow hR⟩

/-- For `R < c` and every `k`, the planar radial integrand `r (log log (c / r))^k` is integrable
on `(0, R)`. This is the radial form of integrability of the `k`-th power of `log log (c / ‖z‖)`
on a disc of radius `R` about the singularity. -/
theorem integrableOn_mul_log_log_const_div_pow (k : ℕ) {c R : ℝ} (hR : R < c) :
    IntegrableOn (fun r : ℝ => r * Real.log (Real.log (c / r)) ^ k) (Set.Ioo 0 R) :=
  IntegrableOn.continuousOn_mul_of_subset continuousOn_id
    (integrableOn_log_log_const_div_pow k hR) isCompact_Icc measurableSet_Ioo
    Set.Ioo_subset_Icc_self

/-- For `R < c` the planar radial integrand `r (r log (c / r))⁻²` is integrable on `(0, R)`. This
is the radial form of square integrability of the gradient of `log log (c / ‖z‖)`. -/
theorem integrableOn_mul_inv_mul_log_const_div_sq {c R : ℝ} (hR : R < c) :
    IntegrableOn (fun r : ℝ => r * ((r * Real.log (c / r))⁻¹) ^ 2) (Set.Ioo 0 R) := by
  refine (integrableOn_inv_mul_log_const_div_rpow hR one_lt_two).congr_fun
    (fun r hr => ?_) measurableSet_Ioo
  have h0 : r ≠ 0 := hr.1.ne'
  simp only [Real.rpow_two]
  field_simp

/-- **`log log (c / ‖x‖)` is not essentially bounded.** On a normed group with a measure `μ` that
is positive on nonempty open sets and vanishes on points, such as an additive Haar measure in
positive dimension, let `c ≠ 0` and let `s` be a neighbourhood of the origin. A function equal
almost everywhere on `s` to `log log (c / ‖x‖)`, which tends to `∞` at the origin, is not in
`L^∞(μ)`. -/
theorem not_memLp_top_of_ae_eq_log_log {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] [NullSingletonClass μ] {f : E → ℝ} {c : ℝ} (hc : c ≠ 0)
    {s : Set E} (hs : s ∈ 𝓝 0) (hf : ∀ᵐ x ∂μ, x ∈ s → f x = Real.log (Real.log (c / ‖x‖))) :
    ¬ MemLp f ∞ μ := by
  intro hmem
  set M := lpNorm f ∞ μ
  -- Near the origin, `log log (c / ‖x‖)` exceeds the essential bound `M`.
  have hlim : Tendsto (fun x : E ↦ Real.log (Real.log (c / ‖x‖))) (𝓝[≠] 0) atTop :=
    (Real.tendsto_log_log_const_div_nhdsNE_zero hc).comp
      ((tendsto_norm_nhdsNE_zero (E := E)).mono_right (nhdsGT_le_nhdsNE 0))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1
    ((hlim.eventually_gt_atTop M).and (eventually_nhdsWithin_of_eventually_nhds hs)))
  -- So almost every point of `ball 0 δ` is the origin, which is impossible.
  have hnull : μ (Metric.ball 0 δ) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hf, ae_le_lpNorm_exponent_top hmem,
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) (0 : E))] with x hfx hM hx0 hx
    obtain ⟨hgt, hxs⟩ := hball x hx hx0
    rw [hfx hxs, Real.norm_eq_abs] at hM
    exact (hgt.trans_le ((le_abs_self _).trans hM)).false
  exact (Metric.measure_ball_pos μ 0 hδ).ne' hnull

open _root_.Real _root_.Filter _root_.Set _root_.Asymptotics in
open scoped _root_.Interval in
/-- **Osgood's condition for the log-Lipschitz modulus.** `∫₀¹ dr / (r (1 - log r)) = ∞`: the
reciprocal of `ℓ(r) = r (1 - log r)` is not interval integrable on `[0, 1]`. The proof applies
Mathlib's criterion
`not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton` to
`log (1 - log r)`, whose derivative is `-(r (1 - log r))⁻¹` on `(0, 1]` and whose norm tends to
`∞` as `r → 0⁺`. -/
theorem not_intervalIntegrable_mul_one_sub_log_inv :
    ¬IntervalIntegrable (fun r : ℝ ↦ (r * (1 - log r))⁻¹) volume 0 1 := by
  have hI : [[(0 : ℝ), 1]] \ {0} = Ioc 0 1 := by rw [uIcc_of_le zero_le_one, Icc_sdiff_left]
  -- On `(0, 1]` the function `log (1 - log r)` has derivative `-(r (1 - log r))⁻¹`.
  have hderiv : ∀ᶠ r in 𝓝[[[0, 1]] \ {0}] (0 : ℝ),
      HasDerivAt (fun r ↦ log (1 - log r)) (-(r * (1 - log r))⁻¹) r := by
    rw [hI]
    filter_upwards [self_mem_nhdsWithin] with r ⟨hr0, hr1⟩
    have hL : 0 < 1 - log r := by linarith [log_nonpos hr0.le hr1]
    convert ((hasDerivAt_log hr0.ne').const_sub 1).log hL.ne' using 1
    rw [mul_inv]
    ring
  refine not_intervalIntegrable_of_tendsto_norm_atTop_of_deriv_isBigO_within_sdiff_singleton
    (f := fun r ↦ log (1 - log r)) zero_ne_one left_mem_uIcc
    (hderiv.mono fun r hr ↦ hr.differentiableAt) ?_ ?_
  · refine tendsto_norm_atTop_atTop.comp (tendsto_log_atTop.comp ?_)
    rw [hI]
    exact tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp
      (tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)))
  · exact ((isBigO_refl _ _).neg_left).congr' (hderiv.mono fun r hr ↦ hr.deriv.symm)
      EventuallyEq.rfl

/-- A continuous nowhere-vanishing real function `g` with `g → 1` at infinity and `1 - g`
integrable has integrable logarithm. Where `g ≥ 1 / 2`, which holds off a compact set,
`|log g| ≤ 2 |1 - g|`; on compact sets `log g` is continuous, hence integrable. -/
theorem integrable_log_of_integrable_one_sub {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [R1Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {g : X → ℝ} (hg : Continuous g)
    (hg₀ : ∀ x, g x ≠ 0) (hglim : Tendsto g (cocompact X) (𝓝 1))
    (hgi : Integrable (fun x ↦ 1 - g x) μ) :
    Integrable (fun x ↦ Real.log (g x)) μ := by
  refine LocallyIntegrable.integrable_of_isBigO_cocompact (hg.log hg₀).locallyIntegrable
    (Asymptotics.IsBigO.of_bound 2 ?_) (hgi.integrableAtFilter _)
  filter_upwards [hglim.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with x hx
  have hpos : 0 < g x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have hinv₂ : (g x)⁻¹ - 1 ≤ 2 * |1 - g x| := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [le_abs_self (1 - g x), abs_nonneg (1 - g x)]
  constructor <;> linarith [neg_abs_le (1 - g x), le_abs_self (1 - g x)]

/-- The majorant `(1 + log (|y| + 2)) / (1 + |y|)²` is integrable on `ℝ`. -/
theorem integrable_one_add_log_div_one_add_abs_sq :
    Integrable fun y : ℝ ↦ (1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2 := by
  have hi : Integrable fun y : ℝ ↦ (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (by norm_num)
  refine (hi.const_mul 3).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hsqrt : 1 ≤ (1 + |y|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
  -- `log (|y| + 2) = log ((1 + |y|) + 1) ≤ 2 (1 + |y|) ^ (1/2)`.
  have hlog : Real.log (|y| + 2) ≤ (1 + |y|) ^ (1 / 2 : ℝ) / (1 / 2) := by
    simpa only [show 1 + |y| + 1 = |y| + 2 by ring] using
      Real.log_add_one_le_rpow_div (x := 1 + |y|) (ε := 1 / 2) (by positivity) (by norm_num)
        (by norm_num)
  have hpow : (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) * (1 + |y|) ^ 2 = (1 + |y|) ^ (1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    norm_num
  have hlog0 : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_iff₀ (by positivity), mul_assoc, hpow]
  linarith

/-- A product `a y * H y`, with `a` of logarithmic growth `‖a y‖ ≤ A (1 + log (|y| + 2))` and
`H` of quadratic decay `(1 + |y|)² ‖H y‖ ≤ B`, both almost everywhere, is integrable on `ℝ`. -/
theorem integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le {𝕜 : Type*}
    [NonUnitalNormedRing 𝕜] {a H : ℝ → 𝕜} (ha : AEStronglyMeasurable a)
    (hH : AEStronglyMeasurable H) {A B : ℝ} (hA : ∀ᵐ y, ‖a y‖ ≤ A * (1 + Real.log (|y| + 2)))
    (hB : ∀ᵐ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) : Integrable fun y ↦ a y * H y := by
  refine (integrable_one_add_log_div_one_add_abs_sq.const_mul (A * B)).mono' (ha.mul hH) ?_
  filter_upwards [hA, hB] with y hAy hBy
  have hHy : ‖H y‖ ≤ B / (1 + |y|) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hBy
  calc ‖a y * H y‖ ≤ ‖a y‖ * ‖H y‖ := norm_mul_le _ _
    _ ≤ (A * (1 + Real.log (|y| + 2))) * (B / (1 + |y|) ^ 2) :=
        mul_le_mul hAy hHy (norm_nonneg _) ((norm_nonneg _).trans hAy)
    _ = A * B * ((1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2) := by ring

/-- A function `H` of quadratic decay `(1 + |y|)² ‖H y‖ ≤ B` almost everywhere is integrable on
`ℝ`. -/
theorem integrable_of_one_add_abs_sq_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → E} (hH : AEStronglyMeasurable H) {B : ℝ}
    (hB : ∀ᵐ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) : Integrable H := by
  refine (integrable_one_add_log_div_one_add_abs_sq.const_mul B).mono' hH ?_
  filter_upwards [hB] with y hBy
  have hlog : 1 ≤ 1 + Real.log (|y| + 2) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y| + 2 by linarith [abs_nonneg y])]
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ (1 + |y|) ^ 2 * ‖H y‖).trans hBy
  calc ‖H y‖ ≤ B / (1 + |y|) ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hBy
    _ ≤ B * ((1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2) := by
        rw [mul_div_assoc']
        gcongr
        exact le_mul_of_one_le_right hB0 hlog

end TauCeti

namespace Real

/-- `θ ↦ log |cos φ - cos θ|` is integrable on every interval: it is the logarithm of the norm of
the real-analytic function `θ ↦ cos φ - cos θ`. -/
theorem intervalIntegrable_log_abs_cos_sub_cos (φ : ℝ) {a b : ℝ} :
    IntervalIntegrable (fun θ ↦ log |cos φ - cos θ|) MeasureTheory.volume a b := by
  have hf : MeromorphicOn (fun θ ↦ cos φ - cos θ) (Set.uIcc a b) :=
    AnalyticOnNhd.meromorphicOn fun θ _ ↦ analyticAt_const.sub analyticAt_cos
  simpa only [Real.norm_eq_abs] using hf.intervalIntegrable_log_norm

end Real
