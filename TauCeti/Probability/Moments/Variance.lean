/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Integral.Lebesgue.SetOfEqZero
public import TauCeti.Probability.Moments.Mixture
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Integral.Average.Tendsto
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# The mean squared distance between two independent copies and nonzero-variance bounds

Let `f` be a square-integrable function, with values in a real Hilbert space, on a finite measure
space `(α, μ)`. Then

`∫∫ ‖f x - f y‖² dμ(x) dμ(y) = 2 (μ(α) ∫ ‖f‖² dμ - ‖∫ f dμ‖²)`.

For a probability measure the right-hand side is twice the variance `∫ ‖f‖² dμ - ‖∫ f dμ‖²` of
`f`, the trace of its covariance: the mean squared distance between two independent samples of `f`
is twice its variance. Expanding `‖u - v‖² = ‖u‖² + ‖v‖² - 2 ⟪u, v⟫`, the cross term integrates
to `‖∫ f dμ‖²` because the two coordinates are integrated separately.

This identity is what turns the strong-convexity remainder of an interaction energy along a
transport plan, an integral over pairs of transported pairs, into the variance of the
displacement.

Conditioning a probability measure on measurable events whose masses tend to one changes the
variance of a square-integrable function arbitrarily little: the variances under the conditional
measures converge to the variance. Truncating a square-integrable law to growing balls is the
typical instance.

The file also records two consequences of nonzero variance `Var[X; μ] ≠ 0` on a finite measure
space: strict positivity of the integral (expectation on a probability space) of an almost
everywhere strongly measurable, almost everywhere nonnegative real function, and nondegeneracy
`μ {ω | X ω = 0} < μ univ` of a real-valued function. For a family of square-integrable real
functions on finite measure spaces, the deviation of each from its own integral (its mean when the
measure is a probability measure) tends to zero in measure when the variances tend to zero
(Chebyshev), and almost everywhere on a fixed finite measure space when the variances are summable
(Borel--Cantelli); the integrals themselves may vary and need not converge.

On a probability space, the standardized variable `(X - E[X]) / √Var[X]` has mean `0`, and second
moment `1` when the variance is nonzero: these are the normalizations under which central and
local limit theorems are stated. Its mean absolute deviation `E|X - E[X]|` is at most its standard
deviation `√Var[X]`.

## Main statements

* `MeasureTheory.MemLp.integrable_norm_sub_sq_prod`: for `f ∈ L²(μ)` and a finite measure `μ`,
  the function `(x, y) ↦ ‖f x - f y‖²` is integrable for `μ ⊗ μ`.
* `TauCeti.integral_norm_sub_sq_prod`: the identity above.
* `MeasureTheory.AEStronglyMeasurable.lintegral_ofReal_sub_sq_prod`: for a real random variable `X`
  on a probability space, `∫∫ (X x - X y)² dμ(x) dμ(y)` is twice the extended variance of `X`,
  whether or not `X` is square-integrable.
* `AEMeasurable.lintegral_ofReal_sub_sq_prod_map`: the same with two copies of the law of `X`.
* `MeasureTheory.MemLp.integral_norm_sub_toReal_eLpNorm_one_sq`: the variance of the norm
  as the difference of squared `L²` and `L¹` norms.
* `MeasureTheory.MemLp.tendsto_integral_norm_sub_integral_sq_cond`: for events `A i` of masses
  tending to one, the variances of `f` under the conditional measures `μ[|A i]` tend to its
  variance.
* `MeasureTheory.MeasurePreserving.evariance_fun_comp`: the variance is invariant under
  composition with a measure-preserving measurable embedding.
* `ProbabilityTheory.evariance_map`: the extended variance under the law of `Y` is the extended
  variance of the composition with `Y`, for almost everywhere measurable functions.
* `ProbabilityTheory.variance_eq_norm_sub_const_sq`: for `f ∈ L²(μ)` on a finite measure space,
  `Var[f; μ] = ‖f - ∫ f dμ‖²`.
* `MeasureTheory.Measure.norm_starProjection_meanZeroL2_sq_eq_variance`: on a probability space,
  the squared `L²` norm of the projection onto `L²₀(P)` equals the variance.
* `ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub`: variance is continuous under
  L² convergence on a finite measure space.
* `ProbabilityTheory.integral_sub_sq_eq_variance_add`: the bias–variance decomposition
  `E (X - c)² = Var X + (E X - c)²` on a probability space.
* `LipschitzWith.variance_comp_le`: on a probability space, a `K`-Lipschitz map multiplies the
  variance of a square-integrable function by at most `K²`.
* `TauCeti.variance_eq_integral_sq_add`: the variance of a square-integrable function under a
  finite measure of mass `m` is `∫ X² + (m - 2) (∫ X)²`.
* `TauCeti.variance_fintype`: on a finite space with measurable singletons, the variance under a
  finite measure is `∑ x, μ {x} (X x - ∫ X dμ)²`.
* `TauCeti.sum_measureReal_mul_sub_integral`: on a finite space with measurable singletons, a
  function centred at its integral under a probability measure has `∑ x, μ {x} (X x - ∫ X dμ) = 0`.
* `TauCeti.variance_le_mul_variance_of_measureReal_le`: on a finite space, `μ {x} ≤ c ν {x}` for
  every state bounds the variance under a probability measure `μ` by `c` times that under `ν`.
* `TauCeti.variance_indicator_one`: the indicator of a measurable set `s` has variance
  `μ s (1 - μ s)` under a probability measure.
* `TauCeti.measureReal_mul_integral_sq_le_variance`: a random variable `X` vanishing on a measurable
  set `B` has variance at least `μ B · ∫ X² dμ` under a probability measure `μ`.
* `MeasureTheory.Measure.variance_const`: the constant `c` has variance `c² m (1 - m)²` under a
  measure of total mass `m`.
* `MeasureTheory.Measure.variance_const_eq_zero_iff`: a nonzero constant has variance `0` under a
  finite measure exactly when the measure is zero or a probability measure.
* `TauCeti.variance_ne_zero_iff_exists_ne`: on a finite probability space with measurable
  singletons, a function has nonzero variance exactly when it takes different values at two states
  of nonzero mass.
* `TauCeti.exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one`: on a finite
  probability space with measurable singletons and no atom of full mass, some real function has
  nonzero variance.
* `MeasureTheory.Measure.variance_bool`: under a probability measure `π` on `Bool`, the variance
  of `f` is `π {false} π {true} (f false - f true)²`.
* `TauCeti.integral_eq_zero_of_evariance_ne_top` and `TauCeti.lintegral_enorm_sq_le_evariance`:
  under a measure of infinite mass, a function of finite extended variance has integral `0`, and
  the lower integral of `‖X‖ₑ ^ 2` is at most the extended variance of `X`.
* `TauCeti.memLp_two_of_evariance_ne_top`: under any measure, an almost everywhere strongly
  measurable function of finite extended variance is square-integrable.
* `TauCeti.Probability.evariance_prod_eq`: the law of total variance on the product of a finite
  measure and a probability measure, for any almost everywhere strongly measurable function.
* `TauCeti.Probability.lintegral_enorm_sq_prod_le_lintegral_evariance`: if the second factor of a
  product has infinite mass, the second moment of any function on the product is at most the lower
  integral of the extended variances of its sections in the second coordinate.
* `TauCeti.Probability.memLp_two_prod_of_lintegral_evariance_ne_top`: an almost everywhere strongly
  measurable function on a product of two s-finite measures is square-integrable if the lower
  integrals of the extended variances of its sections in both coordinates are finite.
* `TauCeti.Probability.memLp_two_prod_of_evariance_ne_top`: an almost everywhere strongly measurable
  function on the product of any measure and an s-finite measure is square-integrable if the lower
  integral of the extended variances of its sections in the second coordinate is finite and the
  extended variance of their integrals is finite.
* `MeasureTheory.Integrable.evariance_integral_prod_le`: for a function integrable on the product
  of two s-finite measures, the extended variance of its integral over the second factor is at
  most the mass of that factor times the lower integral of the extended variances of its sections
  in the first coordinate.
* `TauCeti.Probability.evariance_prod_le`: the two-factor Efron–Stein bound for a function that is
  almost everywhere strongly measurable on the product of an s-finite measure and a probability
  measure.
* `TauCeti.Probability.variance_weighted_coordinate_sum`,
  `TauCeti.Probability.variance_weighted_coordinate_sum_of_covariance_eq_zero` and
  `TauCeti.Probability.measure_weighted_coordinate_sum_sub_integral_ge`: variance and Chebyshev
  bounds for weighted sums of square-integrable variables that are pairwise independent or
  pairwise uncorrelated.
* `TauCeti.Probability.tendsto_measure_abs_sub_integral_ge_of_tendsto_variance`: vanishing
  variances imply that the deviations of square-integrable functions from their own integrals
  (their means when each measure is a probability measure) tend to zero in measure, including on
  varying finite measure spaces.
* `TauCeti.Probability.ae_tendsto_sub_integral_of_summable_variance`: on a finite measure space,
  summable variances imply that the deviations of square-integrable functions from their own
  integrals (their means when the measure is a probability measure) tend to zero almost everywhere.
* `MeasureTheory.AEStronglyMeasurable.integral_pos_of_nonneg_ae_of_variance_ne_zero`: on a finite
  measure space, an almost everywhere strongly measurable, almost everywhere nonnegative real
  function with nonzero variance has strictly positive integral.
* `TauCeti.measure_setOf_eq_zero_lt_measure_univ_of_variance_ne_zero`: on a finite measure space,
  a real-valued function with nonzero variance satisfies `μ {ω | X ω = 0} < μ univ`.
* `TauCeti.integral_sub_integral_div_sqrt_variance` and
  `TauCeti.integral_sub_integral_div_sqrt_variance_sq`: the standardized variable
  `(X - E[X]) / √Var[X]` has mean `0` and, when the variance is nonzero, second moment `1`.
* `TauCeti.integral_abs_sub_integral_le_sqrt_variance`: the mean absolute deviation is at most
  the standard deviation, `E|X - E[X]| ≤ √Var[X]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- The variance of the norm of a square-integrable function on a probability space is the
squared `L²` norm minus the squared `L¹` norm. -/
theorem MeasureTheory.MemLp.integral_norm_sub_toReal_eLpNorm_one_sq
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫ ω, (‖f ω‖ - (eLpNorm f 1 μ).toReal) ^ 2 ∂μ =
      (eLpNorm f 2 μ).toReal ^ 2 - (eLpNorm f 1 μ).toReal ^ 2 := by
  have h₁ : (eLpNorm f 1 μ).toReal = ∫ ω, ‖f ω‖ ∂μ := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hf.aestronglyMeasurable]
  rw [h₁, ← variance_eq_integral hf.norm.aemeasurable, variance_eq_sub hf.norm,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable]
  simp only [Pi.pow_apply]

namespace MeasureTheory.AEStronglyMeasurable

/-- For an a.e. strongly measurable real function, its extended variance is the squared
extended L² seminorm of the function centered at its integral. -/
theorem evariance_eq_eLpNorm_sub_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    evariance X μ = eLpNorm (fun ω ↦ X ω - ∫ x, X x ∂μ) 2 μ ^ 2 := by
  rw [evariance, TauCeti.eLpNorm_two_sq_eq_lintegral (f := fun ω ↦ X ω - ∫ x, X x ∂μ)
    (hX.sub aestronglyMeasurable_const)]

/-- For an a.e. strongly measurable real function, its extended variance is the squared
extended L² seminorm of the distance to its integral. -/
theorem evariance_eq_eLpNorm_edist_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    evariance X μ = eLpNorm (fun ω ↦ edist (∫ x, X x ∂μ) (X ω)) 2 μ ^ 2 := by
  rw [hX.evariance_eq_eLpNorm_sub_integral_sq]
  simp_rw [edist_comm (∫ x, X x ∂μ), eDist_eq_eNorm_sub]
  exact congrArg (· ^ 2) (eLpNorm_eNorm (fun ω ↦ X ω - ∫ x, X x ∂μ)
    (hX.sub (aestronglyMeasurable_const (b := ∫ x, X x ∂μ)))).symm

end MeasureTheory.AEStronglyMeasurable

namespace ProbabilityTheory

/-- For `f ∈ L²(μ)` on a finite measure space, the variance of `f` equals
`‖f - Lp.const 2 μ (∫ x, f x ∂μ)‖ ^ 2`. -/
theorem variance_eq_norm_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    variance (f : α → ℝ) μ = ‖f - Lp.const 2 μ (∫ x, f x ∂μ)‖ ^ 2 := by
  rw [variance_eq_integral (Lp.aestronglyMeasurable f).aemeasurable,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub_const f (∫ x, f x ∂μ)] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- On a probability space, the squared `L²` norm of the projection onto `L²₀(P)` is the
variance. -/
theorem _root_.MeasureTheory.Measure.norm_starProjection_meanZeroL2_sq_eq_variance
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P] (f : Lp ℝ 2 P) :
    ‖(MeasureTheory.Measure.meanZeroL2 P ℝ).starProjection f‖ ^ 2 = variance (f : X → ℝ) P := by
  rw [MeasureTheory.Measure.starProjection_meanZeroL2, variance_eq_norm_sub_const_sq]

/-- The variance is continuous under L² convergence on a finite measure space. -/
theorem tendsto_variance_of_tendsto_eLpNorm_sub {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {g : ι → α → ℝ} {l : Filter ι}
    (hf : MemLp f 2 μ) (hg : ∀ i, MemLp (g i) 2 μ)
    (ht : Tendsto (fun i ↦ eLpNorm (g i - f) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ variance (g i) μ) l (𝓝 (variance f μ)) := by
  have hLp : Tendsto (fun i ↦ (hg i).toLp (g i)) l (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using ht
  have hmean_eq (u : α → ℝ) (hu : MemLp u 2 μ) :
      inner ℝ (Lp.const 2 μ (1 : ℝ)) (hu.toLp u) = ∫ x, u x ∂μ := by
    rw [L2.inner_const_one]
    exact integral_congr_ae hu.coeFn_toLp
  have hmeanLp : Tendsto (fun i ↦ inner ℝ (Lp.const 2 μ (1 : ℝ)) ((hg i).toLp (g i))) l
      (𝓝 (inner ℝ (Lp.const 2 μ (1 : ℝ)) (hf.toLp f))) :=
    tendsto_const_nhds.inner hLp
  have hmean : Tendsto (fun i ↦ ∫ x, g i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
    simpa only [hmean_eq] using hmeanLp
  have hconst : Tendsto (fun i ↦ Lp.const 2 μ (∫ x, g i x ∂μ)) l
      (𝓝 (Lp.const 2 μ (∫ x, f x ∂μ))) := by
    simpa only [Function.comp_def, Lp.constL_apply] using
      ((Lp.constL 2 μ ℝ : ℝ →L[ℝ] Lp ℝ 2 μ).continuous.tendsto _).comp hmean
  have hvar (u : α → ℝ) (hu : MemLp u 2 μ) :
      variance u μ = ‖hu.toLp u - Lp.const 2 μ (∫ x, u x ∂μ)‖ ^ 2 := by
    rw [← variance_congr hu.coeFn_toLp, variance_eq_norm_sub_const_sq,
      integral_congr_ae hu.coeFn_toLp]
  simpa only [← hvar] using (hLp.sub hconst).norm.pow 2

/-- **The bias–variance decomposition.** On a probability space, the mean square deviation of a
square-integrable real random variable `X` from a constant `c` is the variance of `X` plus the
square of the bias `E X - c`. -/
theorem integral_sub_sq_eq_variance_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ = variance X μ + (μ[X] - c) ^ 2 := by
  rw [← variance_sub_const hX.aestronglyMeasurable c,
    variance_eq_sub (X := fun ω ↦ X ω - c) (hX.sub (memLp_const c))]
  simp [integral_sub (hX.integrable one_le_two) (integrable_const c)]

/-- On a probability space, composing a square-integrable real random variable `X` with a
`K`-Lipschitz map `φ : ℝ → ℝ` multiplies its variance by at most `K²`. -/
theorem _root_.LipschitzWith.variance_comp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) {X : Ω → ℝ}
    (hX : MemLp X 2 μ) : Var[fun ω ↦ φ (X ω); μ] ≤ K ^ 2 * Var[X; μ] := by
  have h := hφ.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable
  rw [← variance_sub_const h (φ μ[X]), variance_eq_integral hX.aemeasurable, ← integral_const_mul]
  refine (variance_le_expectation_sq (h.sub aestronglyMeasurable_const)).trans <|
    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hX.sub (memLp_const _)).integrable_sq.const_mul _) (ae_of_all _ fun ω ↦ ?_)
  simpa [← mul_pow, sq_le_sq, abs_mul, Real.dist_eq] using hφ.dist_le_mul (X ω) μ[X]

end ProbabilityTheory

namespace MeasureTheory.MemLp

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- For a square-integrable function `f` on a finite measure space, `(x, y) ↦ ‖f x - f y‖²` is
integrable for the product of the measure with itself. -/
theorem integrable_norm_sub_sq_prod [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun z : α × α ↦ ‖f z.1 - f z.2‖ ^ 2) (μ.prod μ) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.comp_fst μ).sub (hf.comp_snd μ)).aestronglyMeasurable).1
    ((hf.comp_fst μ).sub (hf.comp_snd μ))

end MeasureTheory.MemLp

namespace MeasureTheory

section Centering

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- Centering a square-integrable variable with values in a real inner product space subtracts
the squared norm of its mean from its second absolute moment. -/
theorem MemLp.integral_norm_sub_integral_sq [IsProbabilityMeasure μ] {f : α → E}
    (hf : MemLp f 2 μ) :
    ∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ =
      (∫ x, ‖f x‖ ^ 2 ∂μ) - ‖∫ x, f x ∂μ‖ ^ 2 := by
  simpa only [average_eq_integral, probReal_univ, one_mul] using
    hf.measureReal_univ_mul_integral_norm_sub_average_sq

/-- **Variances under conditioning on events of mass tending to one.** Let `f` be a
square-integrable function with values in a real Hilbert space on a probability space. Along any
filter, if events `A i` have masses tending to one, then the variances
`∫ ‖f - ∫ f dμ[|A i]‖² dμ[|A i]` of `f` under the conditional measures `μ[|A i]` tend to the
variance `∫ ‖f - ∫ f dμ‖² dμ` of `f`. -/
theorem MemLp.tendsto_integral_norm_sub_integral_sq_cond [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} {f : α → E} (hf : MemLp f 2 μ) {A : ι → Set α}
    (hmass : Tendsto (fun i ↦ μ.real (A i)) l (𝓝 1)) :
    Tendsto (fun i ↦ ∫ x, ‖f x - ∫ y, f y ∂μ[|A i]‖ ^ 2 ∂μ[|A i]) l
      (𝓝 (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ)) := by
  -- Conditioning only sees measurable hulls, so the events may be taken measurable.
  obtain ⟨B, hB, hmassB, hAB⟩ : ∃ B : ι → Set α, (∀ i, MeasurableSet (B i)) ∧
      Tendsto (fun i ↦ μ.real (B i)) l (𝓝 1) ∧ ∀ i, μ[|A i] = μ[|B i] :=
    ⟨fun i ↦ toMeasurable μ (A i), fun i ↦ measurableSet_toMeasurable μ (A i),
      by simpa only [measureReal_def, measure_toMeasurable] using hmass,
      fun i ↦ (cond_toMeasurable_eq μ).symm⟩
  simp only [hAB]
  set m := ∫ y, f y ∂μ with hm
  have hf₁ : Integrable f μ := hf.integrable one_le_two
  have hg : Integrable (fun x ↦ ‖f x - m‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hf₁.1.sub aestronglyMeasurable_const)).1
      (hf.sub (memLp_const m))
  -- The complements of the events have masses tending to zero.
  have hcompl : Tendsto (fun i ↦ μ (B i)ᶜ) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub hmassB)
    rw [sub_self, ENNReal.ofReal_zero] at h
    refine h.congr fun i ↦ ?_
    rw [← probReal_compl_eq_one_sub (hB i), ofReal_measureReal (measure_ne_top μ _)]
  -- Hence the averages over `B i` of `f` and of `‖f - m‖²` converge to their integrals.
  have hmean : Tendsto (fun i ↦ ⨍ x in B i, f x ∂μ) l (𝓝 m) := by
    simpa only [average_eq_integral, ← hm] using
      TauCeti.tendsto_setAverage_of_tendsto_measure_compl hcompl hf₁
  have hsq : Tendsto (fun i ↦ ⨍ x in B i, ‖f x - m‖ ^ 2 ∂μ) l
      (𝓝 (∫ x, ‖f x - m‖ ^ 2 ∂μ)) := by
    simpa only [average_eq_integral] using
      TauCeti.tendsto_setAverage_of_tendsto_measure_compl hcompl hg
  have hdev : Tendsto (fun i ↦ ‖(⨍ x in B i, f x ∂μ) - m‖ ^ 2) l (𝓝 0) := by
    simpa using (hmean.sub_const m).norm.pow 2
  by_cases hE : CompleteSpace E
  swap
  · -- Without completeness every `E`-valued integral vanishes, leaving second moments only.
    have hm₀ : m = 0 := by rw [hm, integral_of_not_completeSpace hE]
    simp only [hm₀, sub_zero] at hsq ⊢
    simpa only [integral_of_not_completeSpace hE, sub_zero, integral_cond_eq_setAverage] using hsq
  -- Once `B i` has positive mass, the conditional variance splits orthogonally about `m`.
  refine Tendsto.congr' ?_ (by simpa using hsq.sub hdev)
  filter_upwards [hmassB.eventually_ne one_ne_zero] with i hi
  have h := TauCeti.setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    (measure_ne_top μ (B i)) hf₁.integrableOn hg.integrableOn
  simp only [integral_cond_eq_setAverage]
  -- Naming the mean keeps `setAverage_eq` to the two real averages of squares.
  set a := ⨍ y in B i, f y ∂μ
  rw [setAverage_eq, setAverage_eq, h, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Centering

end MeasureTheory

namespace TauCeti

section InnerProductSpace

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **The mean squared distance between two independent copies.** For a square-integrable function
`f` with values in a real Hilbert space and a finite measure `μ`,
`∫∫ ‖f x - f y‖² dμ(x) dμ(y) = 2 (μ(α) ∫ ‖f‖² dμ - ‖∫ f dμ‖²)`. For a probability measure this is
twice the variance of `f`. -/
theorem integral_norm_sub_sq_prod [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    ∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂μ.prod μ =
      2 * (μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ - ‖∫ x, f x ∂μ‖ ^ 2) := by
  have hf₁ : Integrable f μ := hf.integrable one_le_two
  have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hinner : Integrable (fun z : α × α ↦ ⟪f z.1, f z.2⟫) (μ.prod μ) :=
    (hf₁.norm.mul_prod hf₁.norm).mono' (hf₁.1.comp_fst.inner hf₁.1.comp_snd)
      (.of_forall fun z ↦ by simpa using abs_real_inner_le_norm (f z.1) (f z.2))
  -- The cross term integrates to the squared norm of the mean.
  have hcross : ∫ z, ⟪f z.1, f z.2⟫ ∂μ.prod μ = ‖∫ x, f x ∂μ‖ ^ 2 := by
    have h (x : α) : ∫ y, ⟪f x, f y⟫ ∂μ = ⟪∫ y, f y ∂μ, f x⟫ := by
      rw [integral_inner hf₁, real_inner_comm]
    rw [integral_prod _ hinner]
    simp only [h]
    rw [integral_inner hf₁, real_inner_self_eq_norm_sq]
  have hexp : (fun z : α × α ↦ ‖f z.1 - f z.2‖ ^ 2) =
      fun z ↦ (‖f z.1‖ ^ 2 + ‖f z.2‖ ^ 2) - 2 * ⟪f z.1, f z.2⟫ := by
    ext z
    rw [norm_sub_sq_real]
    ring
  have hsum : Integrable (fun z : α × α ↦ ‖f z.1‖ ^ 2 + ‖f z.2‖ ^ 2) (μ.prod μ) :=
    (hsq.comp_fst μ).add (hsq.comp_snd μ)
  rw [hexp, integral_sub hsum (hinner.const_mul 2),
    integral_add (hsq.comp_fst μ) (hsq.comp_snd μ), integral_const_mul, hcross,
    integral_fun_fst (fun x ↦ ‖f x‖ ^ 2), integral_fun_snd (fun x ↦ ‖f x‖ ^ 2)]
  ring

end InnerProductSpace

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

/-- **The mean squared distance between two independent copies, in `[0, ∞]`.** For a real random
variable `X` on a probability space, `∫∫ (X x - X y)² dμ(x) dμ(y) = 2 Var X`. Both sides are `∞`
when `X` is not square-integrable. -/
theorem lintegral_ofReal_sub_sq_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    ∫⁻ z, ENNReal.ofReal ((X z.1 - X z.2) ^ 2) ∂μ.prod μ = 2 * evariance X μ := by
  by_cases hX2 : MemLp X 2 μ
  · have h := TauCeti.integral_norm_sub_sq_prod hX2
    simp only [Real.norm_eq_abs, sq_abs, probReal_univ, one_mul] at h
    rw [← ofReal_integral_eq_lintegral_ofReal
        (by simpa [Real.norm_eq_abs, sq_abs] using hX2.integrable_norm_sub_sq_prod)
        (.of_forall fun _ ↦ sq_nonneg _), h, ← ofReal_variance hX2, variance_eq_sub hX2,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    simp only [Pi.pow_apply]
  -- Otherwise `X - X y` is not square-integrable for any `y`, so every section integral is `∞`.
  have hsec (y : Ω) : ∫⁻ x, ENNReal.ofReal ((X x - X y) ^ 2) ∂μ = ∞ := by
    by_contra hne
    have hsub : MemLp (fun x ↦ X x - X y) 2 μ := by
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        (show AEStronglyMeasurable (fun x ↦ X x - X y) μ from hX.sub aestronglyMeasurable_const)]
      simpa [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)] using lt_top_iff_ne_top.2 hne
    exact hX2 (by simpa [Pi.add_def] using hsub.add (memLp_const (X y)))
  rw [evariance_eq_top hX hX2, lintegral_prod_symm _ (by
    exact ((hX.comp_fst.sub hX.comp_snd).aemeasurable.pow_const 2).ennreal_ofReal)]
  simp [hsec]

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

/-- Mathlib's variance of a square-integrable observable under a finite measure, expanded in terms
of the total mass: it is the integral of the square plus the mass minus `2`, times the square of
the integral. For a probability measure this is `variance_eq_sub`. -/
theorem variance_eq_integral_sq_add {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → ℝ} (hX : MemLp X 2 ν) :
    variance X ν = ν[X ^ 2] + (ν.real Set.univ - 2) * ν[X] ^ 2 := by
  have hi := hX.integrable one_le_two
  rw [← covariance_self hX.aestronglyMeasurable.aemeasurable,
    covariance_eq_integral_mul_add hi hi (hX.integrable_mul hX), sq, sq]

/-- On a finite space with measurable singletons, the variance of a real function under a finite
measure is the weighted sum of its squared deviations from the integral over the states. -/
theorem variance_fintype {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] (X : Ω → ℝ) :
    variance X ν = ∑ x, ν.real {x} * (X x - ∫ y, X y ∂ν) ^ 2 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

/-- On a finite space with measurable singletons, a real function centred at its integral under a
probability measure has weighted sum zero over the states. -/
theorem sum_measureReal_mul_sub_integral {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] (X : Ω → ℝ) :
    ∑ x, ν.real {x} * (X x - ∫ y, X y ∂ν) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ, one_mul, integral_fintype Integrable.of_finite, smul_eq_mul,
    sub_self]

/-- On a finite space with measurable singletons, if `μ {x} ≤ c ν {x}` for every state, then the
variance under the probability measure `μ` is at most `c` times the variance under the finite
measure `ν`: both are bounded by the mean square deviation from `∫ X dν`. -/
theorem variance_le_mul_variance_of_measureReal_le {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {c : ℝ} (h : ∀ x, μ.real {x} ≤ c * ν.real {x}) (X : Ω → ℝ) :
    variance X μ ≤ c * variance X ν := by
  have := Fintype.ofFinite Ω
  set m := ∫ y, X y ∂ν with hm
  calc variance X μ = variance (fun x => X x - m) μ :=
        (variance_sub_const Measurable.of_discrete.aestronglyMeasurable _).symm
    _ ≤ ∫ x, (X x - m) ^ 2 ∂μ :=
        variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable
    _ ≤ c * ∫ x, (X x - m) ^ 2 ∂ν :=
        μ.integral_le_mul_integral_of_measureReal_le ν Integrable.of_finite
          (Filter.Eventually.of_forall fun x => sq_nonneg (X x - m)) h
    _ = c * variance X ν := by
        rw [variance_fintype, ← hm, integral_fintype Integrable.of_finite]
        simp only [smul_eq_mul]

/-- The indicator of a measurable set `s` has variance `μ s (1 - μ s)` under a probability
measure `μ`. -/
theorem variance_indicator_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) :
    variance (s.indicator 1) μ = μ.real s * (1 - μ.real s) := by
  have hsq : s.indicator (1 : Ω → ℝ) ^ 2 = s.indicator 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hX : MemLp (s.indicator (1 : Ω → ℝ)) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
  rw [variance_eq_sub hX, hsq, integral_indicator_one hs]
  ring

/-- Under a probability measure `μ`, a real random variable `X` vanishing on a measurable set `B`
has variance at least `μ B · ∫ X² dμ`. -/
theorem measureReal_mul_integral_sq_le_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Set Ω} (hB : MeasurableSet B) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hXB : ∀ x ∈ B, X x = 0) :
    μ.real B * ∫ x, X x ^ 2 ∂μ ≤ variance X μ := by
  by_cases hX2 : MemLp X 2 μ
  · -- Cauchy–Schwarz on `Bᶜ` gives `(∫ X)² ≤ μ(Bᶜ) ∫ X²`.
    have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq X Bᶜ (measure_ne_top μ _)
      hX2.integrable_sq.integrableOn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hXB x (not_not.1 hx),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hXB x (not_not.1 hx)],
      probReal_compl_eq_one_sub hB] at hcs
    rw [variance_eq_sub hX2]
    simp only [Pi.pow_apply]
    linarith
  · -- Otherwise the second moment is the junk value `0`.
    rw [integral_undef (mt (memLp_two_iff_integrable_sq hX).2 hX2), mul_zero]
    exact variance_nonneg X μ

/-- The variance of the constant `c` under a measure of total mass `m` is `c² m (1 - m)²`. It is `0`
under a probability measure. Under a measure of infinite mass both sides are `0`. -/
@[simp]
theorem _root_.MeasureTheory.Measure.variance_const {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℝ) :
    variance (fun _ : Ω => c) μ = c ^ 2 * (μ.real Set.univ * (1 - μ.real Set.univ) ^ 2) := by
  rw [variance_eq_integral aemeasurable_const]
  simp only [integral_const, smul_eq_mul]
  ring

/-- A nonzero constant has variance `0` under a finite measure exactly when the measure is zero or
has total mass one. -/
theorem _root_.MeasureTheory.Measure.variance_const_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ} (hc : c ≠ 0) :
    variance (fun _ : Ω => c) μ = 0 ↔ μ = 0 ∨ μ Set.univ = 1 := by
  simp [hc, sub_eq_zero, eq_comm (a := (1 : ℝ)), Measure.real, ENNReal.toReal_eq_one_iff,
    ENNReal.toReal_eq_zero_iff]

/-- On a finite space with measurable singletons, a real function has nonzero variance under a
probability measure, or the zero measure, exactly when it takes different values at two states of
nonzero mass. -/
theorem variance_ne_zero_iff_exists_ne {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {X : Ω → ℝ} :
    variance X μ ≠ 0 ↔ ∃ x y, μ {x} ≠ 0 ∧ μ {y} ≠ 0 ∧ X x ≠ X y := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
  · simp
  rw [← not_iff_not, not_not]
  push Not
  refine ⟨fun h x y hx hy => ?_, fun h => ?_⟩
  · have hX := ae_iff_of_countable.1 (ae_eq_integral_of_variance_eq_zero .of_discrete h)
    exact (hX x hx).trans (hX y hy).symm
  · obtain ⟨x, hx⟩ : ∃ x, μ {x} ≠ 0 := by
      by_contra! h0
      exact IsProbabilityMeasure.ne_zero μ (Measure.ext_of_singleton fun x => by simp [h0 x])
    rw [variance_congr (ae_iff_of_countable.2 fun y hy => h y x hy hx)]
    simp

/-- On a finite probability space with measurable singletons and no atom of full mass, some real
function has nonzero variance: the indicator of a state of mass `p ∈ (0, 1)` has variance
`p (1 - p)`. -/
theorem exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ∀ x, μ.real {x} < 1) : ∃ f : Ω → ℝ, variance f μ ≠ 0 := by
  let := Fintype.ofFinite Ω
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun x => μ.real {x}) (by simp [sum_measureReal_singleton])
  refine ⟨({x} : Set Ω).indicator 1, ?_⟩
  rw [variance_indicator_one (measurableSet_singleton x)]
  exact mul_ne_zero hx (sub_ne_zero.mpr (h x).ne')

section EVarianceNeTop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Under a measure of infinite total mass, an observable of finite extended variance has integral
`0`. Otherwise the observable would be integrable with a nonzero integral `m`, and by Markov's and
Chebyshev's inequalities the sets where `|X| ≥ |m| / 2` and where `|X - m| ≥ |m| / 2` would have
finite measure, although they cover the space. -/
theorem integral_eq_zero_of_evariance_ne_top (hμ : μ Set.univ = ∞) (hX : evariance X μ ≠ ∞) :
    μ[X] = 0 := by
  by_contra hm
  have hint : Integrable X μ := by
    by_contra h
    exact hm (integral_undef h)
  obtain ⟨c, hcval⟩ : ∃ c : ℝ≥0, (c : ℝ) = |μ[X]| / 2 := ⟨⟨_, by positivity⟩, rfl⟩
  have hc : (0 : ℝ) < c := hcval ▸ half_pos (abs_pos.mpr hm)
  have hcover : Set.univ ⊆ {ω | (c : ℝ) ≤ ‖X ω‖} ∪ {ω | (c : ℝ) ≤ |X ω - μ[X]|} := by
    intro ω _
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs, hcval] at h
    have := abs_sub (X ω) (X ω - μ[X])
    rw [sub_sub_cancel] at this
    linarith [h.1, h.2]
  refine hμ.not_lt ((measure_mono hcover).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hint.measure_norm_ge_lt_top hc, ?_⟩)))
  exact (meas_ge_le_evariance_div_sq hint.aestronglyMeasurable (NNReal.coe_pos.mp hc).ne').trans_lt
    (ENNReal.div_lt_top hX (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp hc).ne')))

/-- Under a measure of infinite total mass, the second moment `∫⁻ ‖X‖ₑ ^ 2` of any observable is
at most its extended variance: when the latter is finite, the integral of `X` vanishes. -/
theorem lintegral_enorm_sq_le_evariance (hμ : μ Set.univ = ∞) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ ≤ evariance X μ := by
  by_cases hX : evariance X μ = ∞
  · exact hX ▸ le_top
  · simp only [evariance, integral_eq_zero_of_evariance_ne_top hμ hX, sub_zero, le_rfl]

/-- An almost everywhere strongly measurable observable of finite extended variance is
square-integrable, under any measure. For a finite measure this is Mathlib's
`evariance_lt_top_iff_memLp`; under a measure of infinite mass the integral of the observable
vanishes, so its extended variance is its second moment. -/
theorem memLp_two_of_evariance_ne_top (hXm : AEStronglyMeasurable X μ)
    (hX : evariance X μ ≠ ∞) : MemLp X 2 μ := by
  by_cases hμ : μ Set.univ = ∞
  · exact hXm.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr
      ((lintegral_enorm_sq_le_evariance hμ).trans_lt hX.lt_top)
  · have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
    exact (evariance_lt_top_iff_memLp hXm).mp hX.lt_top

end EVarianceNeTop

section VarianceNeZero

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An almost everywhere strongly measurable, almost everywhere nonnegative real function on a
finite measure space with nonzero variance has strictly positive integral (expectation when `μ`
is a probability measure). -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integral_pos_of_nonneg_ae_of_variance_ne_zero
    [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (h0 : 0 ≤ᵐ[μ] X) (hvar : Var[X; μ] ≠ 0) :
    0 < ∫ ω, X ω ∂μ := by
  have hint := (memLp_two_of_variance_ne_zero hX hvar).integrable one_le_two
  refine (integral_nonneg_of_ae h0).lt_of_ne fun heq ↦ hvar ?_
  rw [variance_congr ((integral_eq_zero_iff_of_nonneg_ae h0 hint).1 heq.symm), variance_zero]

/-- On a finite measure space, a real-valued random variable with nonzero variance is not almost
everywhere zero: the set where it vanishes has measure strictly less than the whole space. -/
theorem measure_setOf_eq_zero_lt_measure_univ_of_variance_ne_zero [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hvar : Var[X; μ] ≠ 0) :
    μ {ω | X ω = 0} < μ univ := by
  refine (measure_mono (subset_univ _)).lt_of_ne fun hfull ↦ hvar ?_
  by_cases hX : AEMeasurable X μ
  · have hnull : NullMeasurableSet {ω | X ω = 0} μ :=
      hX.nullMeasurable (measurableSet_singleton (0 : ℝ))
    have hae : X =ᵐ[μ] 0 := (ae_mem_iff_measure_eq hnull).2 hfull
    rw [variance_congr hae, variance_zero]
  · have hint : ∫ ω, X ω ∂μ = 0 := integral_non_aestronglyMeasurable fun h ↦ hX h.aemeasurable
    -- Without a measurable version of `X` the mean is `0`, so the integrand of the variance
    -- vanishes on `{X = 0}`, a set of full outer measure; hence the variance is `0`.
    have hev : evariance X μ = 0 := by
      rw [evariance]
      refine lintegral_eq_zero_of_measure_setOf_eq_zero_eq_measure_univ ?_
      refine le_antisymm (measure_mono (subset_univ _)) ?_
      rw [← hfull]
      refine measure_mono fun ω h0 ↦ ?_
      simp only [Set.mem_ofPred_eq] at h0 ⊢
      simp [h0, hint]
    simp [variance, hev]

/-- The standardized variable `(X - E[X]) / √Var[X]` of an integrable real random variable has
mean `0`. When the variance vanishes the quotient is `0` by Lean's conventions, so no
nondegeneracy hypothesis is needed. -/
theorem integral_sub_integral_div_sqrt_variance [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : Integrable X μ) :
    μ[fun ω ↦ (X ω - μ[X]) / √Var[X; μ]] = 0 := by
  rw [integral_div, integral_sub hX (integrable_const _)]
  simp

/-- The standardized variable `(X - E[X]) / √Var[X]` of a real random variable with nonzero
variance has second moment `1`. -/
theorem integral_sub_integral_div_sqrt_variance_sq {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hvar : Var[X; μ] ≠ 0) :
    μ[(fun ω ↦ (X ω - μ[X]) / √Var[X; μ]) ^ 2] = 1 := by
  simp only [Pi.pow_apply, div_pow]
  rw [integral_div, ← variance_eq_integral hX, Real.sq_sqrt (variance_nonneg _ _), div_self hvar]

end VarianceNeZero

/-- The mean absolute deviation of a square-integrable real random variable is at most its
standard deviation: `E|X - E[X]| ≤ √Var[X]`. -/
theorem integral_abs_sub_integral_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, |X ω - μ[X]| ∂μ ≤ √Var[X; μ] := by
  -- `(E |X - E X|)² ≤ E (X - E X)² = Var X`, since the variance of `|X - E X|` is nonnegative
  have hZ : MemLp (fun ω ↦ |X ω - μ[X]|) 2 μ := (hX.sub (memLp_const _)).abs
  have h := variance_nonneg (fun ω ↦ |X ω - μ[X]|) μ
  rw [variance_eq_sub hZ] at h
  simp only [Pi.pow_apply, sq_abs] at h
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable]
  linarith

end TauCeti

namespace MeasureTheory.Measure

variable (π : Measure Bool)

/-- The variance of a function on `Bool` under a probability measure is
`π {false} π {true} (f false - f true)²`. -/
theorem variance_bool [IsProbabilityMeasure π] (f : Bool → ℝ) :
    Var[f; π] = π.real {false} * π.real {true} * (f false - f true) ^ 2 := by
  rw [TauCeti.variance_fintype, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [probReal_singleton_true_eq_one_sub]
  ring

end MeasureTheory.Measure

namespace MeasureTheory.MeasurePreserving

open ProbabilityTheory
open scoped ENNReal

/-- The variance is invariant under composition with a measure-preserving measurable embedding. -/
theorem evariance_fun_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {e : Ω → Ω'} (he : MeasurePreserving e μ ν)
    (hem : MeasurableEmbedding e) (f : Ω' → ℝ) :
    ProbabilityTheory.evariance (fun x => f (e x)) μ = ProbabilityTheory.evariance f ν := by
  rw [evariance, evariance, he.integral_comp hem f]
  exact he.lintegral_comp_emb hem fun y => ‖f y - ∫ y', f y' ∂ν‖ₑ ^ 2

end MeasureTheory.MeasurePreserving

namespace ProbabilityTheory

/-- The extended variance of a real function under the law of `Y` is the extended variance of its
composition with `Y`. -/
theorem evariance_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {Y : Ω → Ω'} {f : Ω' → ℝ} (hf : AEMeasurable f (μ.map Y)) (hY : AEMeasurable Y μ) :
    evariance f (μ.map Y) = evariance (fun ω ↦ f (Y ω)) μ := by
  simp only [evariance]
  rw [lintegral_map' (by fun_prop) hY, integral_map hY hf.aestronglyMeasurable]

/-- Twice the extended variance of `Y` is the integral of `(x - y) ^ 2` under the product of two
copies of the law of `Y`. Both sides are `∞` when `Y` is not square-integrable. -/
theorem _root_.AEMeasurable.lintegral_ofReal_sub_sq_prod_map {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
    ∫⁻ z, ENNReal.ofReal ((z.1 - z.2) ^ 2) ∂(μ.map Y).prod (μ.map Y) = 2 * evariance Y μ := by
  have := (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›
  exact aestronglyMeasurable_id.lintegral_ofReal_sub_sq_prod.trans
    (congrArg _ (evariance_map aemeasurable_id hY))

end ProbabilityTheory

namespace TauCeti.Probability

/-- The variance of a weighted sum of pairwise independent square-integrable variables. -/
theorem variance_weighted_coordinate_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} (a : ι → ℝ) (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hindep : (s : Set ι).Pairwise fun i j ↦ IndepFun (X i) (X j) P) :
    Var[fun ω ↦ ∑ i ∈ s, a i * X i ω; P] = ∑ i ∈ s, a i ^ 2 * Var[X i; P] := by
  have h := IndepFun.variance_sum (X := fun i ω ↦ a i * X i ω)
    (fun i hi ↦ (hX i hi).const_mul (a i))
    fun i hi j hj hij ↦ (hindep hi hj hij).comp (by fun_prop) (by fun_prop)
  simpa only [Finset.sum_fn, variance_const_mul] using h

/-- The variance of a weighted sum of pairwise uncorrelated square-integrable variables on a
finite measure space. -/
theorem variance_weighted_coordinate_sum_of_covariance_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {s : Finset ι} (a : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hcov : (s : Set ι).Pairwise fun i j ↦ cov[X i, X j; P] = 0) :
    Var[fun ω ↦ ∑ i ∈ s, a i * X i ω; P] = ∑ i ∈ s, a i ^ 2 * Var[X i; P] := by
  rw [← covariance_self (Finset.aemeasurable_fun_sum s fun i hi ↦
      ((hX i hi).const_mul (a i)).aemeasurable),
    covariance_weighted_coordinate_sum_of_covariance_eq_zero a a hX hcov]
  simp only [sq]

/-- Chebyshev's bound for a weighted sum of pairwise uncorrelated square-integrable variables on a
finite measure space. -/
theorem measure_weighted_coordinate_sum_sub_integral_ge {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → ℝ} {s : Finset ι} (a : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 P)
    (hcov : (s : Set ι).Pairwise fun i j ↦ cov[X i, X j; P] = 0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |(∑ i ∈ s, a i * X i ω) - ∫ ω, ∑ i ∈ s, a i * X i ω ∂P|} ≤
      ENNReal.ofReal ((∑ i ∈ s, a i ^ 2 * Var[X i; P]) / ε ^ 2) := by
  have h := meas_ge_le_variance_div_sq
    (memLp_finsetSum s fun i hi ↦ (hX i hi).const_mul (a i)) hε
  rwa [variance_weighted_coordinate_sum_of_covariance_eq_zero a hX hcov] at h

/-- **Chebyshev convergence in measure from vanishing variances.** If square-integrable real-valued
functions on possibly varying finite measure spaces have variances tending to zero along a filter,
then their deviations from their own integrals (their means when each measure is a probability
measure) converge to zero in measure. -/
theorem tendsto_measure_abs_sub_integral_ge_of_tendsto_variance {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} (hX : ∀ i, MemLp (X i) 2 (P i))
    (hvar : Tendsto (fun i ↦ Var[X i; P i]) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ P i {ω | ε ≤ |X i ω - ∫ ω', X i ω' ∂P i|}) l (𝓝 0) := by
  have hreal : Tendsto (fun i ↦ Var[X i; P i] / ε ^ 2) l (𝓝 0) := by
    simpa only [zero_div] using hvar.div_const (ε ^ 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal)
    (fun _ ↦ bot_le) (fun i ↦ meas_ge_le_variance_div_sq (hX i) hε)

/-- **Borel--Cantelli almost-everywhere convergence from summable variances.** On a finite measure
space, if a sequence of square-integrable real-valued functions has summable variances, then its
deviations from its own integrals (its means when `P` is a probability measure) converge almost
everywhere to zero. -/
theorem ae_tendsto_sub_integral_of_summable_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P) (hvar : Summable fun n ↦ Var[X n; P]) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω - ∫ ω', X n ω' ∂P) atTop (𝓝 0) := by
  refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top (g := 0) fun ε hε ↦ ?_
  refine ne_top_of_le_ne_top (hvar.div_const (ε ^ 2)).tsum_ofReal_ne_top
    (tsum_le_tsum fun n ↦ ?_)
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using meas_ge_le_variance_div_sq (hX n) hε

section ProdSections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {π : Measure β}
  {F : α × β → ℝ}

/-- The extended variances, under an s-finite measure, of the sections in the second coordinate
of a measurable function on a product form a measurable function of the first coordinate. -/
theorem measurable_evariance_prod_right [SFinite π] (hF : Measurable F) :
    Measurable fun a => evariance (fun w => F (a, w)) π := by
  have hm : StronglyMeasurable fun a => ∫ w, F (a, w) ∂π :=
    hF.stronglyMeasurable.integral_prod_right'
  simpa only [evariance] using
    Measurable.lintegral_prod_right' (f := fun p : α × β => ‖F p - ∫ w, F (p.1, w) ∂π‖ₑ ^ 2)
      ((hF.sub (hm.measurable.comp measurable_fst)).eNorm.pow_const 2)

/-- The extended variances, under an s-finite measure, of the sections in the second coordinate
of a function that is almost everywhere strongly measurable on a product form an almost everywhere
measurable function of the first coordinate. -/
theorem aemeasurable_evariance_prod_right [SFinite π] (hF : AEStronglyMeasurable F (ν.prod π)) :
    AEMeasurable (fun a => evariance (fun w => F (a, w)) π) ν := by
  refine (measurable_evariance_prod_right (π := π)
    hF.stronglyMeasurable_mk.measurable).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hF.ae_eq_mk] with a ha
  exact (evariance_congr ha).symm

/-- If the second factor has infinite mass, then the second moment `∫⁻ ‖F‖ₑ ^ 2` of any function
on the product is at most the lower integral of the extended variances of its sections in the
second coordinate: by Tonelli's inequality and `lintegral_enorm_sq_le_evariance`. -/
theorem lintegral_enorm_sq_prod_le_lintegral_evariance (hπ : π Set.univ = ∞) :
    ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(ν.prod π) ≤ ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν :=
  (lintegral_prod_le _).trans (lintegral_mono fun _ => lintegral_enorm_sq_le_evariance hπ)

/-- If a function is almost everywhere strongly measurable on the product with an s-finite
measure, and the lower integral of the extended variances of its sections in the second coordinate
is finite, then almost every such section is square-integrable. -/
theorem ae_memLp_two_prod_right_of_lintegral_evariance_ne_top [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (h : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞) :
    ∀ᵐ a ∂ν, MemLp (fun w => F (a, w)) 2 π := by
  filter_upwards [ae_lt_top' (aemeasurable_evariance_prod_right hF) h, hF.prodMk_left]
    with a ha hma
  exact memLp_two_of_evariance_ne_top hma ha.ne

/-- If `F` is almost everywhere strongly measurable on the product of two s-finite measures, and
the lower integrals of the extended variances of its sections in either coordinate are both finite,
then `F` is square-integrable. -/
theorem memLp_two_prod_of_lintegral_evariance_ne_top [SFinite ν] [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (h₁ : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞)
    (h₂ : ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π ≠ ∞) : MemLp F 2 (ν.prod π) := by
  rcases eq_or_ne (ν Set.univ) ∞ with hν | hν
  · -- Under a first factor of infinite mass, the section extended variances in the first
    -- coordinate bound the second moment of `F`.
    refine hF.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr ?_
    rw [← lintegral_prod_swap]
    exact (lintegral_enorm_sq_prod_le_lintegral_evariance hν).trans_lt h₂.lt_top
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  -- Centering each section in the first coordinate gives a square-integrable function.
  have hm : AEStronglyMeasurable (fun w => ∫ a, F (a, w) ∂ν) π :=
    hF.prod_swap.integral_prod_right'
  have hGm : AEStronglyMeasurable (fun p : α × β => F p - ∫ a, F (a, p.2) ∂ν) (ν.prod π) :=
    hF.sub hm.comp_snd
  have hGL : MemLp (fun p : α × β => F p - ∫ a, F (a, p.2) ∂ν) 2 (ν.prod π) := by
    refine hGm.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr ?_
    rw [lintegral_prod_symm _ (hGm.eNorm.pow_const 2)]
    simpa only [evariance] using h₂.lt_top
  -- Almost every section in the second coordinate is square-integrable, both before and after
  -- centering in the first coordinate, so the centering function is square-integrable.
  obtain ⟨a, ha, hsec⟩ := ((ae_memLp_two_prod_right_of_lintegral_evariance_ne_top hF h₁).and
    hGL.ae_memLp_prod_right).exists
  have hmL : MemLp (fun w => ∫ a, F (a, w) ∂ν) 2 π := by
    convert ha.sub hsec using 1
    ext w
    simp
  convert hGL.add (hmL.comp_snd ν) using 1
  ext p
  simp

/-- If an observable is almost everywhere strongly measurable on the product of any measure and an
s-finite measure, the lower integral of the extended variances of its sections in the second
coordinate is finite, and the extended variance of the integrals of those sections is finite, then
the observable is square-integrable. -/
theorem memLp_two_prod_of_evariance_ne_top [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (hslice : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞)
    (hmean : evariance (fun a => ∫ w, F (a, w) ∂π) ν ≠ ∞) : MemLp F 2 (ν.prod π) := by
  rcases eq_or_ne (π Set.univ) ∞ with hπ | hπ
  · -- Under a second factor of infinite mass, the section extended variances in the second
    -- coordinate bound the second moment of `F`.
    exact hF.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr
      ((lintegral_enorm_sq_prod_le_lintegral_evariance hπ).trans_lt hslice.lt_top)
  have : IsFiniteMeasure π := ⟨lt_top_iff_ne_top.mpr hπ⟩
  have hsl := ae_memLp_two_prod_right_of_lintegral_evariance_ne_top hF hslice
  have hmL := memLp_two_of_evariance_ne_top hF.integral_prod_right' hmean
  have hvar : Integrable (fun a => variance (fun w => F (a, w)) π) ν := by
    simpa only [variance] using
      integrable_toReal_of_lintegral_ne_top (aemeasurable_evariance_prod_right hF) hslice
  -- Each section's second moment is its variance minus `(mass - 2)` times its squared integral.
  rw [memLp_two_iff_integrable_sq hF, integrable_prod_iff (f := fun p ↦ F p ^ 2) (hF.pow 2)]
  refine ⟨hsl.mono fun a ha => ha.integrable_sq,
    (hvar.sub (hmL.integrable_sq.const_mul (π.real Set.univ - 2))).congr ?_⟩
  filter_upwards [hsl] with a ha
  simp only [Pi.sub_apply, variance_eq_integral_sq_add ha, Real.norm_of_nonneg (sq_nonneg _),
    Pi.pow_apply]
  ring

/-- The law of total variance on the product of a finite measure and a probability measure: the
extended variance of `F` is the lower integral against the first factor of the extended variances
of its sections in the second coordinate plus the extended variance, under the first factor, of
its averages over the second coordinate. The observable `F` need only be almost everywhere strongly
measurable with respect to the product measure; when it is not square-integrable, both sides are
infinite. -/
theorem evariance_prod_eq [IsFiniteMeasure ν] [IsProbabilityMeasure π]
    (hF : AEStronglyMeasurable F (ν.prod π)) :
    evariance F (ν.prod π) = ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν +
      evariance (fun a => ∫ w, F (a, w) ∂π) ν := by
  by_cases hL : MemLp F 2 (ν.prod π)
  swap
  · rw [evariance_eq_top hF hL, eq_comm, ENNReal.add_eq_top]
    by_contra h
    exact hL (memLp_two_prod_of_evariance_ne_top hF (h ∘ .inl) (h ∘ .inr))
  let K : α → Measure (α × β) := fun a => π.map (Prod.mk a)
  have hK : AEMeasurable K ν := Measurable.map_prodMk_left.aemeasurable
  have hprob : ∀ᵐ a ∂ν, IsProbabilityMeasure (K a) :=
    .of_forall fun _ => inferInstance
  have hmass : ∀ᵐ a ∂ν, K a Set.univ ≤ (1 : ℝ≥0) := hprob.mono fun _ _ ↦ by simp
  have hbind : ν.bind K = ν.prod π := (Measure.prod_eq_of_sfinite ν π).symm
  have hX : MemLp F 2 (ν.bind K) := hbind ▸ hL
  have hae := ((Measure.memLp_two_bind_iff hK hX.aestronglyMeasurable).mp hX).1
  have hslice : ∀ᵐ a ∂ν, variance F (K a) = variance (fun w => F (a, w)) π ∧
      ∫ x, F x ∂K a = ∫ w, F (a, w) ∂π ∧ MemLp (fun w => F (a, w)) 2 π := by
    filter_upwards [hae] with a ha
    have hmp : AEMeasurable (Prod.mk a) π := measurable_prodMk_left.aemeasurable
    exact ⟨variance_map ha.aestronglyMeasurable.aemeasurable hmp,
      integral_map hmp ha.aestronglyMeasurable, ha.comp_of_map hmp⟩
  have hmean : MemLp (fun a => ∫ w, F (a, w) ∂π) 2 ν :=
    (Measure.memLp_integral_bind one_le_two hK hmass hX).ae_eq (hslice.mono fun a ha => ha.2.1)
  have hvarint : Integrable (fun a => variance (fun w => F (a, w)) π) ν := by
    refine (integrable_covariance_bind hK hmass hX hX).congr ?_
    filter_upwards [hae, hslice] with a ha hs
    rw [covariance_self ha.aestronglyMeasurable.aemeasurable, hs.1]
  have hlint : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν =
      ENNReal.ofReal (∫ a, variance (fun w => F (a, w)) π ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvarint
      (Filter.Eventually.of_forall fun a => variance_nonneg _ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hslice] with a ha
    exact (ofReal_variance ha.2.2).symm
  have hvar := variance_bind hK hprob hX
  rw [hbind] at hvar
  rw [hlint, ← ofReal_variance hmean, ← ofReal_variance hL,
    ← ENNReal.ofReal_add (integral_nonneg fun a => variance_nonneg _ _) (variance_nonneg _ _),
    hvar, integral_congr_ae (hslice.mono fun a ha => ha.1),
    variance_congr (hslice.mono fun a ha => ha.2.1)]

end ProdSections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {π : Measure β}
  [SFinite ν] [SFinite π] {F : α × β → ℝ}

/-- Jensen's inequality for the variance of an integral: for `F` integrable on the product of two
s-finite measures, the extended variance of its integral over the second coordinate is at most the
mass of the second factor times the lower integral over the second coordinate of the extended
variances of its sections in the first coordinate. For a probability measure on the second factor
this bounds the extended variance of the average by the lower integral of the extended variances of
the sections. The proof applies Minkowski's integral inequality in `L²` to the sections centered in
the first coordinate. -/
theorem _root_.MeasureTheory.Integrable.evariance_integral_prod_le
    (hint : Integrable F (ν.prod π)) :
    evariance (fun a => ∫ w, F (a, w) ∂π) ν ≤
      π Set.univ * ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
  -- Center each section in the first coordinate.
  set G : α → β → ℝ := fun a w => F (a, w) - ∫ a', F (a', w) ∂ν with hG_def
  have hmint : Integrable (fun w => ∫ a, F (a, w) ∂ν) π := hint.integral_prod_right
  have hG : AEStronglyMeasurable (Function.uncurry G) (ν.prod π) := hint.1.sub hmint.1.comp_snd
  -- The integrals of the centered sections over the second coordinate are the centered integrals.
  have hc : ∀ᵐ a ∂ν, (∫ w, F (a, w) ∂π) - ∫ a', ∫ w, F (a', w) ∂π ∂ν = ∫ w, G a w ∂π := by
    filter_upwards [hint.prod_right_ae] with a ha
    rw [hG_def, integral_sub ha hmint, ← integral_prod_symm _ hint, integral_prod _ hint]
  -- The squared `L²(ν)` seminorms of the centered sections are their extended variances.
  have hsec : ∀ᵐ w ∂π, eLpNorm (fun a => G a w) 2 ν ^ 2 = evariance (fun a => F (a, w)) ν := by
    filter_upwards [hint.1.prod_swap.prodMk_left] with w hw
    exact hw.evariance_eq_eLpNorm_sub_integral_sq.symm
  have hJ := rpow_lintegral_le_measure_univ_rpow_mul (μ := π)
    (u := fun w => eLpNorm (fun a => G a w) 2 ν) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hJ
  simp only [ENNReal.rpow_two] at hJ
  calc evariance (fun a => ∫ w, F (a, w) ∂π) ν
      = eLpNorm (fun a => ∫ w, G a w ∂π) 2 ν ^ 2 := by
        rw [hint.integral_prod_left.1.evariance_eq_eLpNorm_sub_integral_sq, eLpNorm_congr_ae hc]
    _ ≤ (∫⁻ w, eLpNorm (fun a => G a w) 2 ν ∂π) ^ 2 := by
        gcongr
        exact eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hG one_le_two ENNReal.ofNat_ne_top
    _ ≤ π Set.univ * ∫⁻ w, eLpNorm (fun a => G a w) 2 ν ^ 2 ∂π := hJ
    _ = π Set.univ * ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
        rw [lintegral_congr_ae hsec]

omit [SFinite π] in
/-- The two-factor Efron--Stein inequality on the product of an s-finite measure and a probability
measure. The function `F` need only be almost everywhere strongly measurable with respect to the
product measure; when it is not square-integrable, both sides are infinite. -/
theorem evariance_prod_le [IsProbabilityMeasure π] (hF : AEStronglyMeasurable F (ν.prod π)) :
    evariance F (ν.prod π) ≤ ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν +
      ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
  rcases eq_or_ne (ν Set.univ) ∞ with hν | hν
  · -- Under a first factor of infinite mass, almost every section in the first coordinate has
    -- integral zero, hence so does `F`, and the section extended variances in the first
    -- coordinate bound the second moment of `F`.
    rcases eq_or_ne (∫⁻ w, evariance (fun a => F (a, w)) ν ∂π) ∞ with h₂ | h₂
    · simp only [h₂, add_top, le_top]
    have hae : ∀ᵐ w ∂π, ∫ a, F (a, w) ∂ν = 0 := by
      filter_upwards [ae_lt_top' (aemeasurable_evariance_prod_right hF.prod_swap) h₂] with w hw
      exact integral_eq_zero_of_evariance_ne_top hν hw.ne
    have hmean : ∫ p, F p ∂(ν.prod π) = 0 := by
      by_cases hint : Integrable F (ν.prod π)
      · rw [integral_prod_symm _ hint, integral_congr_ae hae, integral_zero]
      · exact integral_undef hint
    calc evariance F (ν.prod π) = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(ν.prod π) := by
          simp only [evariance, hmean, sub_zero]
      _ = ∫⁻ p, ‖F p.swap‖ₑ ^ 2 ∂(π.prod ν) := (lintegral_prod_swap _).symm
      _ ≤ ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π :=
          lintegral_enorm_sq_prod_le_lintegral_evariance hν
      _ ≤ _ := le_add_self
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
  by_cases hL : MemLp F 2 (ν.prod π)
  · rw [evariance_prod_eq hF]
    gcongr
    simpa only [measure_univ, one_mul] using (hL.integrable one_le_two).evariance_integral_prod_le
  rw [evariance_eq_top hF hL, top_le_iff, ENNReal.add_eq_top]
  by_contra h
  exact hL (memLp_two_prod_of_lintegral_evariance_ne_top hF (h ∘ .inl) (h ∘ .inr))

/-- The variance of `f` in coordinate `i`, with the other coordinates frozen at `x`, is a
measurable function of `x`. -/
theorem measurable_evariance_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) (i : ι) [SFinite (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable fun x => evariance (fun y => f (Function.update x i y)) (μ i) :=
  measurable_evariance_prod_right (π := μ i)
    (F := fun p : (∀ i, α i) × α i => f (Function.update p.1 i p.2)) (hf.comp measurable_update')

end TauCeti.Probability
