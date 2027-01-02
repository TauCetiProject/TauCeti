/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Integrals and bounds against normalized smooth bumps

For every measure, `f.normed μ` is integrable and supported in the open ball of radius
`f.rOut`. If the normalizing integral vanishes or is undefined, the normalized bump is zero.
A bound on the distance between two functions on that ball bounds the distance between
their weighted integrals if their difference is a.e. strongly measurable
(`ContDiffBump.dist_integral_normed_smul_le`).

For a locally finite measure positive on nonempty open sets, every ball of positive radius
contains the support of a smooth bump of mass one. This works in any real normed space with
smooth bumps, even if the ball itself has infinite mass.

Now let `f` be a smooth bump centred at `c` in a finite-dimensional real normed space, with
a locally finite measure positive on nonempty open sets. Its normalized
form `f.normed μ` is continuous with compact support, so it makes every continuous function
integrable. Since it vanishes off the closed ball of radius `f.rOut` around `c`, an integral against
it may be taken over that compact ball, with the pullback of `μ`, which is a finite measure. There
`f.normed μ` still has integral one and averages constants to themselves.

This file also supplements Mathlib's `ContDiffBump.normed` API with set-integral formulas,
half-space integrals, and scale-sharp pointwise bounds against an additive Haar measure `μ`, and
specializes them to `(TauCeti.ballBump x₀ hρ).normed μ`, which is supported in
`Metric.closedBall x₀ (ρ / 2) ⊆ Metric.ball x₀ ρ` and satisfies the scale-sharp bound
`‖(TauCeti.ballBump x₀ hρ).normed μ y‖ ≤ C * ρ ^ (-finrank ℝ E)` with `C` independent of `x₀`
and `ρ`.

The measure `f.normedMeasure μ` with density `f.normed μ` against `μ` is a probability measure
concentrated on that closed ball, and integrating against it is integrating against `f.normed μ`.

As the outer radius tends to zero, the value of the normalized bump at its centre tends to
infinity, since its integral is one over a ball of vanishing measure.

## Main declarations

* `ContDiffBump.integrable_normed'`, `ContDiffBump.hasCompactSupport_normed'`: integrability
  and, in finite dimension, compact support for arbitrary measures.
* `MeasureTheory.exists_contDiff_bump` gives a nonnegative smooth bump of mass one supported
  inside any ball of positive radius.
* `MeasureTheory.exists_contDiff_hasCompactSupport_integral_eq_one`: in finite dimension, a smooth
  complex function with compact support and integral one.
* `MeasureTheory.exists_contDiff_hasCompactSupport_integral_norm_sq_pos`: in finite dimension, every
  ball of positive radius contains the support of a smooth complex function with compact support
  and positive squared `L²` norm.
* `ContDiffBump.integrable_normed_smul`: bump-weighted continuous functions are integrable.
* `ContDiffBump.integrable_normed_mul_id`, `ContDiffBump.integral_normed_mul_id`,
  `ContDiffBump.integral_normed_mul_sub`: a centered real bump has zero first moment,
  so its average of `t ↦ x - t` equals `x`.
* `ContDiffBump.integral_closedBall_normed_smul`: bump-weighted integrals over the closed ball of
  radius `f.rOut` are integrals over the whole space.
* `ContDiffBump.integral_closedBall_normed_smul_const`: over that closed ball, the normalized bump
  averages a constant to itself.
* `ContDiffBump.normedMeasure`: the probability measure with density `f.normed μ`, with
  `ContDiffBump.integral_normedMeasure`, `ContDiffBump.integrable_normedMeasure_iff` and
  `ContDiffBump.ae_mem_closedBall_normedMeasure`.
* `ContDiffBump.tendsto_normed_center_atTop`: normalized bumps with outer radii tending to zero
  tend to infinity at their centre.
* `ContDiffBump.setIntegral_normed_of_integral_ne_zero`: if the normalizing integral is nonzero,
  integrating `f.normed μ` over any superset of `Metric.ball c f.rOut` yields `1`.
* `ContDiffBump.setIntegral_normed`: the closed-ball version for locally finite measures positive
  on nonempty open sets in finite dimension.
* `ContDiffBump.integral_abs_normed_add_mul_le`,
  `ContDiffBump.abs_integral_normed_add_mul_sub_one_le`: perturbing `f.normed μ` (for `f` centred
  at `0`) by a continuous linear form `ℓ` to `(1 + ℓ) * f.normed μ` changes its integral by at most
  `‖ℓ‖ * f.rOut` and keeps the integral of its absolute value at most `1 + ‖ℓ‖ * f.rOut`.
* `ContDiffBump.setIntegral_normed_halfSpace`: integrating `f.normed μ` (for `f` centered at `0`)
  over the closed half-space `{y : E | 0 ≤ L y}` defined by any nonzero `L : E →L[ℝ] ℝ` yields
  `1 / 2`.
* `ContDiffBump.measure_closedBall_le_ofReal_of_integral_le`: a measure `ν` with
  `∫ f dν ≤ M ∫ f dμ`, for an additive Haar measure `μ`, gives `closedBall c f.rIn` measure at most
  `M f.rOut ^ finrank ℝ E μ (closedBall 0 1)`.
* `ContDiffBump.norm_normed_le`: explicit `O(f.rOut ^ (-finrank ℝ E))` pointwise bound on
  `f.normed μ` when `f.rOut ≤ K * f.rIn`.
* `ContDiffBump.normed_sub_eq_zero_of_notMem_ball`,
  `ContDiffBump.norm_normed_sub_le_div_measureReal_ball`, `ContDiffBump.integral_normed_sub`: the
  kernel `z ↦ f.normed μ (x - z)` of the mollification at `x` is a weight of integral `1` on the
  ball of radius `f.rOut` about `x`, bounded by a multiple of the uniform one.
* `TauCeti.tsupport_normed_ballBump_subset_ball`, `TauCeti.norm_normed_ballBump_le`,
  `TauCeti.exists_norm_normed_ballBump_le`: support containment inside `Metric.ball x₀ ρ` and
  explicit `O(ρ ^ (-finrank ℝ E))` pointwise bound for `(ballBump x₀ hρ).normed μ`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff Topology

namespace ContDiffBump

/-- The first-moment integrand of a normalized bump on the real line is integrable. -/
theorem integrable_normed_mul_id (φ : ContDiffBump (0 : ℝ)) :
    Integrable (fun t : ℝ ↦ φ.normed volume t * t) :=
  (φ.continuous_normed.mul continuous_id).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right

/-- The first moment of a normalized bump centered at zero is zero. -/
theorem integral_normed_mul_id (φ : ContDiffBump (0 : ℝ)) :
    ∫ t : ℝ, φ.normed volume t * t = 0 := by
  exact integral_eq_zero_of_odd (Eventually.of_forall fun t ↦ by simp [φ.normed_neg])

/-- Averaging the function `t ↦ x - t` against a normalized bump centered at zero yields `x`. -/
theorem integral_normed_mul_sub (φ : ContDiffBump (0 : ℝ)) (x : ℝ) :
    ∫ t : ℝ, φ.normed volume t * (x - t) = x := by
  simp_rw [mul_sub]
  rw [integral_sub (φ.integrable_normed.mul_const _) φ.integrable_normed_mul_id,
    integral_mul_const, φ.integral_normed, φ.integral_normed_mul_id, one_mul, sub_zero]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] {c : E} (f : ContDiffBump c)

/-- Normalization cannot enlarge the support, even when the normalizing integral vanishes. -/
theorem support_normed_subset (μ : Measure E) :
    Function.support (f.normed μ) ⊆ ball c f.rOut := by
  rw [← f.support_eq]
  exact fun t ht h ↦ ht (by simp [normed_def, h])

/-- The normalized bump has topological support in the closed ball for any measure. -/
theorem tsupport_normed_subset (μ : Measure E) :
    tsupport (f.normed μ) ⊆ closedBall c f.rOut :=
  closure_minimal ((f.support_normed_subset μ).trans ball_subset_closedBall) isClosed_closedBall

/-- In finite dimension the normalized bump has compact support for every measure. -/
theorem hasCompactSupport_normed' [FiniteDimensional ℝ E] (μ : Measure E) :
    HasCompactSupport (f.normed μ) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (f.tsupport_normed_subset μ)

/-- A reflected translate of a normalized bump is smooth. -/
theorem contDiff_normed_sub (ρ : ContDiffBump c) (μ : Measure E) (x : E)
    {n : ℕ∞} : ContDiff ℝ n fun y ↦ ρ.normed μ (x - y) :=
  ρ.contDiff_normed.comp (contDiff_const.sub contDiff_id)

/-- A reflected translate of a normalized bump has compact support in finite dimensions. -/
theorem hasCompactSupport_normed_sub (ρ : ContDiffBump c) (μ : Measure E) (x : E)
    [FiniteDimensional ℝ E] :
    HasCompactSupport fun y ↦ ρ.normed μ (x - y) :=
  (ρ.hasCompactSupport_normed' μ).comp_homeomorph (Homeomorph.subLeft x)

/-- The measure with density `f.normed μ` against `μ`. It is a probability measure when the
normalizing integral is nonzero. -/
noncomputable def normedMeasure (μ : Measure E) : Measure E :=
  μ.withDensity fun x ↦ ENNReal.ofReal (f.normed μ x)

/-- Every `μ`-almost everywhere property holds almost everywhere for the normalized bump. -/
theorem normedMeasure_absolutelyContinuous (μ : Measure E) : f.normedMeasure μ ≪ μ :=
  withDensity_absolutelyContinuous μ _

variable {μ : Measure E}

/-- If the bump has integral zero (including the nonintegrable case), its normalization is zero. -/
theorem normed_eq_zero_of_integral_eq_zero (h : ∫ t, f t ∂μ = 0) : f.normed μ = 0 := by
  ext t
  simp [normed_def, h]

/-- If the normalizing integral is nonzero, the normalized bump has integral one on every
set containing its support. No finite-dimensionality or regularity of the measure is needed. -/
theorem setIntegral_normed_of_integral_ne_zero (h : ∫ t, f t ∂μ ≠ 0) {s : Set E}
    (hs : ball c f.rOut ⊆ s) : ∫ y in s, f.normed μ y ∂μ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (Function.support_subset_iff'.1 ((f.support_normed_subset μ).trans hs))]
  simp only [normed_def, integral_div, div_self h]

/-- The normalized bump is integrable for every measure, since it vanishes when the
original bump is not integrable. -/
theorem integrable_normed' (μ : Measure E) : Integrable (f.normed μ) μ := by
  by_cases h : Integrable f μ
  · exact h.div_const _
  · rw [f.normed_eq_zero_of_integral_eq_zero (integral_undef h)]
    exact integrable_zero _ _ _

/-- A uniform distance bound on the outer ball passes to integrals weighted by a normalized
bump. Only the difference needs to be a.e. strongly measurable. If either weighted function
is nonintegrable, so is the other, and both integrals vanish. -/
theorem dist_integral_normed_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : E → F} {B : ℝ} (hm : AEStronglyMeasurable (fun t ↦ a t - b t) μ)
    (hB : ∀ t ∈ ball c f.rOut, dist (a t) (b t) ≤ B) :
    dist (∫ t, f.normed μ t • a t ∂μ) (∫ t, f.normed μ t • b t ∂μ) ≤ B := by
  have hB0 := dist_nonneg.trans (hB c (mem_ball_self f.rOut_pos))
  have hi := f.integrable_normed' μ
  have hbound : ∀ᵐ t ∂μ, ‖f.normed μ t • (a t - b t)‖ ≤ f.normed μ t * B := by
    refine .of_forall fun t ↦ ?_
    by_cases ht : f.normed μ t = 0
    · simp [ht]
    rw [norm_smul, Real.norm_of_nonneg (f.nonneg_normed t), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hB t (f.support_normed_subset μ ht)) (f.nonneg_normed t)
  have hd : Integrable (fun t ↦ f.normed μ t • (a t - b t)) μ :=
    (hi.mul_const B).mono' (hi.aestronglyMeasurable.smul hm) hbound
  simp_rw [smul_sub] at hd
  by_cases ha : Integrable (fun t ↦ f.normed μ t • a t) μ
  · have hb : Integrable (fun t ↦ f.normed μ t • b t) μ :=
      (ha.sub hd).congr (.of_forall fun t ↦ by simp)
    rw [dist_eq_norm, ← integral_sub ha hb]
    simp_rw [← smul_sub]
    refine (norm_integral_le_of_norm_le (hi.mul_const B) hbound).trans ?_
    simp_rw [integral_mul_const, normed_def, integral_div]
    exact mul_le_of_le_one_left hB0 (div_self_le_one _)
  · have hb : ¬ Integrable (fun t ↦ f.normed μ t • b t) μ :=
      fun hb ↦ ha ((hb.add hd).congr (.of_forall fun t ↦ by simp))
    rwa [integral_undef ha, integral_undef hb, dist_self]

end

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {c : E} (f : ContDiffBump c) (μ : Measure E) [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure]

/-- Bump-weighted continuous functions are integrable. -/
theorem integrable_normed_smul {g : E → G} (hg : Continuous g) :
    Integrable (fun x ↦ f.normed μ x • g x) μ :=
  (f.continuous_normed.smul hg).integrable_of_hasCompactSupport
    f.hasCompactSupport_normed.smul_right

/-- An integral against a normalized bump over the closed ball of radius `f.rOut`, with the
pullback of `μ`, is the integral over the whole space. -/
theorem integral_closedBall_normed_smul (g : E → G) :
    ∫ x : closedBall c f.rOut, f.normed μ x • g x ∂(μ.comap (↑)) =
      ∫ x, f.normed μ x • g x ∂μ := by
  rw [integral_subtype_comap measurableSet_closedBall (fun x ↦ f.normed μ x • g x)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport (f := f.normed μ) (by rwa [f.tsupport_normed_eq]),
      zero_smul]

/-- A normalized bump has integral one over the closed ball of radius `f.rOut`. -/
theorem integral_closedBall_normed :
    ∫ x : closedBall c f.rOut, f.normed μ x ∂(μ.comap (↑)) = 1 := by
  have h := f.integral_closedBall_normed_smul μ (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, f.integral_normed]

omit [μ.IsOpenPosMeasure] in
/-- Bump-weighted constants are integrable over the closed ball of radius `f.rOut`. -/
theorem integrable_closedBall_normed_smul_const (z : G) :
    Integrable (fun x : closedBall c f.rOut ↦ f.normed μ x • z) (μ.comap (↑)) :=
  ((f.continuous_normed.comp continuous_subtypeVal).smul continuous_const)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Over the closed ball of radius `f.rOut`, a normalized bump averages a constant to itself. -/
theorem integral_closedBall_normed_smul_const [CompleteSpace G] (z : G) :
    ∫ x : closedBall c f.rOut, f.normed μ x • z ∂(μ.comap (↑)) = z := by
  rw [integral_smul_const, f.integral_closedBall_normed, one_smul]

instance : IsProbabilityMeasure (f.normedMeasure μ) :=
  ⟨by rw [normedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal f.integrable_normed (ae_of_all _ f.nonneg_normed),
    f.integral_normed, ENNReal.ofReal_one]⟩

omit [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- Integrating against `f.normedMeasure μ` is integrating against the density `f.normed μ`. -/
theorem integral_normedMeasure (g : E → G) :
    ∫ x, g x ∂f.normedMeasure μ = ∫ x, f.normed μ x • g x ∂μ := by
  rw [normedMeasure, integral_withDensity_eq_integral_toReal_smul
    f.continuous_normed.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [f.nonneg_normed]

omit [FiniteDimensional ℝ E] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- A function is integrable against `f.normedMeasure μ` exactly when its product with the density
`f.normed μ` is integrable against `μ`. -/
theorem integrable_normedMeasure_iff {g : E → G} :
    Integrable g (f.normedMeasure μ) ↔ Integrable (fun x ↦ f.normed μ x • g x) μ := by
  rw [normedMeasure, integrable_withDensity_iff_integrable_smul'
    f.continuous_normed.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [f.nonneg_normed]

/-- The measure `f.normedMeasure μ` is concentrated on the closed ball of radius `f.rOut`. -/
theorem ae_mem_closedBall_normedMeasure : ∀ᵐ x ∂f.normedMeasure μ, x ∈ closedBall c f.rOut :=
  (ae_withDensity_iff f.continuous_normed.measurable.ennreal_ofReal).2
    (ae_of_all _ fun x hx ↦ ball_subset_closedBall <| by
      rw [← f.support_normed_eq (μ := μ)]
      exact fun h ↦ hx (by simp [h]))

omit [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- **Normalized bumps blow up at their centre.** In a nontrivial space, as the outer radii of
bumps `σ i` centred at `c` tend to zero, the values `(σ i).normed μ c` at the centre tend to
infinity: the bumps are one at `c`, and their integrals are at most the measures of the closed
balls of radius `(σ i).rOut`, which tend to zero. -/
theorem tendsto_normed_center_atTop [Nontrivial E] [μ.IsAddHaarMeasure] {ι : Type*}
    {l : Filter ι} {σ : ι → ContDiffBump c} (hσ : Tendsto (fun i ↦ (σ i).rOut) l (𝓝 0)) :
    Tendsto (fun i ↦ (σ i).normed μ c) l atTop := by
  have hval (i : ι) : (σ i).normed μ c = (∫ x, σ i x ∂μ)⁻¹ := by
    rw [normed_def, (σ i).one_of_mem_closedBall (mem_closedBall_self (σ i).rIn_pos.le), one_div]
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  have hlim : Tendsto (fun i ↦ (σ i).rOut ^ Module.finrank ℝ E * μ.real (ball 0 1)) l (𝓝 0) := by
    simpa [zero_pow hd] using (hσ.pow (Module.finrank ℝ E)).mul_const (μ.real (ball 0 1))
  have hint : Tendsto (fun i ↦ ∫ x, σ i x ∂μ) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun i ↦ (σ i).integral_pos.le)
      (fun i ↦ ((σ i).integral_le_measure_closedBall μ).trans_eq
        (μ.addHaar_real_closedBall c (σ i).rOut_pos.le)) hlim,
      Eventually.of_forall fun i ↦ (σ i).integral_pos⟩
  simp_rw [hval]
  exact tendsto_inv_nhdsGT_zero.comp hint

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E]

/-- For a locally finite measure `μ` positive on nonempty open sets, integrating `f.normed μ` over
any set `s` containing `Metric.closedBall c f.rOut` yields `1`. -/
theorem setIntegral_normed [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
    {c : E} (f : ContDiffBump c) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {s : Set E} (hs : closedBall c f.rOut ⊆ s) :
    ∫ y in s, f.normed μ y ∂μ = 1 :=
  f.setIntegral_normed_of_integral_ne_zero
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero f.hasCompactSupport f.nonneg'
      (f.eventuallyEq_one.eq_of_nhds.trans_ne one_ne_zero)).ne' (ball_subset_closedBall.trans hs)

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- On the support of the normalized bump `f.normed μ` centred at `0`, a continuous linear form
`ℓ` is bounded by `‖ℓ‖ * f.rOut`, so `|ℓ y * f.normed μ y| ≤ ‖ℓ‖ * f.rOut * f.normed μ y`. -/
theorem abs_mul_normed_le (f : ContDiffBump (0 : E)) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (ℓ : E →L[ℝ] ℝ) (y : E) :
    |ℓ y * f.normed μ y| ≤ ‖ℓ‖ * f.rOut * f.normed μ y := by
  by_cases hy : f.normed μ y = 0
  · simp [hy]
  have hy' : ‖y‖ ≤ f.rOut := (mem_ball_zero_iff.1 ((f.support_normed_eq (μ := μ)).subset hy)).le
  have hℓ := ℓ.le_opNorm y
  rw [Real.norm_eq_abs] at hℓ
  rw [abs_mul, abs_of_nonneg (f.nonneg_normed y)]
  exact mul_le_mul_of_nonneg_right (hℓ.trans (mul_le_mul_of_nonneg_left hy' (norm_nonneg ℓ)))
    (f.nonneg_normed y)

/-- For a continuous linear form `ℓ` and the normalized bump `ρ = f.normed μ` centred at `0`,
`∫ |ρ + ℓ ρ| ≤ 1 + ‖ℓ‖ * f.rOut`. -/
theorem integral_abs_normed_add_mul_le (f : ContDiffBump (0 : E)) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (ℓ : E →L[ℝ] ℝ) :
    ∫ y, |f.normed μ y + ℓ y * f.normed μ y| ∂μ ≤ 1 + ‖ℓ‖ * f.rOut := by
  have hρ : Integrable (f.normed μ) μ := f.integrable_normed
  calc ∫ y, |f.normed μ y + ℓ y * f.normed μ y| ∂μ
      ≤ ∫ y, (f.normed μ y + ‖ℓ‖ * f.rOut * f.normed μ y) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hρ.add (hρ.const_mul _)) (Eventually.of_forall fun y ↦ (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (f.nonneg_normed y)]
            exact add_le_add le_rfl (f.abs_mul_normed_le μ ℓ y)))
    _ = 1 + ‖ℓ‖ * f.rOut := by
      rw [integral_add hρ (hρ.const_mul _), integral_const_mul, f.integral_normed, mul_one]

/-- For a continuous linear form `ℓ` and the normalized bump `ρ = f.normed μ` centred at `0`,
`|∫ (ρ + ℓ ρ) - 1| ≤ ‖ℓ‖ * f.rOut`. -/
theorem abs_integral_normed_add_mul_sub_one_le (f : ContDiffBump (0 : E)) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (ℓ : E →L[ℝ] ℝ) :
    |(∫ y, (f.normed μ y + ℓ y * f.normed μ y) ∂μ) - 1| ≤ ‖ℓ‖ * f.rOut := by
  have hρ : Integrable (f.normed μ) μ := f.integrable_normed
  have hint : Integrable (fun y ↦ ℓ y * f.normed μ y) μ :=
    (ℓ.continuous.mul f.continuous_normed).integrable_of_hasCompactSupport
      f.hasCompactSupport_normed.mul_left
  rw [integral_add hρ hint, f.integral_normed, add_sub_cancel_left]
  calc |∫ y, ℓ y * f.normed μ y ∂μ| ≤ ∫ y, |ℓ y * f.normed μ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, ‖ℓ‖ * f.rOut * f.normed μ y ∂μ := integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hρ.const_mul _)
        (Eventually.of_forall (f.abs_mul_normed_le μ ℓ))
    _ = ‖ℓ‖ * f.rOut := by rw [integral_const_mul, f.integral_normed, mul_one]

section AddHaar

/-- Integrating `f.normed μ` (for any smooth bump `f` centered at `0`) over the closed half-space
`{y : E | 0 ≤ L y}` defined by any nonzero continuous linear functional `L : E →L[ℝ] ℝ` yields
`1 / 2`. -/
theorem setIntegral_normed_halfSpace (f : ContDiffBump (0 : E)) (μ : Measure E) [μ.IsAddHaarMeasure]
    {L : E →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∫ y in {y : E | 0 ≤ L y}, f.normed μ y ∂μ = (1 : ℝ) / 2 := by
  simpa [f.integral_normed, one_div] using
    MeasureTheory.setIntegral_halfSpace_of_even (μ := μ) (φ := f.normed μ)
      (.of_forall fun y ↦ f.normed_neg y) hL

/-- Explicit `O(f.rOut ^ (-finrank ℝ E))` pointwise bound on `f.normed μ` with respect to an
additive Haar measure `μ` whenever `f.rOut ≤ K * f.rIn`. -/
theorem norm_normed_le {c : E} (f : ContDiffBump c) (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : ℝ) (hK : f.rOut ≤ K * f.rIn) (y : E) :
    ‖f.normed μ y‖ ≤
      (K ^ finrank ℝ E / μ.real (closedBall (0 : E) 1)) * f.rOut ^ (-(finrank ℝ E : ℝ)) := by
  rw [Real.norm_of_nonneg (f.nonneg_normed y)]
  refine (f.normed_le_div_measure_closedBall_rOut μ K hK y).trans (le_of_eq ?_)
  rw [Measure.addHaar_real_closedBall' μ c f.rOut_pos.le, Real.rpow_neg f.rOut_pos.le,
    Real.rpow_natCast]
  ring

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The kernel `z ↦ f.normed μ (x - z)` of the mollification at `x` by a bump `f` centred at `0`
vanishes off the ball of radius `f.rOut` about `x`. -/
theorem normed_sub_eq_zero_of_notMem_ball (f : ContDiffBump (0 : E)) (μ : Measure E) {x z : E}
    (hz : z ∉ ball x f.rOut) : f.normed μ (x - z) = 0 := by
  refine Function.notMem_support.1 fun h ↦ hz ?_
  rw [mem_ball, dist_comm, dist_eq_norm]
  exact mem_ball_zero_iff.1 (f.support_normed_subset μ h)

/-- If `f.rOut ≤ K f.rIn`, the kernel `z ↦ f.normed μ (x - z)` of the mollification at `x` is at
most `K ^ n / μ(B)`, where `B` is the ball of radius `f.rOut` about `x` and `n = finrank ℝ E`. The
constant is a nonnegative real, as in `TauCeti.infEDist_integral_smul_le` and the other bounds for
weighted averages. -/
theorem norm_normed_sub_le_div_measureReal_ball (f : ContDiffBump (0 : E)) (μ : Measure E)
    [μ.IsAddHaarMeasure] {K : ℝ} (hK : f.rOut ≤ K * f.rIn) (x z : E) :
    ‖f.normed μ (x - z)‖ ≤ (K ^ finrank ℝ E).toNNReal / μ.real (ball x f.rOut) := by
  have hK0 : 0 < K := pos_of_mul_pos_left (f.rOut_pos.trans_le hK) f.rIn_pos.le
  have hball : μ.real (ball x f.rOut) = μ.real (closedBall (0 : E) f.rOut) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos μ x f.rOut_pos,
      Measure.addHaar_closedBall μ 0 f.rOut_pos.le]
  rw [Real.norm_of_nonneg (f.nonneg_normed _), hball, Real.coe_toNNReal _ (by positivity)]
  exact f.normed_le_div_measure_closedBall_rOut μ K hK _

/-- The kernel `z ↦ f.normed μ (x - z)` of the mollification at `x` has integral `1`. -/
@[simp]
theorem integral_normed_sub (f : ContDiffBump (0 : E)) (μ : Measure E) [μ.IsAddHaarMeasure]
    (x : E) : ∫ z, f.normed μ (x - z) ∂μ = 1 := by
  rw [integral_sub_left_eq_self (f.normed μ) μ x, f.integral_normed]

/-- If `∫ f dν ≤ M ∫ f dμ` for a smooth bump `f` centred at `c` and an additive Haar measure `μ`,
then `ν (closedBall c f.rIn) ≤ M f.rOut ^ n μ (closedBall 0 1)`, where `n = finrank ℝ E`. -/
theorem measure_closedBall_le_ofReal_of_integral_le {c : E} (f : ContDiffBump c)
    {ν μ : Measure E} [IsFiniteMeasureOnCompacts ν] [μ.IsAddHaarMeasure] {M : ℝ} (hM : 0 ≤ M)
    (h : ∫ x, f x ∂ν ≤ M * ∫ x, f x ∂μ) :
    ν (closedBall c f.rIn) ≤
      ENNReal.ofReal (M * (f.rOut ^ finrank ℝ E * μ.real (closedBall (0 : E) 1))) := by
  rw [← ofReal_measureReal (isCompact_closedBall c f.rIn).measure_lt_top.ne,
    ← Measure.addHaar_real_closedBall' μ c f.rOut_pos.le]
  exact ENNReal.ofReal_le_ofReal ((f.measure_closedBall_le_integral ν).trans
    (h.trans (by gcongr; exact f.integral_le_measure_closedBall μ)))

end AddHaar

end ContDiffBump

/-- In a space admitting smooth bumps, every ball of positive radius contains the support
of a nonnegative smooth function with integral one on every set containing the ball. -/
theorem MeasureTheory.exists_contDiff_bump {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ β : E → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x) ∧ tsupport β ⊆ ball a r ∧
      ∀ U, ball a r ⊆ U → ∫⁻ x in U, ENNReal.ofReal (β x) ∂μ = 1 := by
  -- The prescribed ball can have infinite mass. Choose a neighbourhood of finite mass.
  obtain ⟨s, hs, hμs⟩ := μ.finiteAt_nhds a
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (ball_mem_nhds a hr) hs)
  obtain ⟨b, hb⟩ := TauCeti.exists_contDiffBump_tsupport_subset_ball a hδ
  obtain ⟨hbr, hbs⟩ := subset_inter_iff.1 (hb.trans hδs)
  have hi : Integrable b μ :=
    (integrableOn_iff_integrable_of_support_subset ((subset_tsupport b).trans hbs)).1
      (Measure.integrableOn_of_bounded hμs.ne b.continuous.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ (Real.norm_of_nonneg b.nonneg).trans_le b.le_one))
  have hpos := integral_pos_of_integrable_nonneg_ne_zero b.continuous hi b.nonneg'
    (b.eventuallyEq_one.eq_of_nhds.trans_ne one_ne_zero)
  rw [b.tsupport_eq] at hbr
  refine ⟨b.normed μ, b.contDiff_normed, b.nonneg_normed, (b.tsupport_normed_subset μ).trans hbr,
    fun U hU ↦ ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (b.integrable_normed' μ).integrableOn
    (ae_of_all _ b.nonneg_normed),
    b.setIntegral_normed_of_integral_ne_zero hpos.ne' (ball_subset_closedBall.trans (hbr.trans hU)),
    ENNReal.ofReal_one]

/-- In a finite-dimensional real normed space with a locally finite measure positive on nonempty
open sets, there is a smooth complex function with compact support and integral one (a normalized
bump function). -/
theorem MeasureTheory.exists_contDiff_hasCompactSupport_integral_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ τ : E → ℂ, ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧ ∫ x, τ x ∂μ = 1 := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x ↦ (f.normed μ x : ℂ), Complex.ofRealCLM.contDiff.comp f.contDiff_normed,
    f.hasCompactSupport_normed.comp_left Complex.ofReal_zero, ?_⟩
  rw [integral_complex_ofReal, f.integral_normed, Complex.ofReal_one]

/-- In a finite-dimensional real normed space with a measure finite on compact sets and positive on
nonempty open sets, every ball of positive radius contains the support of a smooth complex function
with compact support and positive squared `L²` norm (a bump function). -/
theorem MeasureTheory.exists_contDiff_hasCompactSupport_integral_norm_sq_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ ball a r ∧
      0 < ∫ x, ‖f x‖ ^ 2 ∂μ := by
  obtain ⟨b, hb⟩ := TauCeti.exists_contDiffBump_tsupport_subset_ball a hr
  have hf : ContDiff ℝ ∞ fun x ↦ (b x : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hfc : HasCompactSupport fun x ↦ (b x : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨fun x ↦ b x, hf, hfc,
    (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero b).trans hb, ?_⟩
  refine (hf.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := a)
    (hfc.comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)) (fun _ ↦ sq_nonneg _) ?_
  simp [b.eventuallyEq_one.eq_of_nhds]

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] (μ : Measure E)

/-- The topological support of `(ballBump x₀ hρ).normed μ` is contained in `Metric.ball x₀ ρ`. -/
theorem tsupport_normed_ballBump_subset_ball (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    tsupport ((ballBump x₀ hρ).normed μ) ⊆ ball x₀ ρ := by
  refine ((ballBump x₀ hρ).tsupport_normed_subset μ).trans (closedBall_subset_ball ?_)
  rw [ballBump_rOut]
  exact half_lt_self hρ

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)

/-- Explicit `O(ρ ^ (-finrank ℝ E))` pointwise bound on `(ballBump x₀ hρ).normed μ` with respect to
an additive Haar measure `μ`, uniform in the center `x₀`, radius `ρ > 0`, and evaluation point
`y`. -/
theorem norm_normed_ballBump_le [μ.IsAddHaarMeasure] (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (y : E) :
    ‖(ballBump x₀ hρ).normed μ y‖ ≤
      (4 ^ finrank ℝ E / μ.real (ball (0 : E) 1)) * ρ ^ (-(finrank ℝ E : ℝ)) := by
  have hball : μ.real (closedBall (0 : E) 1) = μ.real (ball (0 : E) 1) := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · congr 1
      ext x
      simp [Subsingleton.elim x 0]
    · exact μ.addHaar_real_closedBall_eq_addHaar_real_ball 0 1
  rw [← hball]
  refine ((ballBump x₀ hρ).norm_normed_le μ 2 (by simp; linarith) y).trans (le_of_eq ?_)
  rw [ballBump_rOut, Real.rpow_neg (by positivity), Real.rpow_neg hρ.le, Real.rpow_natCast,
    Real.rpow_natCast, div_pow, inv_div]
  have h4 : (4 : ℝ) ^ finrank ℝ E = 2 ^ finrank ℝ E * 2 ^ finrank ℝ E := by
    rw [← mul_pow]; norm_num
  rw [h4]
  ring

/-- Existential form of `norm_normed_ballBump_le`: there is a nonnegative constant `C`, depending
only on the ambient space and Haar measure `μ`, such that
`‖(ballBump x₀ hρ).normed μ y‖ ≤ C * ρ ^ (-finrank ℝ E)`. -/
theorem exists_norm_normed_ballBump_le [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) (y : E),
      ‖(ballBump x₀ hρ).normed μ y‖ ≤ C * ρ ^ (-(finrank ℝ E : ℝ)) :=
  ⟨4 ^ finrank ℝ E / μ.real (ball (0 : E) 1), by positivity, norm_normed_ballBump_le μ⟩

end TauCeti
