/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# The Riesz measure of a function with the sub-mean-value property

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`Ω ⊆ E` be open, and let `u` be locally integrable on `Ω` and satisfy the **sub-mean-value
inequality on balls**: for almost every `x ∈ Ω`,

`u x ≤ ⨍ y in ball x r, u y ∂μ` for every `r > 0` with `closedBall x r ⊆ Ω`.

This file proves that the distributional Laplacian of `u` is nonnegative on `Ω`,
`∫ Δφ • u ∂μ ≥ 0` for every nonnegative test function `φ`, and hence that it is a positive Radon
measure `ν` on `Ω`, the **Riesz measure** of `u`: `∫ Δφ • u ∂μ = ∫ φ ∂ν` for every test function
`φ`. A nonnegative cutoff `ψ` equal to one on a compact `K ⊆ Ω` bounds its mass on `K`,
`ν K ≤ ∫ Δψ • u ∂μ ≤ ‖Δψ‖_∞ ∫_{tsupport ψ} |u| ∂μ`.

The hypothesis is the sub-mean-value inequality of subharmonic functions, in the form that holds
for continuous ones and, once they are known to be locally integrable and finite almost everywhere,
for the upper semicontinuous ones with values in `[-∞, ∞)` that are not identically `-∞` on a
connected `Ω` (Demailly, Chapter I, §4). It is stated almost everywhere so that the null set where
the latter are `-∞` does not matter.

The file also records how a Laplacian given by a measure transforms under `z ↦ x + c • z`. This
needs no sub-mean-value hypothesis: for any `u` whose distributional Laplacian on `Ω` is a measure
`ν`, the distributional Laplacian of `z ↦ u (x + c • z)` is the pullback of `ν`, scaled by
`c² |c|⁻ⁿ`. The factor `c²` comes from the chain rule for `Δ` and `|c|⁻ⁿ` from the change of
variables. This is the normalization between a ball `B(a, R)` and the unit ball for Riesz measures.

## The argument

The argument rests on the **second-order expansion of ball integrals**: for `f` of class `C²`
near `closedBall x r`, in dimension `n`,

`|∫_{ball x r} f - μ(ball x r) f x - r² / (2 (n + 2)) μ(ball x r) Δ f x|
  ≤ r² / (2 (n + 2)) μ(ball x r) sup_{y ∈ ball x r} |Δ f y - Δ f x|`
(`TauCeti.abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le`).

For a nonnegative test function `φ` and a small radius `r`, write `V = μ(ball 0 r)`. The
sub-mean-value inequality gives `φ y (∫_{ball y r} u - V u y) ≥ 0` for almost every `y`. Integrating
and exchanging the order of integration, which is a pairing of a convolution with the
indicator of a ball (`MeasureTheory.integral_mul_setIntegral_ball_eq`),

`0 ≤ ∫ φ (∫_{ball · r} u - V u) = ∫ u (∫_{ball · r} φ - V φ)`.

By the expansion applied to `φ`, the right side is `r² V / (2 (n + 2))` times
`∫ u Δφ + O(ω(r) ∫_L |u|)`, where `ω` is the modulus of continuity of `Δφ` and `L` a compact
neighbourhood of the support of `φ` in `Ω`. Dividing by `r² V / (2 (n + 2))` and letting `r` tend
to zero gives `∫ Δφ • u ≥ 0`. The measure is then the Riesz–Markov–Kakutani representation of
this nonnegative functional (`Distribution.forall_nonneg_iff_exists_regular`).

## Main declarations

* `TauCeti.integral_laplacian_smul_nonneg_of_le_setAverage_ball`: the distributional Laplacian of a
  locally integrable function with the sub-mean-value property is nonnegative.
* `TauCeti.exists_regular_forall_integral_laplacian_smul_eq`: it is a regular measure on `Ω`, the
  Riesz measure.
* `TauCeti.measureReal_le_integral_laplacian_smul`: the mass bound of the Riesz measure on a
  compact set by the pairing with a cutoff, which
  `TestFunction.norm_integral_laplacian_smul_le_mul_setIntegral_norm` bounds by `∫ |u|`.
* `TauCeti.integral_laplacian_smul_comp_const_add_smul_eq`: the distributional Laplacian of
  `z ↦ u (x + c • z)` is the pullback of that of `u`, scaled by `c² |c|⁻ⁿ`; with
  `MeasureTheory.IsFiniteMeasureOnCompacts.comap'` and `MeasurableEmbedding.subtype_map`, the
  pullback is finite on compact sets when the original measure is.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The distributional Laplacian -/

/-- If `V g ≤ ∫_{ball · r} g` wherever the nonnegative `φ` is nonzero, with `V = μ(ball 0 r)`,
then exchanging the ball integrals gives `0 ≤ ∫ g (∫_{ball · r} φ - V φ)`. -/
private lemma integral_mul_setIntegral_ball_sub_nonneg {φ g : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hg : Integrable g μ)
    (hgc : HasCompactSupport g) {r : ℝ}
    (hsub : ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ) :
    0 ≤ ∫ x, g x * (∫ y in ball x r, φ y ∂μ - μ.real (ball (0 : E) r) * φ x) ∂μ := by
  set V := μ.real (ball (0 : E) r)
  obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hφc
  have hAc := continuous_setIntegral_ball (μ := μ) hφ hφc r
  have hAs := hasCompactSupport_setIntegral_ball (μ := μ) hφc r
  obtain ⟨CA, hCA⟩ := hAc.bounded_above_of_compact_support hAs
  have hφV : Integrable (fun x ↦ φ x * (V * g x)) μ :=
    (hg.const_mul V).bdd_mul hφ.aestronglyMeasurable (.of_forall hCφ)
  have hφB : Integrable (fun x ↦ φ x * ∫ y in ball x r, g y ∂μ) μ :=
    (integrable_setIntegral_ball hg r).bdd_mul hφ.aestronglyMeasurable (.of_forall hCφ)
  have hgA : Integrable (fun x ↦ g x * ∫ y in ball x r, φ y ∂μ) μ := by
    simpa [mul_comm] using hg.bdd_mul hAc.aestronglyMeasurable (.of_forall hCA)
  have hgφ : Integrable (fun x ↦ g x * (V * φ x)) μ := hφV.congr (.of_forall fun x ↦ by ring)
  -- The sub-mean-value inequality, against `φ`.
  have hmono : ∫ x, φ x * (V * g x) ∂μ ≤ ∫ x, φ x * ∫ y in ball x r, g y ∂μ ∂μ := by
    refine integral_mono_ae hφV hφB ?_
    filter_upwards [hsub] with x hx
    by_cases hφx : φ x = 0
    · simp [hφx]
    exact mul_le_mul_of_nonneg_left (hx hφx) (hφ0 x)
  have h1 : ∫ x, φ x * (V * g x) ∂μ = ∫ x, g x * (V * φ x) ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by ring)
  simp only [mul_sub]
  rw [integral_sub hgA hgφ, ← h1]
  linarith [hmono, integral_mul_setIntegral_ball_eq (μ := μ) hφ hφc hg hgc r]

/-- The core estimate: if `g` is integrable with compact support and has the sub-mean-value
property on the balls of radius at most `δ` centred where the nonnegative `C²` function `φ` of
compact support is nonzero, then `∫ g Δφ ≥ -η ∫ |g|` for every `η > 0`. -/
private lemma neg_mul_le_integral_mul_laplacian {φ g : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hg : Integrable g μ)
    (hgc : HasCompactSupport g) {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ r, 0 < r → r ≤ δ →
      ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ)
    {η : ℝ} (hη : 0 < η) :
    -(η * ∫ x, |g x| ∂μ) ≤ ∫ x, g x * Δ φ x ∂μ := by
  have hΔc : Continuous (Δ φ) := hφ.continuous_laplacian
  have hΔs : HasCompactSupport (Δ φ) := hφc.laplacian
  obtain ⟨CΔ, hCΔ⟩ := hΔc.bounded_above_of_compact_support hΔs
  have hgΔ : Integrable (fun x ↦ g x * Δ φ x) μ := by
    simpa [mul_comm] using hg.bdd_mul hΔc.aestronglyMeasurable (.of_forall hCΔ)
  obtain ⟨r₀, hr₀, hΔr₀⟩ :=
    Metric.uniformContinuous_iff.1 (hΔs.uniformContinuous_of_continuous hΔc) η hη
  set r := min r₀ δ
  have hr : 0 < r := lt_min hr₀ hδ
  set V := μ.real (ball (0 : E) r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
  set c := r ^ 2 / (2 * (Module.finrank ℝ E + 2))
  have hcV : 0 < c * V := mul_pos (by positivity) hV
  set A : E → ℝ := fun t ↦ ∫ x in ball t r, φ x ∂μ
  -- The expansion of the ball integrals of `φ` at every point.
  have hexp (t : E) : |A t - V * φ t - c * V * Δ φ t| ≤ c * V * η := by
    have h := abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le (μ := μ) (x₀ := t) (R := r)
      (η := η) hφ.contDiffOn hφ.continuous.continuousOn fun x hx ↦ by
        rw [← Real.dist_eq]
        exact (hΔr₀ ((mem_ball.1 hx).trans_le (min_le_left _ _))).le
    rwa [Measure.addHaar_real_ball_center] at h
  have hAc := continuous_setIntegral_ball (μ := μ) hφ.continuous hφc r
  have hAs := hasCompactSupport_setIntegral_ball (μ := μ) hφc r
  obtain ⟨CA, hCA⟩ := hAc.bounded_above_of_compact_support hAs
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hd : Continuous fun x ↦ A x - V * φ x := hAc.sub (continuous_const.mul hφ.continuous)
  have hdb (x : E) : ‖A x - V * φ x‖ ≤ CA + ‖V‖ * Cφ := (norm_sub_le _ _).trans
    (add_le_add (hCA x) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hCφ x) (norm_nonneg _)))
  have hge : Integrable (fun x ↦ g x * (A x - V * φ x)) μ := by
    simpa [mul_comm] using hg.bdd_mul hd.aestronglyMeasurable (.of_forall hdb)
  -- The expansion turns `0 ≤ ∫ g (A - V φ)` into `0 ≤ c V (∫ g Δφ + η ∫ |g|)`.
  have hupper : ∫ x, g x * (A x - V * φ x) ∂μ ≤
      ∫ x, (c * V) * (g x * Δ φ x) + (c * V * η) * |g x| ∂μ := by
    refine integral_mono hge ((hgΔ.const_mul _).add (hg.abs.const_mul _)) fun x ↦ ?_
    have h1 : |g x * (A x - V * φ x - c * V * Δ φ x)| ≤ |g x| * (c * V * η) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hexp x) (abs_nonneg _)
    linear_combination h1 + le_abs_self (g x * (A x - V * φ x - c * V * Δ φ x))
  rw [integral_add (hgΔ.const_mul _) (hg.abs.const_mul _), integral_const_mul,
    integral_const_mul] at hupper
  have hnonneg := integral_mul_setIntegral_ball_sub_nonneg hφ.continuous hφc hφ0 hg hgc
    (hsub r hr (min_le_right _ _))
  have h : 0 ≤ (c * V) * (∫ x, g x * Δ φ x ∂μ + η * ∫ x, |g x| ∂μ) := by
    linarith [hnonneg.trans hupper]
  linarith [(mul_nonneg_iff_of_pos_left hcV).1 h]

/-- **A function with the sub-mean-value property has a nonnegative distributional Laplacian.** Let
`u` be locally integrable on the open set `Ω` and, at almost every `x ∈ Ω`, at most its average over
every ball `ball x r` whose closure lies in `Ω`. Then `∫ Δφ • u ∂μ ≥ 0` for every nonnegative test
function `φ` on `Ω`. -/
theorem integral_laplacian_smul_nonneg_of_le_setAverage_ball {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω → u x ≤ ⨍ y in ball x r, u y ∂μ)
    {φ : 𝓓(Ω, ℝ)} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, Δ (φ : E → ℝ) x • u x ∂μ := by
  set K := tsupport (φ : E → ℝ)
  obtain ⟨δ, hδ, hδΩ⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  set L := cthickening δ K
  have hL : IsCompact L := φ.hasCompactSupport.isCompact.cthickening
  -- Only the values of `u` on the compact neighbourhood `L` of the support of `φ` enter.
  set g := L.indicator u
  have hg : Integrable g μ := (hu.integrableOn_compact_subset hδΩ hL).integrable_indicator
    hL.measurableSet
  have hgc : HasCompactSupport g := HasCompactSupport.intro hL fun x hx ↦ indicator_of_notMem hx _
  have hgK {x : E} (hx : x ∈ K) : g x = u x := indicator_of_mem (self_subset_cthickening _ hx) _
  have hpair : ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, g x * Δ (φ : E → ℝ) x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hgK hx, mul_comm]
    · simp [laplacian_of_notMem_tsupport hx]
  -- The sub-mean-value inequality for `g` on the balls of radius at most `δ` about `tsupport φ`.
  have hsub' (r : ℝ) (hr : 0 < r) (hrδ : r ≤ δ) :
      ∀ᵐ x ∂μ, φ x ≠ 0 → μ.real (ball (0 : E) r) * g x ≤ ∫ y in ball x r, g y ∂μ := by
    filter_upwards [hsub] with x hx hφx
    have hxK : x ∈ K := subset_tsupport _ hφx
    have hball : closedBall x r ⊆ L :=
      (closedBall_subset_cthickening hxK r).trans (cthickening_mono hrδ K)
    have hle := hx (hδΩ (self_subset_cthickening _ hxK)) r hr (hball.trans hδΩ)
    have hV : 0 < μ.real (ball (0 : E) r) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center, le_inv_mul_iff₀ hV] at hle
    rw [hgK hxK, setIntegral_congr_fun measurableSet_ball fun y hy ↦
      indicator_of_mem (hball (ball_subset_closedBall hy)) _]
    exact hle
  -- Letting `η` tend to zero in `-η ∫ |g| ≤ ∫ g Δφ`.
  have hlim : Tendsto (fun η : ℝ ↦ -(η * ∫ x, |g x| ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun η : ℝ ↦ -(η * ∫ x, |g x| ∂μ)) (𝓝 0) (𝓝 (-(0 * ∫ x, |g x| ∂μ))) :=
      ((continuous_id.mul continuous_const).neg).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  rw [hpair]
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη ↦
    neg_mul_le_integral_mul_laplacian (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hφ hg hgc
      hδ hsub' hη)

/-! ### The Riesz measure -/

/-- **The Riesz measure of a function with the sub-mean-value property.** Let `u` be locally
integrable on the open set `Ω` and, at almost every `x ∈ Ω`, at most its average over every ball
`ball x r` whose closure lies in `Ω`. Then its distributional Laplacian on `Ω` is a regular measure
`ν` on `Ω`: `∫ Δφ • u ∂μ = ∫ φ dν` for every test function `φ`. -/
theorem exists_regular_forall_integral_laplacian_smul_eq {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ)
    (hsub : ∀ᵐ x ∂μ, x ∈ Ω → ∀ r, 0 < r → closedBall x r ⊆ Ω → u x ≤ ⨍ y in ball x r, u y ∂μ) :
    ∃ ν : Measure Ω, ν.Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x ∂ν := by
  -- The pairing with the Laplacians of test functions: the distribution of `u` composed with the
  -- Laplacian.
  have hT (φ : 𝓓(Ω, ℝ)) : ((Distribution.ofFun Ω u μ ⊤ : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) ∘ₗ
      (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ))) φ =
      ∫ x, Δ (φ : E → ℝ) x • u x ∂μ := by
    simp [Distribution.ofFun_apply hu]
  obtain ⟨ν, hν, h⟩ := (Distribution.forall_nonneg_iff_exists_regular _).1 fun φ hφ ↦ by
    rw [hT]
    exact integral_laplacian_smul_nonneg_of_le_setAverage_ball hu hsub hφ
  exact ⟨ν, hν, fun φ ↦ (hT φ).symm.trans (h φ)⟩

omit [μ.IsAddHaarMeasure] in
/-- **The mass bound of the Riesz measure.** If the distributional Laplacian of `u` on `Ω` is the
measure `ν`, then for a set `K` in `Ω`, such as a compact one, and a nonnegative test function `ψ`
that is at least one on `K`, `ν K ≤ ∫ Δψ • u ∂μ`. -/
theorem measureReal_le_integral_laplacian_smul {Ω : Opens E} {u : E → ℝ} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x ∂ν) {K : Set Ω}
    {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x : Ω, 0 ≤ ψ x) (hψK : ∀ x ∈ K, 1 ≤ ψ x) :
    ν.real K ≤ ∫ x, Δ (ψ : E → ℝ) x • u x ∂μ := by
  -- `ψ` vanishes off `Ω`, so it is nonnegative everywhere.
  have hψ' (x : E) : 0 ≤ ψ x := by
    by_cases hx : x ∈ Ω
    · exact hψ ⟨x, hx⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ψ.tsupport_subset h)]
  have h := ψ.measureReal_le_integral ν hψ' (K := ((↑) : Ω → E) '' K) fun _ ⟨y, hy, hyx⟩ ↦
    hyx ▸ hψK y hy
  rwa [Subtype.val_injective.preimage_image, ← hν ψ] at h

/-! ### Translations and dilations -/

/-- **The distributional Laplacian under translations and dilations.** Let `ν` be the
distributional Laplacian of `u` on `Ω`: `∫ Δφ • u ∂μ = ∫ φ dν` for every test function `φ` on `Ω`.
Let `V` be an open set with `x + c • V ⊆ Ω`. Then the distributional Laplacian of
`z ↦ u (x + c • z)` on `V` is the pullback of `ν` along `z ↦ x + c • z`, scaled by
`c² |c|⁻ⁿ`, where `n` is the dimension of `E` and `μ` any additive Haar measure. For `c = 0` both
sides vanish. -/
theorem integral_laplacian_smul_comp_const_add_smul_eq {Ω V : Opens E} {u : E → ℝ} {ν : Measure Ω}
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ y, Δ (φ : E → ℝ) y • u y ∂μ = ∫ y, φ y ∂ν) (x : E) {c : ℝ}
    (hVΩ : ∀ z ∈ V, x + c • z ∈ Ω) (φ : 𝓓(V, ℝ)) :
    ∫ z, Δ (φ : E → ℝ) z • u (x + c • z) ∂μ =
      ∫ z, φ z ∂(ENNReal.ofReal (c ^ 2 * |(c ^ Module.finrank ℝ E)⁻¹|) •
        ν.comap (Subtype.map (fun z ↦ x + c • z) hVΩ : V → Ω)) := by
  -- For `c = 0` both sides vanish, since the integral of `Δφ` does.
  rcases eq_or_ne c 0 with rfl | hc
  · simp [integral_mul_const,
      integral_laplacian_eq_zero_of_hasCompactSupport (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport]
  -- The test function `ψ = φ (c⁻¹ • (· - x))` on `Ω`: dilate by `c`, then translate by `x`.
  let W : Opens E := ⟨(· + x) ⁻¹' Ω, Ω.isOpen.preimage (by fun_prop)⟩
  set ψ : 𝓓(Ω, ℝ) := translateTestFunction (V := W) (h := x) (mapsTo_preimage _ _)
    (dilateTestFunction hc (by intro z hz; simpa [W, add_comm] using hVΩ z hz) φ)
  have hψy (y : E) : ψ y = φ (c⁻¹ • (y - x)) :=
    (translateTestFunction_apply _ _ _).trans (dilateTestFunction_apply _ _ _ _)
  -- Its Laplacian is `c⁻² (Δφ) (c⁻¹ • (· - x))`.
  have hΔ (y : E) : Δ (ψ : E → ℝ) y = (c⁻¹) ^ 2 * Δ (φ : E → ℝ) (c⁻¹ • (y - x)) := by
    have hψ : (ψ : E → ℝ) = fun y ↦ (fun w ↦ φ (c⁻¹ • w)) (y + -x) := by
      funext y
      rw [hψy, sub_eq_add_neg]
    rw [hψ, laplacian_comp_add_right (fun w ↦ φ (c⁻¹ • w)) (-x), laplacian_comp_smul_right]
    simp only [smul_eq_mul, sub_eq_add_neg]
  -- Change variables `y = x + c • z`.
  have hcov : ∫ z, Δ (φ : E → ℝ) z • u (x + c • z) ∂μ =
      c ^ 2 * |(c ^ Module.finrank ℝ E)⁻¹| * ∫ y, Δ (ψ : E → ℝ) y • u y ∂μ := by
    have h := Measure.integral_comp_smul μ (fun w ↦ Δ (ψ : E → ℝ) (x + w) • u (x + w)) c
    rw [integral_add_left_eq_self (fun y ↦ Δ (ψ : E → ℝ) y • u y) x, smul_eq_mul] at h
    rw [mul_assoc, ← h, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [hΔ, add_sub_cancel_left, inv_smul_smul₀ hc, smul_eq_mul]
    field_simp
  have hh : MeasurableEmbedding (Subtype.map (fun z ↦ x + c • z) hVΩ : V → Ω) :=
    ((Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addLeft x)).measurableEmbedding.subtype_map
      V.isOpen.measurableSet hVΩ
  rw [hcov, hν ψ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  -- `ψ` is `φ` transported along the embedding, and vanishes off its range.
  have hφ : ∫ z : V, φ z ∂ν.comap (Subtype.map (fun z ↦ x + c • z) hVΩ : V → Ω) =
      ∫ z : V, ψ ((Subtype.map (fun z ↦ x + c • z) hVΩ : V → Ω) z)
        ∂ν.comap (Subtype.map (fun z ↦ x + c • z) hVΩ : V → Ω) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [hψy, Subtype.map, inv_smul_smul₀ hc]
  rw [hφ, ← hh.integral_map (fun y : Ω ↦ ψ y), hh.map_comap,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  by_contra hne
  have hmem : c⁻¹ • ((y : E) - x) ∈ V :=
    φ.tsupport_subset (subset_tsupport _ (by rwa [hψy] at hne))
  exact hy ⟨⟨_, hmem⟩, Subtype.ext (by simp [Subtype.map, smul_inv_smul₀ hc])⟩

end TauCeti
