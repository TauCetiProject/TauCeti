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
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Distribution.OrderZero
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality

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

## The argument

The **second-order expansion of ball integrals** comes first: for `f` of class `C²` near
`closedBall x r`, in dimension `n`,

`|∫_{ball x r} f - μ(ball x r) f x - r² / (2 (n + 2)) μ(ball x r) Δ f x|
  ≤ r² / (2 (n + 2)) μ(ball x r) sup_{y ∈ ball x r} |Δ f y - Δ f x|`
(`TauCeti.abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le`).

Both directions are the mean-value inequality for `Δ w ≥ -K`
(`TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian`), applied to `f` and to `-f`.

For a nonnegative test function `φ` and a small radius `r`, write `V = μ(ball 0 r)`. The
sub-mean-value inequality gives `φ y (∫_{ball y r} u - V u y) ≥ 0` for almost every `y`. Integrating
and exchanging the order of integration, which is a pairing of a convolution with the normalized
indicator of a ball,

`0 ≤ ∫ φ (∫_{ball · r} u - V u) = ∫ u (∫_{ball · r} φ - V φ)`.

By the expansion applied to `φ`, the right side is `r² V / (2 (n + 2))` times
`∫ u Δφ + O(ω(r) ∫_L |u|)`, where `ω` is the modulus of continuity of `Δφ` and `L` a compact
neighbourhood of the support of `φ` in `Ω`. Dividing by `r² V / (2 (n + 2))` and letting `r` tend
to zero gives `∫ Δφ • u ≥ 0`. The measure is then the Riesz–Markov–Kakutani representation of
this nonnegative functional (`Distribution.exists_regular_eq_integral_of_nonneg`).

## Main declarations

* `TauCeti.abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le`: the second-order expansion of the
  integral of a `C²` function over a ball.
* `TauCeti.integral_laplacian_smul_nonneg_of_le_setAverage_ball`: the distributional Laplacian of a
  locally integrable function with the sub-mean-value property is nonnegative.
* `TauCeti.exists_regular_forall_integral_laplacian_smul_eq`: it is a regular measure on `Ω`, the
  Riesz measure.
* `TauCeti.measureReal_le_integral_laplacian_smul`,
  `TauCeti.integral_laplacian_smul_le_mul_setIntegral_abs`: the mass bound of the Riesz measure on
  a compact set by the pairing with a cutoff, and the bound of that pairing by `∫ |u|`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4: Corollary 4.19 for
  the Riesz measure, and the proof of Proposition 4.21 for the mass bound.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace
  ContinuousLinearMap
open scoped Distributions Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The second-order expansion of ball integrals -/

/-- **The second-order expansion of ball integrals.** If `f` is `C²` on the ball `ball x₀ R`,
continuous on its closure, and its Laplacian stays within `η` of `Δ f x₀` on the ball, then, in
dimension `n`, the integral of `f` over the ball is
`μ(ball x₀ R) f x₀ + R² / (2 (n + 2)) μ(ball x₀ R) Δ f x₀` up to an error of at most
`R² / (2 (n + 2)) μ(ball x₀ R) η`. -/
theorem abs_setIntegral_ball_sub_mul_sub_mul_laplacian_le {f : E → ℝ} {x₀ : E} {R η : ℝ}
    (hf : ContDiffOn ℝ 2 f (ball x₀ R)) (hfc : ContinuousOn f (closedBall x₀ R))
    (hΔ : ∀ x ∈ ball x₀ R, |Δ f x - Δ f x₀| ≤ η) :
    |∫ x in ball x₀ R, f x ∂μ - μ.real (ball x₀ R) * f x₀ -
        R ^ 2 / (2 * (Module.finrank ℝ E + 2)) * μ.real (ball x₀ R) * Δ f x₀| ≤
      R ^ 2 / (2 * (Module.finrank ℝ E + 2)) * μ.real (ball x₀ R) * η := by
  -- The lower bound is the mean-value inequality for `f`, the upper bound that for `-f`.
  have h₁ := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := μ) (K := η - Δ f x₀) hf hfc
    fun x hx ↦ by linarith [(abs_le.1 (hΔ x hx)).1]
  have h₂ := mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := μ) (w := -f)
    (K := Δ f x₀ + η) hf.neg hfc.neg fun x hx ↦ by
      rw [laplacian_neg, Pi.neg_apply]
      linarith [(abs_le.1 (hΔ x hx)).2]
  simp only [Pi.neg_apply, integral_neg] at h₂
  rw [abs_le]
  constructor
  · linear_combination h₁
  · linear_combination h₂

/-! ### Ball integrals as convolutions -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The integral of `f` over `ball x r` is the convolution of `f` with the indicator of
`ball 0 r`, evaluated at `x`. -/
private lemma setIntegral_ball_eq_convolution (f : E → ℝ) (x : E) (r : ℝ) :
    ∫ y in ball x r, f y ∂μ =
      (f ⋆[lsmul ℝ ℝ, μ] (ball (0 : E) r).indicator fun _ ↦ (1 : ℝ)) x := by
  rw [convolution_lsmul, ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ ball x r
  · have ht' : x - t ∈ ball (0 : E) r := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    simp [ht, ht']
  · have ht' : x - t ∉ ball (0 : E) r := by
      rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    simp [ht, ht']

/-- Pairing a continuous compactly supported `φ` with the ball integrals of an integrable
compactly supported `g` is pairing `g` with the ball integrals of `φ`. -/
private lemma integral_mul_setIntegral_ball_eq {φ g : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hg : Integrable g μ) (hgc : HasCompactSupport g) (r : ℝ) :
    ∫ x, φ x * ∫ y in ball x r, g y ∂μ ∂μ = ∫ t, g t * ∫ x in ball t r, φ x ∂μ ∂μ := by
  set k := (ball (0 : E) r).indicator fun _ ↦ (1 : ℝ)
  have hkloc : LocallyIntegrableOn k univ μ :=
    ((locallyIntegrable_const 1).indicator measurableSet_ball).locallyIntegrableOn _
  simp only [setIntegral_ball_eq_convolution (μ := μ) g, setIntegral_ball_eq_convolution φ]
  rw [integral_mul_convolution_eq_integral_mul_integral_comp_sub hφ hφc hg hgc hkloc
    fun _ _ _ _ ↦ mem_univ _]
  -- The indicator of `ball 0 r` is even, so `∫ φ(x) k(x - t) dx = (φ ⋆ k)(t)`.
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [convolution_lsmul, smul_eq_mul, k]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [indicator, mem_ball_zero_iff, norm_sub_rev x t]

/-- The ball integrals of a continuous compactly supported function form a continuous compactly
supported function of the centre. -/
private lemma continuous_setIntegral_ball {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (r : ℝ) :
    Continuous (fun t ↦ ∫ x in ball t r, φ x ∂μ) ∧
      HasCompactSupport (fun t ↦ ∫ x in ball t r, φ x ∂μ) := by
  set k := (ball (0 : E) r).indicator fun _ ↦ (1 : ℝ)
  have hk : Integrable k μ :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hkc : HasCompactSupport k := HasCompactSupport.intro (isCompact_closedBall 0 r)
    fun x hx ↦ indicator_of_notMem (fun h ↦ hx (ball_subset_closedBall h)) _
  simp only [setIntegral_ball_eq_convolution (μ := μ) φ]
  exact ⟨hφc.continuous_convolution_left _ hφ hk.locallyIntegrable, hφc.convolution _ hkc⟩

/-- The ball integrals of an integrable function form an integrable function of the centre. -/
private lemma integrable_setIntegral_ball {g : E → ℝ} (hg : Integrable g μ) (r : ℝ) :
    Integrable (fun x ↦ ∫ y in ball x r, g y ∂μ) μ := by
  simp only [setIntegral_ball_eq_convolution (μ := μ) g]
  exact hg.integrable_convolution _
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)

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
  obtain ⟨hAc, hAs⟩ := continuous_setIntegral_ball (μ := μ) hφ hφc r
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
  have hΔs : HasCompactSupport (Δ φ) := HasCompactSupport.intro hφc.isCompact
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset _ h)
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
  obtain ⟨hAc, hAs⟩ := continuous_setIntegral_ball (μ := μ) hφ.continuous hφc r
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
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_laplacian_subset _ h)]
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
  have hc (φ : 𝓓(Ω, ℝ)) (x : E) : ContDiffAt ℝ 2 (φ : E → ℝ) x :=
    (φ.contDiff.of_le (by simp)).contDiffAt
  -- The pairing with the Laplacians of test functions, as a linear functional.
  let T : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun φ := ∫ x, Δ (φ : E → ℝ) x • u x ∂μ
      map_add' φ ψ := by
        simp only [FunLike.coe_add]
        simp only [fun x ↦ (hc φ x).laplacian_add (hc ψ x), add_smul]
        exact integral_add (φ.integrable_laplacian_smul le_top hu)
          (ψ.integrable_laplacian_smul le_top hu)
      map_smul' c φ := by
        simp only [FunLike.coe_smul, fun x ↦ laplacian_smul c (hc φ x), smul_eq_mul, mul_assoc,
          RingHom.id_apply]
        exact integral_const_mul c _ }
  exact Distribution.exists_regular_eq_integral_of_nonneg T fun φ hφ ↦
    integral_laplacian_smul_nonneg_of_le_setAverage_ball hu hsub hφ

omit [μ.IsAddHaarMeasure] in
/-- **The mass bound of the Riesz measure.** If the distributional Laplacian of `u` on `Ω` is the
measure `ν`, then for a compact `K` in `Ω` and a nonnegative test function `ψ` equal to one on `K`,
`ν K ≤ ∫ Δψ • u ∂μ`. -/
theorem measureReal_le_integral_laplacian_smul {Ω : Opens E} {u : E → ℝ} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (hν : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x, φ x ∂ν) {K : Set Ω}
    (hK : IsCompact K) {ψ : 𝓓(Ω, ℝ)} (hψ : ∀ x, 0 ≤ ψ x) (hψK : ∀ x ∈ K, ψ x = 1) :
    ν.real K ≤ ∫ x, Δ (ψ : E → ℝ) x • u x ∂μ := by
  have hψi : Integrable (fun x : Ω ↦ ψ x) ν := by
    rw [← funext (TestFunction.toCompactlySupportedContinuousMap_apply ψ)]
    exact ψ.toCompactlySupportedContinuousMap.continuous.integrable_of_hasCompactSupport
      ψ.toCompactlySupportedContinuousMap.hasCompactSupport
  rw [hν, ← integral_indicator_one hK.measurableSet]
  refine integral_mono ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
    hK.measurableSet) hψi fun x ↦ ?_
  by_cases hx : x ∈ K
  · simp [hx, hψK x hx]
  · simp [hx, hψ]

omit [μ.IsAddHaarMeasure] in
/-- The pairing of `u` with the Laplacian of a test function `ψ` is at most a bound for `|Δψ|`
times the integral of `|u|` over the support of `ψ`. -/
theorem integral_laplacian_smul_le_mul_setIntegral_abs {Ω : Opens E} {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (ψ : 𝓓(Ω, ℝ)) {C : ℝ} (hC : ∀ x, |Δ (ψ : E → ℝ) x| ≤ C) :
    ∫ x, Δ (ψ : E → ℝ) x • u x ∂μ ≤ C * ∫ x in tsupport (ψ : E → ℝ), |u x| ∂μ := by
  have hK : IsCompact (tsupport (ψ : E → ℝ)) := ψ.hasCompactSupport.isCompact
  have hui : IntegrableOn u (tsupport (ψ : E → ℝ)) μ :=
    hu.integrableOn_compact_subset ψ.tsupport_subset hK
  have hCu : IntegrableOn (fun x ↦ C * |u x|) (tsupport (ψ : E → ℝ)) μ := hui.abs.const_mul C
  rw [← integral_const_mul, ← integral_indicator hK.measurableSet]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hCu.integrable_indicator hK.measurableSet)
    (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport (ψ : E → ℝ)
  · rw [indicator_of_mem hx, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦
      hx (tsupport_laplacian_subset _ h), zero_smul, norm_zero]

end TauCeti
