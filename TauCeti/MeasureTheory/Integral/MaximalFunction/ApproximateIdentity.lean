/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
-- Proof-only: Haar measures on finite-dimensional spaces are invariant under negation.
import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: the layer-cake formulas `MeasureTheory.lintegral_eq_lintegral_measure_ofReal_le`
-- and `TauCeti.lintegral_mul_eq_lintegral_setLIntegral_ofReal_le`.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: `MonotoneOn.measurable_comp`.
import TauCeti.MeasureTheory.Function.Monotone
-- Proof-only: `TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm`.
import TauCeti.MeasureTheory.Integral.Average
-- Proof-only: Lebesgue points along open balls, `Measure.ae_tendsto_average_ball_norm_sub`.
import TauCeti.MeasureTheory.Covering.MovingBall
-- Proof-only: the affine and dilation laws `Measure.setLIntegral_comp_add_smul` and
-- `TauCeti.integral_comp_inv_smul_smul`.
import TauCeti.MeasureTheory.Integral.Dilation
-- Proof-only: radial sets of finite measure are balls up to null sets,
-- `TauCeti.bddAbove_norm_image_of_measure_ne_top` and `TauCeti.exists_ae_eq_ball_zero`.
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate identities with radially decreasing majorants

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, let `k` be a real or complex kernel with `‖k y‖ ≤ ρ ‖y‖` almost everywhere for a function
`ρ` that is nonincreasing on `[0, ∞)` with `∫ ρ ‖y‖ dy < ∞`, and let `k_ε y = ε⁻ⁿ k (ε⁻¹ • y)`.
For a Banach-valued function `f`, this file proves

`(k_ε ⋆ f) x → (∫ k) • v` as `ε → 0⁺`

at every point `x` where the centred maximal function `M f x` (`TauCeti.maximalFunction`) is
finite and the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`. Since `M f` is
at most the uncentred maximal function `TauCeti.uncenteredMaximalFunction`, the same holds where
the latter is finite. For `f ∈ Lᵖ`, `1 ≤ p ≤ ∞`, the maximal function is finite at every such
Lebesgue point, so the convergence holds there, and in particular almost everywhere, to
`(∫ k) • f x`. The kernel need not be bounded or compactly supported: the Gauss–Weierstrass and
Poisson kernels are examples.

The convergence rests on a **weighted oscillation estimate** for a function `g ≥ 0`:

`∫⁻ y, ρ ‖y‖ * g (x - ε • y) ∂μ → 0` as `ε → 0⁺`

whenever `M g x < ∞` and the averages of `g` over the balls `B(x, r)` tend to zero
(`TauCeti.tendsto_lintegral_mul_comp_sub_smul_of_tendsto_setLAverage`). By the layer-cake formula
the left side is the integral over `t > 0` of the integrals of `y ↦ g (x - ε • y)` over the
superlevel sets `{y | t ≤ ρ ‖y‖}`. These sets are closed under passing to vectors of smaller norm,
so the integral over such a set `A` is at most `μ A * M g x`, uniformly in `ε`, and the bounds
`μ A` integrate to `∫ ρ ‖y‖ dy`. When `μ A` is finite, `A` is a ball `B(0, R)` up to a null set,
and the integral over it is `μ (B(0, R))` times the average of `g` over `B(x, ε R)`, which tends to
zero. Dominated convergence in `t` concludes. Applied to `g = ‖f - v‖`, with
`M g ≤ M f + ‖v‖`, it bounds `‖(k_ε ⋆ f) x - (∫ k) • v‖`.

## Main declarations

* `TauCeti.tendsto_lintegral_mul_comp_sub_smul_of_tendsto_setLAverage`: the weighted oscillation
  estimate.
* `TauCeti.tendsto_convolution_dilation_of_tendsto_average_norm_sub`: convergence of the dilated
  convolutions at a Lebesgue point where the maximal function is finite.
* `TauCeti.tendsto_convolution_dilation_of_memLp`: convergence at every Lebesgue point of an
  `Lᵖ` function, `1 ≤ p ≤ ∞`.
* `TauCeti.ae_tendsto_convolution_dilation_of_memLp`: convergence almost everywhere for an `Lᵖ`
  function.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter III,
  §2.2, Theorem 2.
* L. Grafakos, *Classical Fourier Analysis*, Theorem 2.1.10 and Corollary 2.1.19.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.3.
-/

public section

open MeasureTheory Metric Set Filter Topology Module ContinuousLinearMap
open scoped ENNReal Convolution

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}

/-- Precomposing with `y ↦ x - ε • y`, `ε ≠ 0`, and integrating over a set `A` gives
`|ε⁻ⁿ|` times the integral over `{z | ε⁻¹ • (x - z) ∈ A}`. -/
private theorem setLIntegral_comp_sub_smul (g : E → ℝ≥0∞) (x : E) {ε : ℝ} (hε : ε ≠ 0)
    (A : Set E) :
    ∫⁻ y in A, g (x - ε • y) ∂μ = ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| *
      ∫⁻ z in (fun z => ε⁻¹ • (x - z)) ⁻¹' A, g z ∂μ := by
  have hpre : (fun y => x + (-ε) • y) ⁻¹' ((fun z => ε⁻¹ • (x - z)) ⁻¹' A) = A := by
    ext y
    simp only [mem_preimage, sub_add_cancel_left, neg_smul, neg_neg, inv_smul_smul₀ hε]
  have h := Measure.setLIntegral_comp_add_smul μ g x (neg_ne_zero.2 hε)
    ((fun z => ε⁻¹ • (x - z)) ⁻¹' A)
  rw [hpre, abs_inv, abs_pow, abs_neg, ← abs_pow, ← abs_inv] at h
  simpa only [neg_smul, ← sub_eq_add_neg] using h

/-- **Uniform bound over a radial set.** If `A` is closed under passing to vectors of smaller
norm, then for every `ε ≠ 0` the integral of `y ↦ g (x - ε • y)` over `A` is at most `μ A` times
the maximal function of `g` at `x`. -/
private theorem setLIntegral_comp_sub_smul_le_measure_mul_maximalFunction {A : Set E}
    (hA : ∀ y ∈ A, ∀ z, ‖z‖ ≤ ‖y‖ → z ∈ A) (g : E → ℝ≥0∞) (x : E) {ε : ℝ} (hε : ε ≠ 0) :
    ∫⁻ y in A, g (x - ε • y) ∂μ ≤ μ A * maximalFunction μ g x := by
  set S := (fun z => ε⁻¹ • (x - z)) ⁻¹' A
  -- `S` is the image of `A` under `y ↦ x - ε • y`, so it is closed under moving towards `x`.
  have hS : ∀ y ∈ S, ∀ z, dist z x ≤ dist y x → z ∈ S := fun y hy z hz => by
    refine hA _ hy _ ?_
    rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, dist_comm x z, dist_comm x y]
    gcongr
  have hμ : μ A = ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| * μ S := by
    simpa only [setLIntegral_one] using setLIntegral_comp_sub_smul (μ := μ) (fun _ => 1) x hε A
  rw [setLIntegral_comp_sub_smul g x hε A, hμ, mul_assoc]
  gcongr
  simpa only [eNorm_eq_self] using setLIntegral_le_measure_mul_maximalFunction_of_dist_le
    (μ := μ) (f := g) hS

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The superlevel sets `{y | t ≤ ρ ‖y‖}` of a radially decreasing weight are closed under passing
to vectors of smaller norm. -/
private theorem mem_superlevel_of_norm_le (hρ : AntitoneOn ρ (Ici 0)) (t : ℝ) :
    ∀ y ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖}, ∀ z, ‖z‖ ≤ ‖y‖ →
      z ∈ {y : E | ENNReal.ofReal t ≤ ρ ‖y‖} := fun y hy z hzy =>
  le_trans hy (hρ (mem_Ici.2 (norm_nonneg z)) (mem_Ici.2 (norm_nonneg y)) hzy)

/-- For `ε ≠ 0`, the map `y ↦ x - ε • y` is quasi-measure-preserving for an additive Haar
measure. -/
private theorem quasiMeasurePreserving_sub_smul (x : E) {ε : ℝ} (hε : ε ≠ 0) :
    QuasiMeasurePreserving (fun y => x - ε • y) μ μ :=
  (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.comp
    (Measure.quasiMeasurePreserving_smul μ hε)

/-- Over a ball `B(0, R)`, the integral of `y ↦ g (x - ε • y)` is `μ (B(0, R))` times
the average of `g` over `B(x, ε R)`, for every `ε > 0`. -/
private theorem setLIntegral_ball_comp_sub_smul (g : E → ℝ≥0∞) (x : E) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∫⁻ y in ball 0 R, g (x - ε • y) ∂μ = μ (ball 0 R) * ⨍⁻ z in ball x (ε * R), g z ∂μ := by
  have hpre : (fun z => ε⁻¹ • (x - z)) ⁻¹' ball (0 : E) R = ball x (ε * R) := by
    ext z
    rw [mem_preimage, mem_ball_zero_iff, mem_ball, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.2 hε.le), ← dist_eq_norm, dist_comm, inv_mul_lt_iff₀ hε]
  have hμ : μ (ball 0 R) = ENNReal.ofReal |(ε ^ finrank ℝ E)⁻¹| * μ (ball x (ε * R)) := by
    simpa only [setLIntegral_one, hpre] using
      setLIntegral_comp_sub_smul (μ := μ) (fun _ => 1) x hε.ne' (ball 0 R)
  rw [setLIntegral_comp_sub_smul g x hε.ne', hpre, hμ, mul_assoc,
    measure_mul_setLAverage _ measure_ball_lt_top.ne]

/-- **Weighted oscillation estimate.** Let `ρ` be nonincreasing on `[0, ∞)` with
`∫⁻ y, ρ ‖y‖ ∂μ < ∞`, and let `g ≥ 0` have finite maximal function `M g x` at `x`, with averages
over the balls `B(x, r)` tending to zero as `r → 0⁺`. Then

`∫⁻ y, ρ ‖y‖ * g (x - ε • y) ∂μ → 0` as `ε → 0⁺`.

Applied to `g = ‖f - v‖ₑ`, this is the convergence of the dilations of a kernel dominated by
`ρ ‖·‖` against the oscillation of `f` about a Lebesgue value `v` at `x`. -/
theorem tendsto_lintegral_mul_comp_sub_smul_of_tendsto_setLAverage (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) {g : E → ℝ≥0∞} (hg : AEMeasurable g μ) {x : E}
    (hM : maximalFunction μ g x ≠ ∞)
    (hg0 : Tendsto (fun r => ⨍⁻ y in ball x r, g y ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫⁻ y, ρ ‖y‖ * g (x - ε • y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  -- `ρ` is monotone into the order dual of `ℝ≥0∞`, which carries the same measurable space.
  have hm : Measurable fun y : E => ρ ‖y‖ :=
    hρ.dual_right.measurable_comp (α := ℝ≥0∞ᵒᵈ) continuous_norm.measurable fun y => norm_nonneg y
  set A : ℝ → Set E := fun t => {y : E | ENNReal.ofReal t ≤ ρ ‖y‖}
  have hA_anti : Antitone A := fun s t hst y hy => (ENNReal.ofReal_le_ofReal hst).trans hy
  have hAmeas : Measurable fun t => μ (A t) :=
    Antitone.measurable fun s t hst => measure_mono (hA_anti hst)
  have hAint : ∫⁻ t in Ioi 0, μ (A t) ≠ ∞ := by
    rwa [← lintegral_eq_lintegral_measure_ofReal_le μ hm.aemeasurable]
  -- Layer cake in `y`, then dominated convergence in the level `t`.
  set F : ℝ → ℝ → ℝ≥0∞ := fun ε t => ∫⁻ y in A t, g (x - ε • y) ∂μ
  have hlayer : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫⁻ t in Ioi 0, F ε t = ∫⁻ y, ρ ‖y‖ * g (x - ε • y) ∂μ :=
    eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
      (lintegral_mul_eq_lintegral_setLIntegral_ofReal_le μ hm.aemeasurable
        (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_smul x hε.ne'))).symm
  refine Tendsto.congr' hlayer ?_
  have hlim : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), Tendsto (fun ε => F ε t) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_lt_top hAmeas hAint] with t ht
    -- A superlevel set of finite measure is a ball `B(0, R)` up to a null set.
    obtain ⟨R, hR⟩ := exists_ae_eq_ball_zero (μ := μ) (mem_superlevel_of_norm_le hρ t)
      (bddAbove_norm_image_of_measure_ne_top (mem_superlevel_of_norm_le hρ t) ht.ne)
    have hF (ε : ℝ) : F ε t = ∫⁻ y in ball 0 R, g (x - ε • y) ∂μ := setLIntegral_congr hR
    rcases le_or_gt R 0 with hR0 | hR0
    · simp only [hF, ball_eq_empty.2 hR0, Measure.restrict_empty, lintegral_zero_measure,
        tendsto_const_nhds]
    -- Over `B(0, R)` the integral is `μ (B(0, R))` times the average of `g` over `B(x, ε R)`.
    have hεR0 : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const R
    have hεR : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨hεR0, eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => mul_pos hε hR0⟩
    have h := ENNReal.Tendsto.const_mul (hg0.comp hεR) (Or.inr measure_ball_lt_top.ne)
      (a := μ (ball (0 : E) R))
    rw [mul_zero] at h
    refine h.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    dsimp only [Function.comp_apply]
    rw [hF, setLIntegral_ball_comp_sub_smul g x R hε]
  simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (fun t => μ (A t) * maximalFunction μ g x)
    (.of_forall fun ε => Antitone.measurable fun s t hst => lintegral_mono_set (hA_anti hst))
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => .of_forall fun t =>
      setLIntegral_comp_sub_smul_le_measure_mul_maximalFunction (mem_superlevel_of_norm_le hρ t)
        g x hε.ne')
    (by rw [lintegral_mul_const _ hAmeas]; exact ENNReal.mul_ne_top hAint hM) hlim

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V]
  [IsScalarTower ℝ 𝕜 V] [CompleteSpace V] {k : E → 𝕜} {f : E → V}

/-- Let `ε > 0` and `‖k‖ₑ ≤ ρ ‖·‖` almost everywhere. If `∫⁻ y, ρ ‖y‖ * ‖f (x - ε • y) - v‖ₑ` is
finite, then `‖(k_ε ⋆ f) x - (∫ k) • v‖` is at most this integral, where
`k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)` and `n` is the dimension. -/
private theorem norm_convolution_dilation_sub_smul_le (hk_meas : AEStronglyMeasurable k μ)
    (hk_int : Integrable k μ) (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) (hf : AEStronglyMeasurable f μ)
    {x : E} {v : V} {ε : ℝ} (hε : 0 < ε)
    (hfin : ∫⁻ y, ρ ‖y‖ * ‖f (x - ε • y) - v‖ₑ ∂μ ≠ ∞) :
    ‖((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x -
      (∫ y, k y ∂μ) • v‖ ≤ (∫⁻ y, ρ ‖y‖ * ‖f (x - ε • y) - v‖ₑ ∂μ).toReal := by
  set φ : E → V := fun z => k z • (f (x - ε • z) - v)
  have hφ_le : ∫⁻ z, ‖φ z‖ₑ ∂μ ≤ ∫⁻ z, ρ ‖z‖ * ‖f (x - ε • z) - v‖ₑ ∂μ :=
    lintegral_mono_ae (hk.mono fun z hz => by simp only [φ, eNorm_smul]; gcongr)
  have hφ : Integrable φ μ :=
    ⟨hk_meas.smul ((hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_smul x hε.ne')).sub
      aestronglyMeasurable_const), hasFiniteIntegral_iff_eNorm.2 (hφ_le.trans_lt hfin.lt_top)⟩
  -- Rescale to `∫ k z • f (x - ε • z)` and subtract `∫ k z • v = (∫ k) • v`.
  have hconv : ((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x -
      (∫ y, k y ∂μ) • v = ∫ z, φ z ∂μ := by
    rw [convolution_def]
    simp only [lsmul_apply]
    have hkf : Integrable (fun z => k z • f (x - ε • z)) μ :=
      (hφ.add (hk_int.smul_const v)).congr (.of_forall fun z => by
        simp only [φ, Pi.add_apply, smul_sub, sub_add_cancel])
    rw [integral_comp_inv_smul_smul hε k (fun y => f (x - y)), ← integral_smul_const,
      ← integral_sub hkf (hk_int.smul_const v)]
    simp only [φ, smul_sub]
  rw [hconv, ← toReal_eNorm]
  exact ENNReal.toReal_mono hfin ((eNorm_integral_le_lintegral_eNorm φ).trans hφ_le)

/-- **Approximate identities with radially decreasing majorants converge at Lebesgue points.**
Let `ρ` be nonincreasing on `[0, ∞)` with `∫⁻ y, ρ ‖y‖ ∂μ < ∞`, and let the real or complex kernel
`k` satisfy `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere. If the maximal function `M f x` is finite and the
mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`, then the convolutions of `f`
with the dilations `k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)`, where `n` is the dimension, satisfy

`(k_ε ⋆ f) x → (∫ k) • v` as `ε → 0⁺`. -/
theorem tendsto_convolution_dilation_of_tendsto_average_norm_sub (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) (hk_meas : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) (hf : AEStronglyMeasurable f μ) {x : E}
    (hMf : maximalFunction μ f x ≠ ∞) {v : V}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • v)) := by
  set g : E → ℝ≥0∞ := fun z => ‖f z - v‖ₑ
  have hg : AEMeasurable g μ := (hf.sub aestronglyMeasurable_const).eNorm
  -- The oscillation `‖f - v‖` has maximal function at most `M f x + ‖v‖ₑ`.
  have hMg : maximalFunction μ g x ≠ ∞ := by
    have hgf : maximalFunction μ g x = maximalFunction μ (f + fun _ => -v) x := by
      rw [← maximalFunction_enorm μ (f + fun _ => -v)]
      simp only [g, Pi.add_apply, sub_eq_add_neg]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hMf, ?_⟩)
      (hgf.trans_le (maximalFunction_add_le hf.eNorm x))
    rw [maximalFunction_const]
    exact eNorm_ne_top
  -- Finiteness of `M f x` makes `f` integrable on the balls about `x`.
  have hint (r : ℝ) : IntegrableOn (fun z => f z - v) (ball x r) μ := by
    have hfr : IntegrableOn f (ball x r) μ := ⟨hf.restrict, hasFiniteIntegral_iff_eNorm.2
      ((setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne).trans_lt
        (ENNReal.mul_lt_top measure_ball_lt_top hMf.lt_top))⟩
    exact hfr.sub (integrableOn_const measure_ball_lt_top.ne)
  have hg0 : Tendsto (fun r => ⨍⁻ y in ball x r, g y ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hv
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun r => (setLAverage_enorm_eq_ofReal_setAverage_norm (hint r)).symm
  have hlim := tendsto_lintegral_mul_comp_sub_smul_of_tendsto_setLAverage hρ hmass hg hMg hg0
  -- The kernel is integrable, being dominated by `ρ ‖·‖`.
  have hk_int : Integrable k μ :=
    ⟨hk_meas, hasFiniteIntegral_iff_eNorm.2 ((lintegral_mono_ae hk).trans_lt hmass.lt_top)⟩
  have hlim' : Tendsto (fun ε : ℝ => (∫⁻ y, ρ ‖y‖ * g (x - ε • y) ∂μ).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rwa [ENNReal.toReal_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim'
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds zero_lt_one)]
    with ε (hε : 0 < ε) hlt
  exact norm_convolution_dilation_sub_smul_le hk_meas hk_int hk hf hε
    (hlt.trans ENNReal.one_lt_top).ne

/-- **Approximate identities converge at the Lebesgue points of `Lᵖ` functions**, `1 ≤ p ≤ ∞`.
Let `ρ` be nonincreasing on `[0, ∞)` with `∫⁻ y, ρ ‖y‖ ∂μ < ∞`, and let the real or complex kernel
`k` satisfy `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere. If `f ∈ Lᵖ` and the mean oscillation
`⨍_{B(x, r)} ‖f - v‖` tends to zero as `r → 0⁺`, then `(k_ε ⋆ f) x → (∫ k) • v` as `ε → 0⁺`,
where `k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)` and `n` is the dimension. -/
theorem tendsto_convolution_dilation_of_memLp (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) (hk_meas : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) {x : E} {v : V}
    (hv : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • v)) :=
  tendsto_convolution_dilation_of_tendsto_average_norm_sub hρ hmass hk_meas hk
    hf.aestronglyMeasurable (maximalFunction_lt_top_of_tendsto_setAverage_norm_sub μ hp hf hv).ne
    hv

/-- **Approximate identities converge almost everywhere on `Lᵖ`**, `1 ≤ p ≤ ∞`. Let `ρ` be
nonincreasing on `[0, ∞)` with `∫⁻ y, ρ ‖y‖ ∂μ < ∞`, and let the real or complex kernel `k`
satisfy `‖k y‖ₑ ≤ ρ ‖y‖` almost everywhere. If `f ∈ Lᵖ`, then for almost every `x`,
`(k_ε ⋆ f) x → (∫ k) • f x` as `ε → 0⁺`, where `k_ε y = ε⁻ⁿ • k (ε⁻¹ • y)` and `n` is the
dimension. -/
theorem ae_tendsto_convolution_dilation_of_memLp (hρ : AntitoneOn ρ (Ici 0))
    (hmass : ∫⁻ y, ρ ‖y‖ ∂μ ≠ ∞) (hk_meas : AEStronglyMeasurable k μ)
    (hk : ∀ᵐ y ∂μ, ‖k y‖ₑ ≤ ρ ‖y‖) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, Tendsto
      (fun ε : ℝ => ((fun y => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • y)) ⋆[lsmul 𝕜 𝕜, μ] f) x)
      (𝓝[>] 0) (𝓝 ((∫ y, k y ∂μ) • f x)) := by
  filter_upwards [μ.ae_tendsto_average_ball_norm_sub (hf.locallyIntegrable hp) 0] with x hx
  -- The centred balls `B(x, r)` are the case `K = 0` of the moving balls.
  exact tendsto_convolution_dilation_of_memLp hρ hmass hk_meas hk hp hf
    (hx (fun _ => x) id tendsto_id (.of_forall fun _ => by simp))

end TauCeti
