/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Mollification of Lipschitz functions

Let `ψ` be `K`-Lipschitz on a finite-dimensional real normed space and let `ρ` be a smooth bump
centred at `0`. The derivative in a direction `v` of the mollification `ρ.normed μ ⋆ ψ` is the
mollification of the directional derivative `∂_v ψ`, which exists almost everywhere by
Rademacher's theorem and is the weak derivative of `ψ`. Hence these derivatives are bounded by
`K ‖v‖`. When the radii shrink to zero with a bounded ratio of outer to inner radius, they converge
to `∂_v ψ` almost everywhere, by the Lebesgue differentiation theorem. Integrals against the
directional derivatives of the mollifications converge to the integral against `∂_v ψ` by
dominated convergence along countably generated filters.

These are the estimates that pass an identity proved for smooth factors to Lipschitz ones by
dominated convergence, as in the Leibniz rule `TauCeti.HasWeakLineDerivOn.lipschitzWith_smul`.

## Main results

* `LipschitzWith.fderiv_normed_convolution`: for vector-valued functions the full derivative
  is the mollification of the almost-everywhere Fréchet derivative.
* `LipschitzWith.ae_tendsto_fderiv_normed_convolution`: these derivatives converge almost
  everywhere to the Fréchet derivative as the bumps shrink.
* `LipschitzWith.fderiv_normed_convolution_apply`: the directional derivative of the mollification
  is the mollification of the almost-everywhere directional derivative.
* `LipschitzWith.norm_fderiv_normed_convolution_apply_le`: these derivatives are bounded by
  `K ‖v‖`.
* `LipschitzWith.ae_tendsto_fderiv_normed_convolution_apply`: they converge almost everywhere to
  the directional derivative as the bumps shrink.
* `LipschitzWith.tendsto_integral_fderiv_normed_convolution_apply_smul`: integrals against the
  directional derivatives of the mollifications converge as the bumps shrink.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed.,
  §4.2.2 and §4.2.3.
-/

public section

open ContinuousLinearMap Filter Metric MeasureTheory
open scoped NNReal Convolution ContDiff Topology

namespace LipschitzWith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {K : ℝ≥0} {ψ : E → ℝ}

section FDeriv

variable {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F}

/-- The almost-everywhere Fréchet derivative of a Lipschitz function is locally integrable. -/
private theorem locallyIntegrable_fderiv (hf : LipschitzWith K f) :
    LocallyIntegrable (fderiv ℝ f) μ := by
  borelize (E →L[ℝ] F)
  exact (locallyIntegrable_const (K : ℝ)).mono
    (measurable_fderiv ℝ f).aestronglyMeasurable
    (.of_forall fun z ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg] using
      (norm_fderiv_le_of_lipschitz ℝ hf (x₀ := z)))

/-- The derivative of a normalized-bump mollification of a Lipschitz function is the
mollification of its almost-everywhere Fréchet derivative. -/
theorem fderiv_normed_convolution (hf : LipschitzWith K f)
    (ρ : ContDiffBump (0 : E)) (x : E) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x =
      (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have hD : TauCeti.HasWeakFDerivOn μ ⊤ f (fderiv ℝ f) :=
    hf.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have h := hD.fderiv_convolution_right hf.continuous.locallyIntegrable hf.locallyIntegrable_fderiv
    (ρ.normed μ) ρ.contDiff_normed ρ.hasCompactSupport_normed x (fun _ _ ↦ trivial)
  rw [convolution_flip, convolution_flip] at h
  exact h

/-- As normalized bumps shrink to `0` with a bounded ratio of outer to inner radius, the
Fréchet derivatives of the mollifications of a Lipschitz function converge almost everywhere to
its Fréchet derivative. -/
theorem ae_tendsto_fderiv_normed_convolution (hf : LipschitzWith K f) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)} {C : ℝ}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) (h'ρ : ∀ᶠ i in l, (ρ i).rOut ≤ C * (ρ i).rIn) :
    ∀ᵐ x ∂μ, Tendsto (fun i => fderiv ℝ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] f) x) l
      (𝓝 (fderiv ℝ f x)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ h'ρ
    hf.locallyIntegrable_fderiv] with x hx
  simpa only [hf.fderiv_normed_convolution] using hx

end FDeriv

/-- The derivative in a direction `v` of the mollification of a Lipschitz function is the
mollification of its directional derivative `∂_v ψ`, which exists almost everywhere. -/
theorem fderiv_normed_convolution_apply (hψ : LipschitzWith K ψ) (ρ : ContDiffBump (0 : E))
    (x v : E) :
    fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v =
      (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] fun y => lineDeriv ℝ ψ y v) x := by
  have hweak : TauCeti.HasWeakLineDerivOn μ ⊤ ψ (fun y => lineDeriv ℝ ψ y v) v :=
    hψ.locallyLipschitz.locallyLipschitzOn.hasWeakLineDerivOn
      ((hψ.ae_lineDifferentiableAt v).mono fun x hx _ => hx.hasLineDerivAt)
  have hl := hweak.lineDeriv_convolution_right hψ.continuous.locallyIntegrable (ρ.normed μ)
    ρ.contDiff_normed ρ.hasCompactSupport_normed x (by simp)
  rw [convolution_flip, convolution_flip] at hl
  rw [← hl, ((ρ.contDiff_normed_convolution hψ.continuous.locallyIntegrable (n := 1)).differentiable
    one_ne_zero x).lineDeriv_eq_fderiv]

/-- The derivatives in a direction `v` of the mollifications of a `K`-Lipschitz function are
bounded by `K ‖v‖`. -/
theorem norm_fderiv_normed_convolution_apply_le (hψ : LipschitzWith K ψ)
    (ρ : ContDiffBump (0 : E)) (x v : E) :
    ‖fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v‖ ≤ K * ‖v‖ := by
  rw [hψ.fderiv_normed_convolution_apply, ← dist_zero_right]
  exact dist_convolution_le (by positivity) ρ.support_normed_eq.subset ρ.nonneg_normed
    ρ.integral_normed (measurable_lineDeriv hψ.continuous).aestronglyMeasurable fun y _ => by
      rw [dist_zero_right]
      exact norm_lineDeriv_le_of_lipschitz ℝ hψ

/-- As normalized bumps shrink to `0` with a bounded ratio of outer to inner radius, the
derivatives in a direction `v` of the mollifications of a Lipschitz function converge almost
everywhere to its directional derivative `∂_v ψ`. -/
theorem ae_tendsto_fderiv_normed_convolution_apply (hψ : LipschitzWith K ψ) {ι : Type*}
    {l : Filter ι} {ρ : ι → ContDiffBump (0 : E)} {C : ℝ}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) (h'ρ : ∀ᶠ i in l, (ρ i).rOut ≤ C * (ρ i).rIn)
    (v : E) :
    ∀ᵐ x ∂μ, Tendsto (fun i => fderiv ℝ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v) l
      (𝓝 (lineDeriv ℝ ψ x v)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hρ h'ρ
    ((hψ.memLp_lineDeriv v).locallyIntegrable le_top)] with x hx
  simpa only [hψ.fderiv_normed_convolution_apply] using hx

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- As normalized bumps shrink to `0` with a bounded ratio of outer to inner radius, integrals
against the directional derivatives of the mollifications of a Lipschitz function `ψ` converge to
the integral against its directional derivative: `∫ ∂_v (ρᵢ ⋆ ψ) w → ∫ (∂_v ψ) w` for integrable
`w`. -/
theorem tendsto_integral_fderiv_normed_convolution_apply_smul (hψ : LipschitzWith K ψ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ι → ContDiffBump (0 : E)} {C : ℝ}
    (hρ : Tendsto (fun i => (ρ i).rOut) l (𝓝 0)) (h'ρ : ∀ᶠ i in l, (ρ i).rOut ≤ C * (ρ i).rIn)
    (v : E) {w : E → G} (hw : Integrable w μ) :
    Tendsto (fun i => ∫ x, fderiv ℝ ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v • w x ∂μ) l
      (𝓝 (∫ x, lineDeriv ℝ ψ x v • w x ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun x => (K * ‖v‖) * ‖w x‖)
    (Eventually.of_forall fun i =>
      ((((ρ i).contDiff_normed_convolution hψ.continuous.locallyIntegrable
        (n := ⊤)).continuous_fderiv (by simp)).clm_apply
          continuous_const).aestronglyMeasurable.smul hw.1)
    (Eventually.of_forall fun i => Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hψ.norm_fderiv_normed_convolution_apply_le (ρ i) x v)
        (norm_nonneg _))
    (hw.norm.const_mul _)
    ((hψ.ae_tendsto_fderiv_normed_convolution_apply hρ h'ρ v).mono fun x hx =>
      hx.smul_const (w x))

end LipschitzWith
