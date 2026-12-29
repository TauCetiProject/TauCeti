/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Rescaling

/-!
# Reduced volume under rescaling

When the metric on the earlier slice is a constant rescaling of a reference metric,
the reduced volume can be integrated against the fixed reference measure. Under parabolic
rescaling, the change of volume cancels the change in the dimensional normalization.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LindelofSpace M]
  {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {T τ : ℝ} {p : M} {S : Set ℝ}

/-- When the earlier slice is a constant rescaling of a reference metric, absorb the scale
into the normalization and integrate against the reference volume. Both sides vanish at
nonpositive backward time. -/
theorem reducedVolume_eq_lintegral_of_rescale {a : ℝ} (ha : 0 < a)
    (hg : g (T - τ) = g₀.rescale (fun _ ↦ a) contMDiff_const (fun _ ↦ ha)) :
    reducedVolume I g S T p τ =
      ENNReal.ofReal ((a / (4 * Real.pi * τ)) ^ ((Module.finrank ℝ E : ℝ) / 2)) *
      ∫⁻ x : WithMetric g₀,
        EReal.exp (-reducedDistance I g S T p x.ofWithMetric τ)
        ∂riemannianVolume I (WithMetric g₀) := by
  by_cases hτ : τ ≤ 0
  · simp only [reducedVolume_eq_zero_of_nonpos hτ, reducedDistance_eq_top_of_nonpos hτ,
      EReal.neg_top, EReal.exp_bot, lintegral_zero, mul_zero]
  have hτ' : 0 < τ := lt_of_not_ge hτ
  have hscale : 0 ≤ 4 * Real.pi * τ := by positivity
  have hnorm : (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      a ^ ((Module.finrank ℝ E : ℝ) / 2) =
      (a / (4 * Real.pi * τ)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hscale, Real.div_rpow ha.le hscale, div_eq_mul_inv]
    exact mul_comm _ _
  let φ (x : M) : ℝ≥0∞ := EReal.exp (-reducedDistance I g S T p x τ)
  rw [reducedVolume_def]
  -- Rewrite the earlier metric while keeping the weight as a function on the reference carrier.
  change _ * (∫⁻ x, φ x.ofWithMetric
    ∂riemannianVolume I (WithMetric (g (T - τ)))) = _
  rw [hg, WithMetric.lintegral_riemannianVolume_rescale φ,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hscale _)]
  rw [hnorm]

/-- Parabolic rescaling preserves normalized reduced volume when the terminal time,
backward time and admissible time set are transformed with the metric family. -/
theorem reducedVolume_parabolicRescale (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (S : Set ℝ) (p : M) (τ : ℝ) :
    reducedVolume I (parabolicRescale g t₀ hQ) ((fun s ↦ t₀ + s / Q) ⁻¹' S)
      (Q * (T - t₀)) p (Q * τ) = reducedVolume I g S T p τ := by
  have hslice : parabolicRescale g t₀ hQ (Q * (T - t₀) - Q * τ) =
      (g (T - τ)).rescale (fun _ ↦ Q) contMDiff_const (fun _ ↦ hQ) := by
    rw [parabolicRescale_def, ← mul_sub, mul_div_cancel_left₀ _ hQ.ne', ← add_sub_assoc,
      add_sub_cancel]
  have hnorm : Q / (4 * Real.pi * (Q * τ)) = (4 * Real.pi * τ)⁻¹ := by
    rw [← mul_assoc, mul_comm _ Q, mul_assoc, div_mul_eq_div_div, div_self hQ.ne', one_div]
  rw [reducedVolume_eq_lintegral_of_rescale hQ hslice, reducedVolume_def, hnorm,
    ← Real.rpow_neg_eq_inv_rpow, ← neg_div]
  simp only [reducedDistance_parabolicRescale]

end TauCeti.Manifold
