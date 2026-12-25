/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# Reduced volume on a constant-rescaled slice

When the metric on the earlier slice is a constant rescaling of a reference metric,
the reduced volume can be integrated against the fixed reference measure.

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

end TauCeti.Manifold
