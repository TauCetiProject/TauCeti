/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Gradient bounds for pullbacks

If the differential does not increase lengths, the gradient of a pullback is bounded by
the ambient gradient. A compactly supported ambient test function then has finite pullback
energy for a measure that is finite over ambient compact sets.
-/

public noncomputable section

open Bundle Function MeasureTheory Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {ζ : N → ℝ}

/-- The pullback of a function by a map with a nonexpanding differential has gradient length
bounded by the gradient length of the function at the image point. -/
theorem norm_mgradient_comp_le {x : M} (hf : MDifferentiableAt I J f x)
    (hζ : MDifferentiableAt J 𝓘(ℝ) ζ (f x)) (hdf : ‖mfderiv I J f x‖ ≤ 1) :
    ‖mgradient I (ζ ∘ f) x‖ ≤ ‖mgradient J ζ (f x)‖ := by
  rw [norm_mgradient_eq_norm_mvfderiv, norm_mgradient_eq_norm_mvfderiv, mvfderiv_comp x hζ hf]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hdf)

/-- The squared pullback gradient of a compactly supported ambient test function is integrable
if the source measure is finite on preimages of ambient compact sets and the differential does
not increase lengths. -/
theorem integrable_norm_sq_mgradient_comp_of_hasCompactSupport
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle V (fun y : N ↦ TangentSpace J y)]
    [MeasurableSpace M] [OpensMeasurableSpace M] [T2Space N]
    (hf : ContMDiff I J 1 f) (hdf : ∀ x, ‖mfderiv I J f x‖ ≤ 1)
    (hζ : ContMDiff J 𝓘(ℝ) 1 ζ) (hζc : HasCompactSupport ζ)
    {μ : Measure M} (hμ : ∀ K : Set N, IsCompact K → μ (f ⁻¹' K) < ⊤) :
    Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ := by
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts (μ.map f) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hf.continuous.measurable hK.isClosed.measurableSet]
    exact hμ K hK⟩
  have hc : HasCompactSupport (fun y ↦ ‖mgradient J ζ y‖ ^ 2) := by
    apply hζc.mono'
    intro y hy
    by_contra hy'
    exact hy (by simp [mgradient_eq_zero_of_notMem_tsupport hy'])
  have hi := (continuous_norm_sq_mgradient hζ).integrable_of_hasCompactSupport (μ := μ.map f) hc
  refine (hi.comp_measurable hf.continuous.measurable).mono'
    (continuous_norm_sq_mgradient (hζ.comp hf)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mgradient_comp_le
    ((hf x).mdifferentiableAt one_ne_zero) ((hζ (f x)).mdifferentiableAt one_ne_zero) (hdf x)) 2

end TauCeti.Manifold
