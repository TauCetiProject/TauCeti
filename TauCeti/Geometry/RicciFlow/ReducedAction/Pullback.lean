/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback

/-!
# Reduced action under spatial pullback

A curve that is manifold differentiable on the open integration interval has the same
square-time action in the pullback metric as its image in the original metric. The pointwise
density formula uses the curve velocity chain rule and scalar curvature invariance under a map
with invertible differential.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hi : ∀ x, (mfderiv I J f x).IsInvertible)
  {T a b : ℝ} {α : ℝ → M}

/-- The regularized action density in the pullback metric equals that of the image curve. -/
theorem _root_.ContMDiff.regularizedReducedActionDensity_pullback {s : ℝ}
    (hα : MDifferentiableAt 𝓘(ℝ) I α s) :
    regularizedReducedActionDensity (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective))
        T α s = regularizedReducedActionDensity g T (f ∘ α) s := by
  have hfd := (hf (α s)).mdifferentiableAt (by simp)
  simp only [regularizedReducedActionDensity_def, curveVelocity_map hfd hα,
    ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.scalarCurvature_pullback_of_isInvertible _ hf hi,
    Function.comp_apply]

/-- The regularized densities of a curve and its image agree on the open integration interval. -/
theorem _root_.ContMDiff.regularizedReducedActionDensity_eqOn_uIoo_pullback
    (hα : MDifferentiableOn 𝓘(ℝ) I α (uIoo a b)) :
    EqOn (regularizedReducedActionDensity
        (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) T α)
      (regularizedReducedActionDensity g T (f ∘ α)) (uIoo a b) :=
  fun s hs ↦ hf.regularizedReducedActionDensity_pullback hi
    ((hα s hs).mdifferentiableAt (Ioo_mem_nhds hs.1 hs.2))

/-- Interval integrability of the square-time action density is preserved and reflected
by pullback along a smooth map with invertible differential. -/
theorem _root_.ContMDiff.intervalIntegrable_regularizedReducedActionDensity_pullback_iff
    (hα : MDifferentiableOn 𝓘(ℝ) I α (uIoo a b)) :
    IntervalIntegrable (regularizedReducedActionDensity
        (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) T α) volume a b ↔
      IntervalIntegrable (regularizedReducedActionDensity g T (f ∘ α)) volume a b :=
  ⟨fun h ↦ h.congr_uIoo (hf.regularizedReducedActionDensity_eqOn_uIoo_pullback hi hα),
    fun h ↦ h.congr_uIoo (hf.regularizedReducedActionDensity_eqOn_uIoo_pullback hi hα).symm⟩

/-- A differentiable curve's regularized action in the pullback metric equals the action of
its image, for either order of the integration endpoints. -/
theorem _root_.ContMDiff.regularizedReducedAction_pullback
    (hα : MDifferentiableOn 𝓘(ℝ) I α (uIoo a b)) :
    regularizedReducedAction I (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) T α a b =
      regularizedReducedAction J g T (f ∘ α) a b := by
  simp only [regularizedReducedAction_def]
  exact intervalIntegral.integral_congr_uIoo
    (hf.regularizedReducedActionDensity_eqOn_uIoo_pullback hi hα)

end TauCeti.Manifold
