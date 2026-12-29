/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization

/-!
# Smooth metric families near an interior time

A reparametrization extends a smooth metric family near an interior time to the whole real line.

## References

* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ F V}

/-- At an interior time, a smooth change of time gives a globally smooth metric family
that agrees with the original family on a neighborhood of that time. -/
theorem IsSmoothMetricFamilyOn.exists_smooth_reparametrization {s : Set ℝ}
    (hr : IsSmoothMetricFamilyOn r s) {t : ℝ} (ht : t ∈ interior s) :
    ∃ r', IsSmoothMetricFamilyOn r' univ ∧ r' =ᶠ[𝓝 t] r := by
  obtain ⟨f, hf, hmem, hnear⟩ := exists_contDiff_timeMap_of_mem_interior ht
  exact ⟨r ∘ f, hr.comp hf.contDiffOn (fun q _ ↦ hmem q),
    hnear.mono (fun _ hq ↦ congrArg r hq)⟩

end

variable [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Near an interior time a smooth family agrees with a family admitting a globally smooth
nondegenerate metric representative. -/
theorem IsSmoothMetricFamilyOn.exists_nondegenerateMetricFamily_eventuallyEq {s : Set ℝ}
    (hr : IsSmoothMetricFamilyOn r s) {t : ℝ} (ht : t ∈ interior s) :
    ∃ (r' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
      (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ),
      r' =ᶠ[𝓝 t] r ∧ ∀ q, g.metric q = (r' q).toNondegenerateMetric := by
  obtain ⟨r', hr', hnear⟩ := hr.exists_smooth_reparametrization ht
  obtain ⟨g, hg⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric
    r' (isSmoothMetricFamilyOn_univ.mp hr')
  exact ⟨r', g, hnear, hg⟩

end TauCeti
