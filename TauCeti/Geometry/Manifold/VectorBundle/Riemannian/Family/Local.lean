/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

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
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Near an interior time a smooth family agrees with a family admitting a globally smooth
nondegenerate metric representative. -/
theorem IsSmoothMetricFamilyOn.exists_nondegenerateMetricFamily_eventuallyEq {s : Set ℝ}
    (hr : IsSmoothMetricFamilyOn r s) {t : ℝ} (ht : t ∈ interior s) :
    ∃ (r' : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
      (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ),
      r' =ᶠ[𝓝 t] r ∧ ∀ q, g.metric q = (r' q).toNondegenerateMetric := by
  obtain ⟨f, hfs, hmem, hnear⟩ :=
    exists_contDiff_forall_mem_eventuallyEq_id (mem_interior_iff_mem_nhds.1 ht)
  obtain ⟨g, hg⟩ := ContMDiffNondegenerateMetricFamily.exists_metric_eq_toNondegenerateMetric
    (r ∘ f) (contMDiff_inner_comp_time r hr.contMDiffOn hfs.contMDiff hmem)
  exact ⟨r ∘ f, g, hnear.mono (fun _ hq ↦ congrArg r hq), hg⟩

end TauCeti
