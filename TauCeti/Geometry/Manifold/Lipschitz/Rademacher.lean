/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lipschitz.Basic
public import TauCeti.Geometry.Manifold.Measure.AE
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Rademacher's theorem for maps between manifolds

A locally Lipschitz map between finite-dimensional C¹ manifolds is differentiable almost
everywhere for the chartwise filter. This gives a classical differential to compare with weak
differentials, without a metric or a countability assumption on either manifold.

We use `LocallyLipschitzOn.ae_differentiableAt_of_mem` on the interior of each chart overlap.
`TauCeti.isNullSet_of_forall_ae_extChartAt_symm_notMem` handles the boundary of the overlap
and the passage from pairs of charts to the whole manifold.

## References

* H. Rademacher, *Über partielle und totale Differenzierbarkeit von Funktionen mehrerer
  Variabeln und über die Transformation der Doppelintegrale*, Math. Ann. 79 (1919), 340–359.
-/

public section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {f : M → N}

/-- **Rademacher's theorem.** A map locally Lipschitz in charts is differentiable almost
everywhere, including for models with boundary or corners. -/
theorem ContMDiffHolder.ae_mdifferentiableAt (hf : ContMDiffHolder I J 0 1 f) :
    ∀ᶠ x in Manifold.ae I M, MDifferentiableAt I J f x := by
  refine Manifold.ae_iff.mpr <| isNullSet_of_forall_ae_extChartAt_symm_notMem
    (H' := G) (subset_univ _) isOpen_univ hf.contMDiff.continuous.continuousOn
      Measure.addHaar fun a b ↦ ?_
  rw [univ_inter, ae_restrict_iff' isOpen_interior.measurableSet]
  have hL := hf.locallyLipschitzOn_extend_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas a) (IsManifold.chart_mem_maximalAtlas b)
  filter_upwards [(hL.mono interior_subset).ae_differentiableAt_of_mem
    (μ := Measure.addHaar) isOpen_interior] with z hz hzmem
  have h := interior_subset hzmem
  have hb : f ((extChartAt I a).symm z) ∈ (chartAt G b).source := h.2
  refine not_not.mpr ((mdifferentiableAt_iff_of_mem_source
    (extChartAt_symm_mem_chart_source h.1) hb).mpr
      ⟨hf.contMDiff.continuous.continuousAt, ?_⟩)
  rw [(extChartAt I a).right_inv h.1]
  -- The extended charts in `hz` are definitionally `extChartAt I a` and `extChartAt J b`.
  exact (hz hzmem).differentiableWithinAt

end TauCeti
