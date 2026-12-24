/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lipschitz.Rademacher
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Locally Lipschitz maps are Sobolev maps

Between finite-dimensional C¹ manifolds, local Lipschitz continuity in charts gives membership
in every local first-order Sobolev class, including exponent infinity. The classical differential
`mfderiv` is a weak differential, so one can test almost-everywhere inequalities on it directly.

As in `ContMDiff.hasWeakMFDerivMap_mfderiv`, the comparison in coordinates uses
`TauCeti.chartTangentHom_mfderiv`. Here the classical chain rule applies almost everywhere by
Rademacher's theorem. The Euclidean weak derivative is supplied by
`LocallyLipschitzOn.hasWeakFDerivOn_fderiv`.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, Appendix B, Lemma B.2, for the application to piecewise smooth functions.
-/

public section

open MeasureTheory Set
open scoped ENNReal Manifold

namespace TauCeti.ContMDiffHolder

variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N] {f : M → N}

/-- The preferred representative is locally Lipschitz on the open domain used to test weak
differentiability. -/
theorem locallyLipschitzOn_writtenInExtChartAt (hf : ContMDiffHolder I J 0 1 f) (x : M) :
    LocallyLipschitzOn (chartDomain I J f x) (writtenInExtChartAt I J x f) := by
  rw [coe_chartDomain, extChartAt_source]
  simp only [writtenInExtChartAt, extChartAt]
  exact (hf.locallyLipschitzOn_extend_comp_extend_symm (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x))).mono interior_subset

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddHaarMeasure] [FiniteDimensional ℝ F]

/-- A map locally Lipschitz in charts is locally Sobolev for every exponent. -/
theorem isSobolevMap {p : ℝ≥0∞} (hf : ContMDiffHolder I J 0 1 f) :
    IsSobolevMap I J p f :=
  isSobolevMap_iff.mpr ⟨hf.contMDiff.continuous, fun x ↦
    (hf.locallyLipschitzOn_writtenInExtChartAt x).memW1pLoc⟩

/-- The classical differential of a map locally Lipschitz in charts is a weak differential. -/
theorem hasWeakMFDerivMap_mfderiv (hf : ContMDiffHolder I J 0 1 f) :
    HasWeakMFDerivMap I J f (fun x ↦ mfderiv I J f x) := by
  refine hasWeakMFDerivMap_iff.mpr fun x ↦
    (hf.locallyLipschitzOn_writtenInExtChartAt x).hasWeakFDerivOn_fderiv.congr_ae_deriv
      ((ae_restrict_iff' (chartDomain I J f x).isOpen.measurableSet).mpr ?_)
  have hd := Manifold.ae_extend_of_ae hf.ae_mdifferentiableAt
    (IsManifold.chart_mem_maximalAtlas x) volume
  filter_upwards [hd] with y hy hyΩ
  rw [SetLike.mem_coe, mem_chartDomain, extChartAt_source] at hyΩ
  have h := interior_subset hyΩ
  -- By definition, `extChartAt I x` is `(chartAt H x).extend I`, so the preferred charts
  -- give `writtenInExtChartAt I J x f` as the representative in `chartTangentHom_mfderiv`.
  exact (chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (f x)) (interior_mono inter_subset_left hyΩ)
    h.2 (hy h.1)).symm

/-- Every weak differential of a map locally Lipschitz in charts agrees with its classical
differential almost everywhere. -/
theorem ae_eq_mfderiv (hf : ContMDiffHolder I J 0 1 f)
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}
    (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M, Df x = mfderiv I J f x :=
  hDf.ae_eq hf.contMDiff.continuous hf.hasWeakMFDerivMap_mfderiv

end TauCeti.ContMDiffHolder
