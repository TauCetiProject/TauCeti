/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.Compactness.Lindelof
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.AreaFormula
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Intrinsic Hausdorff measure of a Riemannian manifold

On a smooth Lindelöf boundaryless Riemannian manifold whose extended distance is the intrinsic
Riemannian distance, normalized Hausdorff measure in the manifold dimension equals Riemannian
volume. In small normal coordinates both measures have the same Jacobian density. The Lindelöf
hypothesis gives a countable open cover for the global equality.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Manifold MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

private theorem exists_open_hausdorff_restrict_eq_riemannianVolume_restrict (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      μHE[Module.finrank ℝ E].restrict U = (riemannianVolume I M).restrict U := by
  let T := TangentSpace I p
  borelize T
  obtain ⟨r, -, hn, hlip⟩ := exists_isNormalDomain_ball_lipschitzOnWith_riemannianExp
    (I := I) p (c := 2) (by norm_num)
  refine ⟨riemannianExp I M p '' ball 0 r, hn.isOpen_image, hn.self_mem_image, ?_⟩
  have hU := hn.isOpen.measurableSet
  let b := stdOrthonormalBasis ℝ T
  have hHaus := b.map_withDensity_riemannianJacobian_eq_euclideanHausdorffMeasure_restrict_of_injOn
    (I := I) hn.isOpen hlip.locallyLipschitzOn hU.nullMeasurableSet Subset.rfl hn.injOn
  have hvol := hn.isLocalDiffeomorphOn.map_withDensity_riemannianJacobian
    (by simp) hU hn.injOn b.toBasis
  rw [b.addHaar_eq_volume] at hvol
  have hdim : Module.finrank ℝ T = Module.finrank ℝ E := TauCeti.finrank_tangentSpace (I := I) p
  have hrestrict := hHaus.symm.trans hvol
  rwa [hdim] at hrestrict

/-- On a Lindelöf boundaryless Riemannian manifold with its intrinsic extended distance, the
normalized Hausdorff measure in the dimension of the manifold agrees with Riemannian volume. -/
theorem euclideanHausdorffMeasure_eq_riemannianVolume :
    (μHE[Module.finrank ℝ E] : Measure M) = riemannianVolume I M := by
  choose U hU hp heq using fun p : M ↦
    exists_open_hausdorff_restrict_eq_riemannianVolume_restrict (I := I) p
  obtain ⟨t, htc, ht⟩ := _root_.countable_cover_nhds fun p ↦ (hU p).mem_nhds (hp p)
  exact Measure.ext_of_biUnion_eq_univ htc ht fun p _ ↦ heq p

end TauCeti.Manifold
