/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Comparison.BonnetMyers
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
public import TauCeti.AlgebraicTopology.UniversalCover.Compact
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Topology

/-!
# Finite fundamental group under the Bonnet–Myers bound

The complete pullback metric on the universal cover inherits the Ricci lower bound.
Bonnet–Myers compactness of the cover then makes its discrete basepoint fibre finite.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, Example 6.2.29.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative TauCeti.UniversalCover
open scoped ContDiff Manifold TauCeti

namespace TauCeti.Manifold

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- A complete Riemannian manifold with the Bonnet–Myers Ricci lower bound has a
finite fundamental group at the chosen basepoint. -/
theorem finite_fundamentalGroup_of_ricci_lowerBound
    (p : M) {κ : ℝ} (hκ : 0 < κ) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ x (v : TangentSpace I x), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v) :
    Finite (FundamentalGroup M p) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : TauCeti.SemilocallySimplyConnectedSpace M := I.semilocallySimplyConnectedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional (M := UniversalCover p) I
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  let : MetricSpace (UniversalCover p) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (UniversalCover p)
  have hproj := TauCeti.UniversalCover.isLocalRiemannianIsometry_proj (I := I) p
  have : CompleteSpace (UniversalCover p) := hproj.completeSpace_of_isCoveringMap (isCoveringMap p)
  have hRicU (x : UniversalCover p) (v : TangentSpace I x) :
      ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I (UniversalCover p)).ricciTensor x v v := by
    have h := hRic (proj x) (mfderiv I I (proj : UniversalCover p → M) x v)
    rwa [hproj.norm_mfderiv, hproj.ricciTensor_mfderiv] at h
  have : CompactSpace (UniversalCover p) :=
    compactSpace_of_ricci_lowerBound (I := I) hκ hdim hRicU
  exact finite_fundamentalGroup_of_compactSpace p

end TauCeti.Manifold
