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
# Compact universal cover and finite fundamental group under the Bonnet–Myers bound

The complete pullback metric on the universal cover inherits the Ricci lower bound.
The Bonnet–Myers theorem gives compactness of the cover, and its discrete basepoint fibre is finite.
Both the normalized bound `Ric ≥ (n - 1) κ g` and the lower bound `Ric ≥ λ g`
give compactness and finiteness at any chosen basepoint.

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

/-- The universal Riemannian cover of a complete manifold with the normalized
Bonnet–Myers Ricci lower bound is compact. -/
theorem compactSpace_universalCover_of_le_ricciTensor
    (p : M) {κ : ℝ} (hκ : 0 < κ) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ x (v : TangentSpace I x), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v) :
    CompactSpace (UniversalCover p) := by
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
  exact compactSpace_of_le_ricciTensor (I := I) hκ hdim hRicU

/-- The universal Riemannian cover of a complete manifold of dimension at least two
with `Ric ≥ λ g` for a positive `λ` is compact. -/
theorem compactSpace_universalCover_of_pos_mul_norm_sq_le_ricciTensor
    (p : M) {ricciBound : ℝ} (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ x (v : TangentSpace I x), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v) : CompactSpace (UniversalCover p) := by
  obtain ⟨hκ, hRic'⟩ :=
    div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor hbound hdim hRic
  exact compactSpace_universalCover_of_le_ricciTensor p hκ hdim hRic'

/-- A complete Riemannian manifold with the Bonnet–Myers Ricci lower bound has a
finite fundamental group at the chosen basepoint. -/
theorem finite_fundamentalGroup_of_le_ricciTensor
    (p : M) {κ : ℝ} (hκ : 0 < κ) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ x (v : TangentSpace I x), ((Module.finrank ℝ E : ℝ) - 1) * κ * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v) :
    Finite (FundamentalGroup M p) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : TauCeti.SemilocallySimplyConnectedSpace M := I.semilocallySimplyConnectedSpace M
  have : CompactSpace (UniversalCover p) :=
    compactSpace_universalCover_of_le_ricciTensor p hκ hdim hRic
  exact finite_fundamentalGroup_of_compactSpace p

/-- A complete Riemannian manifold of dimension at least two with `Ric ≥ λ g`
for a positive `λ` has a finite fundamental group at the chosen basepoint. -/
theorem finite_fundamentalGroup_of_pos_mul_norm_sq_le_ricciTensor
    (p : M) {ricciBound : ℝ} (hbound : 0 < ricciBound) (hdim : 1 < Module.finrank ℝ E)
    (hRic : ∀ x (v : TangentSpace I x), ricciBound * ‖v‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor x v v) :
    Finite (FundamentalGroup M p) := by
  obtain ⟨hκ, hRic'⟩ :=
    div_pos_and_le_ricciTensor_of_pos_mul_norm_sq_le_ricciTensor hbound hdim hRic
  exact finite_fundamentalGroup_of_le_ricciTensor p hκ hdim hRic'

end TauCeti.Manifold
