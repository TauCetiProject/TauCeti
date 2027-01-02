/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic
public import TauCeti.Geometry.Manifold.Quasiregular.Simplicial
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Lattice
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Quasiregular.ContMDiff
import TauCeti.Geometry.Manifold.Quasiregular.Elliptic.Orientation
import TauCeti.Geometry.Manifold.Quasiregular.Precomposition
import TauCeti.Geometry.Manifold.SmoothTriangulation.SimplicialMap.Nonconstant

/-!
# Quasiregular ellipticity from simplicial maps

An orientation-preserving simplicial map with bounded distortion from a smooth triangulation of a
flat torus gives a quasiregular map from Euclidean space to its target after composition with
an orientation-preserving flat covering projection. If the projection reverses orientation, the
composite is quasiregular for the opposite target orientation, and precomposition with a Euclidean
reflection gives a witness for the original orientation. More generally the first factor can be a
quasiregular local diffeomorphism from Euclidean space. Its open range meets the interior of a
top-dimensional simplex, where the simplicial map has invertible differential. This gives a
non-constant composition even when the first factor is not surjective.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1.1 and Appendix B, Proposition B.1.
-/

public section

open MeasureTheory Bundle AbstractSimplicialComplex
open TauCeti.Manifold.Orientation
open _root_.PreAbstractSimplicialComplex (SimplicialMap)
open scoped ENNReal Manifold

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {α β : Type*} [DecidableEq β] {A : AbstractSimplicialComplex α}
  {B : AbstractSimplicialComplex β} {s : SimplicialMap A.toPreAbstractSimplicialComplex
    B.toPreAbstractSimplicialComplex}
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J 1 N] {n : ℕ} [NeZero n] {oN : Manifold.Orientation J N (Fin n)}
  {κN : Realization B ≃ₜ N}

namespace IsOrientationPreservingSimplicialMap

section Composition

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M (Fin n)} {κM : Realization A ≃ₜ M}

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]

/-- A bounded-distortion orientation-preserving simplicial map after a quasiregular local
diffeomorphism from Euclidean space witnesses ellipticity with the product of the
distortion bounds. -/
theorem isKQuasiregularlyElliptic_of_isLocalDiffeomorph
    (h : IsOrientationPreservingSimplicialMap oM oN κM κN s)
    (hM : IsSmoothTriangulation I 1 κM) (hN : IsSmoothTriangulation J 1 κN)
    (hK : oM.simplicialOuterDistortion oN κM κN s < ⊤)
    {q : (ℝ^n) → M} {K : ℝ} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ^n) I 1 q)
    (hqK : IsKQuasiregularMap (euclideanSpace n) oM K q) :
    IsKQuasiregularlyElliptic oN (K * max 1 (oM.simplicialOuterDistortion oN κM κN s).toReal) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasureSpace E := ⟨Measure.addHaar⟩
  have : (volume : Measure E).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar).IsAddHaarMeasure
  exact isKQuasiregularlyElliptic_iff.mpr ⟨simplicialManifoldMap κM κN s ∘ q,
    (hM.isKQuasiregularMap_simplicialManifoldMap hN hK).comp_isLocalDiffeomorph hqK hq le_rfl,
    h.exists_ne_comp_of_isOpen_range hq.isOpen_range⟩

end Composition

/-- An orientation-preserving simplicial map from a smoothly triangulated flat torus to a
smoothly triangulated manifold makes the target quasiregularly elliptic with the maximum of one
and the simplexwise outer distortion. The bound is finite by compactness of the torus. -/
theorem isKQuasiregularlyElliptic_of_flatQuotient
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)]
    {L : Submodule ℤ (ℝ^n)} [DiscreteTopology L] [IsZLattice ℝ L]
    {oT : Manifold.Orientation 𝓘(ℝ, ℝ^n) (Submodule.FlatQuotient L) (Fin n)}
    {κT : Realization A ≃ₜ Submodule.FlatQuotient L}
    (h : IsOrientationPreservingSimplicialMap oT oN κT κN s)
    (hT : IsSmoothTriangulation 𝓘(ℝ, ℝ^n) 1 κT) (hN : IsSmoothTriangulation J 1 κN) :
    IsKQuasiregularlyElliptic oN (max 1 (oT.simplicialOuterDistortion oN κT κN s).toReal) := by
  have hiso := EuclideanAddOrbitSpace.isLocalRiemannianIsometry_mk L (E := ℝ^n)
  have hq := hiso.isLocalDiffeomorph (n := 1) le_rfl (by simp)
  have hK := h.simplicialOuterDistortion_lt_top_of_compactSpace hT hN
  obtain hp | hp := forall_isOrientationPreservingAt_or_forall_isOrientationReversingAt
    hq.contMDiff hiso.isInvertible_mfderiv (euclideanSpace n) oT
  · simpa only [one_mul] using
      h.isKQuasiregularlyElliptic_of_isLocalDiffeomorph hT hN hK hq
        (hiso.isKQuasiregularMap_one hp)
  · have hneg : IsOrientationPreservingSimplicialMap (-oT) (-oN) κT κN s := by
      refine isOrientationPreservingSimplicialMap_iff.mpr fun σ hσ y hy ↦ ?_
      simpa only [isOrientationPreservingAt_neg_left, isOrientationReversingAt_neg_right] using
        isOrientationPreservingSimplicialMap_iff.mp h σ hσ y hy
    have hqK := hiso.isKQuasiregularMap_one fun x ↦
      (isOrientationPreservingAt_neg_right ..).mpr (hp x)
    have hdist : (-oT).simplicialOuterDistortion (-oN) κT κN s =
        oT.simplicialOuterDistortion oN κT κN s := by
      simp only [simplicialOuterDistortion_def, orientationAt_neg,
        _root_.Orientation.outerDistortion_neg_neg]
    have hKneg := hdist.symm ▸ hK
    simpa only [one_mul, isKQuasiregularlyElliptic_neg_iff, hdist] using
      hneg.isKQuasiregularlyElliptic_of_isLocalDiffeomorph hT hN hKneg hq hqK

end IsOrientationPreservingSimplicialMap

end TauCeti
