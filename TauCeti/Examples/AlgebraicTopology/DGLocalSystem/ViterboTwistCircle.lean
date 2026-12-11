/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.ViterboTwist.StiefelWhitney
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Circle

/-!
# Check: the Viterbo twist of the circle is trivial

The degree-zero Viterbo twist `η₀ = σ ⊗ ev₀^*(o_M^{-1}) ⊗ ev₀^*(o_M^{-w})` of a compact manifold
`M` (`TauCeti.RankOneLocalSystem.stiefelWhitneyViterboTwist`) involves the second Stiefel–Whitney
class of `TM` and the orientation local system of `M`. On the circle both factors are trivial: the
tangent bundle is a line bundle, so `w₂(TS¹) = 0`, and the circle is orientable
(`TauCeti.circleOrientation`). So `η₀` is trivial at every free loop of the circle, for every
continuous Riemannian metric used to form `w₂(TS¹)`, every auxiliary model space and every
coefficient ring. In the Viterbo isomorphism for `T*S¹` the free loop homology therefore carries
no twist, on every component of `𝓛S¹`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1.
-/

public section

noncomputable section

open Module Bundle
open scoped Manifold

namespace TauCeti

namespace Examples.ViterboTwistCircle

/-- **The Viterbo twist of the circle is trivial** at every free loop, for every continuous
Riemannian metric on the circle and every auxiliary model space used to form `w₂(TS¹)`. -/
theorem stiefelWhitneyViterboTwist_circle_eq_one (R : Type*) [CommRing R]
    (g : ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡 1) : Circle → Type))
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (Fin 1)))] (γ : MooreFreeLoopSpace Circle) :
    RankOneLocalSystem.stiefelWhitneyViterboTwist R finrank_euclideanSpace_fin g V γ = 1 :=
  (circleOrientation.toHomologicalOrientation (E := EuclideanSpace ℝ (Fin 1))
    finrank_euclideanSpace_fin).stiefelWhitneyViterboTwist_eq_one_of_finrank_le_one
    finrank_euclideanSpace_fin g V finrank_euclideanSpace_fin.le γ

end Examples.ViterboTwistCircle

end TauCeti
