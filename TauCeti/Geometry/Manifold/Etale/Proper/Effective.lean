/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Effective
public import TauCeti.Geometry.Manifold.Etale.Proper.Basic

/-!
# The effective reduction of a proper étale Lie groupoid

The effective quotient `TauCeti.EffectiveQuotient C` of a groupoid divides out the arrows inducing
identity germs of diffeomorphism on the objects. For a proper étale Lie groupoid `C`, its objects
carry the manifold structure of the objects of `C` and its total arrows the manifold structure
pulled back along its source (`TauCeti.EffectiveQuotient.chartedSpaceArrows`), for which source and
target are local diffeomorphisms, its arrows are Hausdorff and its source–target map is proper
(`TauCeti.Geometry.Manifold.Etale.Effective`,
`TauCeti.Topology.CategoryTheory.Groupoid.Effective.Topology`). This file assembles these into the
statement that the effective quotient is again a proper étale Lie groupoid
(`TauCeti.EffectiveQuotient.isProperEtaleGroupoid`), modelled on the model of the objects for both
objects and arrows, so that the constructions on proper étale Lie groupoids, such as the tangent
orbibundle, apply to the effective reduction.

## Main results

* `TauCeti.EffectiveQuotient.isProperEtaleGroupoid`: the effective reduction of a proper étale Lie
  groupoid is a proper étale Lie groupoid.

## References

* I. Moerdijk, [*Orbifolds as groupoids: an introduction*](https://arxiv.org/abs/math/0203100),
  Section 2.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 1.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

namespace TauCeti.EffectiveQuotient

variable {E H F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {C : Type*} [Groupoid C] [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace K (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsProperEtaleGroupoid I J C]

/-- **The effective reduction is a proper étale presentation.** The effective quotient of a
proper étale Lie groupoid, with the manifold structure of the objects of `C` on its objects and the
one pulled back along its source on its total arrows, is a proper étale Lie groupoid. -/
theorem isProperEtaleGroupoid :
    haveI := IsLieGroupoid.isTopologicalGroupoid I J C
    letI := chartedSpaceArrows (H := H)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)).isLocalHomeomorph
    haveI := isManifold_arrows (I := I) (n := ∞)
      (IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)).isLocalHomeomorph
    IsProperEtaleGroupoid I I (EffectiveQuotient C) := by
  have := IsLieGroupoid.isTopologicalGroupoid I J C
  have hs := IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)
  let := chartedSpaceArrows (H := H) hs.isLocalHomeomorph
  have := isManifold_arrows (I := I) (n := ∞) hs.isLocalHomeomorph
  have := isTopologicalGroupoid hs.isLocalHomeomorph
  have := IsLieGroupoid.secondCountableTopology_arrows (I := I) (J := J) (C := C)
  have := secondCountableTopology_arrows hs.isLocalHomeomorph
  have := IsProperEtaleGroupoid.t2Space_arrows I J (C := C)
  have := t2Space_arrows (IsProperEtaleGroupoid.isProperMap_source_target I J) hs
    (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := I) (J := J)) (by simp)
  exact .of_isTopologicalGroupoid (isLocalDiffeomorph_source hs.isLocalHomeomorph)
    (isLocalDiffeomorph_target hs
      (IsProperEtaleGroupoid.isLocalDiffeomorph_target (I := I) (J := J)))
    (isProperMap_source_target (IsProperEtaleGroupoid.isProperMap_source_target I J))

end TauCeti.EffectiveQuotient
