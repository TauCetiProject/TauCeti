/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.RingTheory.WeilRestriction.Basic
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.ConnectedComponents

/-!
# The infinite adelic points have finitely many connected components

Let `K` be a number field and `G = Spec H` an affine monoid or group scheme of finite type over
`K`. The space `G(K_∞) = ∏_{w | ∞} G(K_w)` has finitely many connected components, and so has the
subgroup of `G(K_∞)` cut out by a Hopf ideal, for example the infinite adelic points of the centre
of `G`.

Restriction of scalars reduces the statement to `K = ℚ`, where `G(ℚ_∞) = G(ℝ)` is the set of real
points of an affine variety.

## Main results

* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfinitePoints` and
  `TauCeti.AdelicPoints.instFiniteConnectedComponentsPiInfiniteLocalPoints`: the spaces `G(K_∞)`
  and `∏_{w | ∞} G(K_w)` have finitely many connected components.
* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfiniteQuotientPointsSubgroup`: the points
  of `G(K_∞)` vanishing on a Hopf ideal have finitely many connected components.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.12.
-/

public section

open NumberField TauCeti.PointTopology TauCeti.CommHopfAlgCat

namespace TauCeti.AdelicPoints

section Bialgebra

variable (K H : Type*) [Field K] [NumberField K] [CommRing H] [Bialgebra K H]
  [Algebra.FiniteType K H]

/-- The infinite adelic points of an affine monoid of finite type over a number field have finitely
many connected components. -/
instance instFiniteConnectedComponentsInfinitePoints :
    Finite (ConnectedComponents (InfinitePoints K H)) := by
  let e : WithConv (Algebra.WeilRestriction ℚ K H →ₐ[ℚ] ℝ) ≃ₜ* InfinitePoints K H :=
    (InfiniteAdeleRing.ratEquiv.mapValueContinuousMulEquiv (H₁ := Algebra.WeilRestriction ℚ K H)
      |>.symm).trans (Algebra.WeilRestriction.infinitePointsContinuousMulEquiv ℚ K H)
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

/-- The product of the local points at the infinite places has finitely many connected
components. -/
instance instFiniteConnectedComponentsPiInfiniteLocalPoints :
    Finite (ConnectedComponents (∀ w, InfiniteLocalPoints K H w)) :=
  (infinitePointsContinuousMulEquiv K H).continuous.finite_connectedComponents_of_surjective
    (infinitePointsContinuousMulEquiv K H).surjective

end Bialgebra

universe u

variable {K : Type*} [Field K] [NumberField K] (H : _root_.CommHopfAlgCat.{u} K)
  [Algebra.FiniteType K H]

/-- The infinite adelic points of the closed subgroup scheme cut out by a Hopf ideal `I` have
finitely many connected components. -/
instance instFiniteConnectedComponentsInfiniteQuotientPointsSubgroup (I : HopfIdeal K H) :
    Finite (ConnectedComponents
      (quotientPointsSubgroup H I (CommAlgCat.of K (InfiniteAdeleRing K)))) := by
  have : Algebra.FiniteType K (CommHopfAlgCat.quotient H I) :=
    .of_surjective (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
      (CommHopfAlgCat.mkQuotient_surjective H I)
  let e := quotientPointsSubgroupContinuousMulEquiv (InfiniteAdeleRing K) H I
  have : Finite (ConnectedComponents
      (WithConv (CommHopfAlgCat.quotient H I →ₐ[K] InfiniteAdeleRing K))) :=
    instFiniteConnectedComponentsInfinitePoints K (CommHopfAlgCat.quotient H I)
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

end TauCeti.AdelicPoints
