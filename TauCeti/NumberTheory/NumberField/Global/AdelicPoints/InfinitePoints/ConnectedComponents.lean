/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
import TauCeti.RingTheory.WeilRestriction.Basic
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Connected.Pi
import TauCeti.Topology.ConnectedComponents

/-!
# The infinite adelic points have finitely many connected components

Let `K` be a number field and `G = Spec H` an affine monoid or group of finite type over `K`. This
file shows that the space `G(K_∞)`, which is the product of the spaces `G(K_w)` over the infinite
places `w` of `K`, has finitely many connected components. Restriction of scalars from `K` to `ℚ`
reduces this to the real points of an affine scheme of finite type
(`TauCeti.PointTopology.instFiniteConnectedComponentsRealPoints`).

## Main results

* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfinitePoints` and
  `TauCeti.AdelicPoints.instFiniteConnectedComponentsPiInfiniteLocalPoints`: the spaces `G(K_∞)`
  and `∏_{w | ∞} G(K_w)` have finitely many connected components.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1, Theorem 3.12.
-/

public section

open NumberField TauCeti.PointTopology

namespace TauCeti.AdelicPoints

/-- The case of a totally real field of `instFiniteConnectedComponentsInfinitePoints`, which is
deduced from it. It is stated for a field `F` and not only for `ℚ`, because there are two instances
of `Algebra ℚ w.Completion`. -/
private theorem finite_connectedComponents_infinitePoints_of_isTotallyReal (F H : Type*) [Field F]
    [NumberField F] [IsTotallyReal F] [CommRing H] [Bialgebra F H] [Algebra.FiniteType F H] :
    Finite (ConnectedComponents (InfinitePoints F H)) := by
  have (w : InfinitePlace F) : Finite (ConnectedComponents (InfiniteLocalPoints F H w)) := by
    have hw := IsTotallyReal.isReal w
    let _ : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
    let e := (InfinitePlace.Completion.realContinuousAlgEquiv hw rfl).mapValueContinuousMulEquiv
      (H₁ := H)
    exact e.continuous.finite_connectedComponents_of_surjective e.surjective
  have : Finite (ConnectedComponents (∀ w, InfiniteLocalPoints F H w)) :=
    .of_equiv _ ConnectedComponents.piEquiv.symm
  let e := (infinitePointsContinuousMulEquiv F H).symm
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

variable (K H : Type*) [Field K] [NumberField K] [CommRing H] [Bialgebra K H]
  [Algebra.FiniteType K H]

/-- The points over the infinite adeles of an affine monoid or group of finite type over a number
field have finitely many connected components. -/
instance instFiniteConnectedComponentsInfinitePoints :
    Finite (ConnectedComponents (InfinitePoints K H)) := by
  have : Algebra.FiniteType ℚ (Algebra.WeilRestriction ℚ K H) :=
    Algebra.WeilRestriction.instFiniteType
  have := finite_connectedComponents_infinitePoints_of_isTotallyReal ℚ
    (Algebra.WeilRestriction ℚ K H)
  let e := Algebra.WeilRestriction.infinitePointsContinuousMulEquiv ℚ K H
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

/-- The product over the infinite places of the local points of an affine monoid or group of finite
type over a number field has finitely many connected components. -/
instance instFiniteConnectedComponentsPiInfiniteLocalPoints :
    Finite (ConnectedComponents (∀ w, InfiniteLocalPoints K H w)) :=
  (infinitePointsContinuousMulEquiv K H).continuous.finite_connectedComponents_of_surjective
    (infinitePointsContinuousMulEquiv K H).surjective

end TauCeti.AdelicPoints
