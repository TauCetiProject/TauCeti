/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.Basic
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.NormedAlgebra
import TauCeti.RingTheory.FiniteType.Generators
import TauCeti.Topology.Algebra.PointTopology.RealComponents
import TauCeti.Topology.Connected.Pi
import TauCeti.Topology.ConnectedComponents

/-!
# The infinite adelic points have finitely many connected components

Let `K` be a number field and `G = Spec H` an affine monoid or group of finite type over `K`. Each
completion `K_w` at an infinite place is a finite-dimensional real algebra, so `G(K_w)` has
finitely many connected components, and hence so does `G(K_∞) = ∏_{w | ∞} G(K_w)`. No smoothness is
needed. The components of `G(K_∞)` are the families of components of the groups `G(K_w)`, so their
number is the product of the numbers of components at the infinite places.

For a group `G` it follows that the identity component `G(K_∞)⁰`, which is the product of the
identity components `G(K_w)⁰`, is an open subgroup of finite index: this is the general fact
`OpenSubgroup.connectedComponentOfOne` on topological groups with finitely many components.

The subgroup of `G(K_∞)` cut out by a Hopf ideal, for example the infinite adelic points of the
centre of `G`, also has finitely many connected components.

## Main declarations

* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfiniteLocalPoints`: `G(K_w)` has finitely
  many connected components.
* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfinitePoints`: `G(K_∞)` has finitely many
  connected components.
* `TauCeti.AdelicPoints.instFiniteConnectedComponentsPiInfiniteLocalPoints`: so does the product
  `∏_{w | ∞} G(K_w)`.
* `TauCeti.AdelicPoints.instFiniteConnectedComponentsInfiniteQuotientPointsSubgroup`: the points of
  `G(K_∞)` vanishing on a Hopf ideal have finitely many connected components.
* `TauCeti.AdelicPoints.connectedComponentsInfinitePointsEquiv`: the components of `G(K_∞)` are the
  families of components of the `G(K_w)`.
* `TauCeti.AdelicPoints.natCard_connectedComponents_infinitePoints`: the number of components.
* `TauCeti.AdelicPoints.mem_connectedComponentOfOne_infinitePoints_iff`: the identity component is
  computed place by place.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.4, p. 8.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open NumberField

open scoped NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open TauCeti.PointTopology

variable {K H : Type*} [Field K]

section Semiring

variable [Semiring H] [Bialgebra K H]

variable (K H) in
/-- The connected components of `G(K_∞)` are the families of connected components of the spaces
`G(K_w)`, for `w` running over the infinite places of `K`. -/
noncomputable def connectedComponentsInfinitePointsEquiv :
    ConnectedComponents (InfinitePoints K H) ≃
      ∀ w, ConnectedComponents (InfiniteLocalPoints K H w) :=
  (infinitePointsContinuousMulEquiv K H).toHomeomorph.connectedComponentsCongr.toEquiv.trans
    ConnectedComponents.piEquiv

/-- The component of an infinite point corresponds to the family of the components of its
projections. -/
@[simp]
theorem connectedComponentsInfinitePointsEquiv_coe (x : InfinitePoints K H) :
    connectedComponentsInfinitePointsEquiv K H x = fun w ↦
      (infiniteLocalProjection K H w x : ConnectedComponents (InfiniteLocalPoints K H w)) := by
  simp [connectedComponentsInfinitePointsEquiv]

/-- The inverse sends the family of the components of points `x w` of `G(K_w)` to the component of
the infinite point assembled from them. -/
@[simp]
theorem connectedComponentsInfinitePointsEquiv_symm_coe (x : ∀ w, InfiniteLocalPoints K H w) :
    (connectedComponentsInfinitePointsEquiv K H).symm
        (fun w ↦ (x w : ConnectedComponents (InfiniteLocalPoints K H w))) =
      ((infinitePointsContinuousMulEquiv K H).symm x : InfinitePoints K H) := by
  simp [Equiv.symm_apply_eq]

/-- The number of connected components of `G(K_∞)` is the product over the infinite places `w` of
the numbers of connected components of the spaces `G(K_w)`. -/
theorem natCard_connectedComponents_infinitePoints [Fintype (InfinitePlace K)] :
    Nat.card (ConnectedComponents (InfinitePoints K H)) =
      ∏ w, Nat.card (ConnectedComponents (InfiniteLocalPoints K H w)) := by
  rw [Nat.card_congr (connectedComponentsInfinitePointsEquiv K H), Nat.card_pi]

end Semiring

section FiniteType

variable [Semiring H] [Bialgebra K H] [Algebra.FiniteType K H]

/-- The points of an affine monoid or group of finite type over the completion at an infinite place
have finitely many connected components. -/
instance instFiniteConnectedComponentsInfiniteLocalPoints (w : InfinitePlace K) :
    Finite (ConnectedComponents (InfiniteLocalPoints K H w)) :=
  -- This is the instance for points with values in a finite-dimensional real algebra. It is
  -- recorded separately because the real algebra structure of `K_w` is only a scoped instance.
  inferInstance

/-- **The infinite adelic points of an affine monoid or group of finite type over a number field
have finitely many connected components.** Only the finiteness of the set of infinite places is
used. -/
instance instFiniteConnectedComponentsInfinitePoints [Finite (InfinitePlace K)] :
    Finite (ConnectedComponents (InfinitePoints K H)) :=
  .of_equiv _ (connectedComponentsInfinitePointsEquiv K H).symm

/-- The product of the local points at the infinite places has finitely many connected
components. -/
instance instFiniteConnectedComponentsPiInfiniteLocalPoints [Finite (InfinitePlace K)] :
    Finite (ConnectedComponents (∀ w, InfiniteLocalPoints K H w)) :=
  .of_equiv _ ConnectedComponents.piEquiv.symm

end FiniteType

section HopfIdeal

open TauCeti.CommHopfAlgCat

universe u

/-- The infinite adelic points of the closed subgroup scheme cut out by a Hopf ideal `I` have
finitely many connected components. -/
instance instFiniteConnectedComponentsInfiniteQuotientPointsSubgroup [Finite (InfinitePlace K)]
    (H : _root_.CommHopfAlgCat.{u} K) [Algebra.FiniteType K H] (I : HopfIdeal K H) :
    Finite (ConnectedComponents
      (quotientPointsSubgroup H I (CommAlgCat.of K (InfiniteAdeleRing K)))) := by
  have : Algebra.FiniteType K (CommHopfAlgCat.quotient H I) :=
    .of_surjective (CommHopfAlgCat.mkQuotient H I).hom.toAlgHom
      (CommHopfAlgCat.mkQuotient_surjective H I)
  let e := quotientPointsSubgroupContinuousMulEquiv (InfiniteAdeleRing K) H I
  have : Finite (ConnectedComponents
      (WithConv (CommHopfAlgCat.quotient H I →ₐ[K] InfiniteAdeleRing K))) :=
    instFiniteConnectedComponentsInfinitePoints (H := CommHopfAlgCat.quotient H I)
  exact e.continuous.finite_connectedComponents_of_surjective e.surjective

end HopfIdeal

/-- An infinite point lies in the identity component `G(K_∞)⁰` exactly when its projection to
every `G(K_w)` lies in the identity component `G(K_w)⁰`. -/
theorem mem_connectedComponentOfOne_infinitePoints_iff [Semiring H] [HopfAlgebra K H]
    {x : InfinitePoints K H} :
    x ∈ Subgroup.connectedComponentOfOne (InfinitePoints K H) ↔
      ∀ w, infiniteLocalProjection K H w x ∈
        Subgroup.connectedComponentOfOne (InfiniteLocalPoints K H w) := by
  simp only [Subgroup.mem_connectedComponentOfOne_iff, ← ConnectedComponents.coe_eq_coe',
    ← (connectedComponentsInfinitePointsEquiv K H).apply_eq_iff_eq,
    connectedComponentsInfinitePointsEquiv_coe, funext_iff, map_one]

end TauCeti.AdelicPoints
