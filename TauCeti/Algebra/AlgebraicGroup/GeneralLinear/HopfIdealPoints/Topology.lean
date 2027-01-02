/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Presentation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.FixedPoints
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
import TauCeti.Topology.ConnectedComponents

/-!
# The point topology of a closed subgroup scheme of `GL_n`

Let `I` be a Hopf ideal of the coordinate Hopf algebra of `GL_n` over `k`, cutting out a closed
subgroup scheme. Over a T1 topological ring `R`, its points
`TauCeti.GeneralLinear.hopfIdealPointsSubgroup n I R` form a closed subgroup of
`GL (Fin n) R`. The homeomorphism `TauCeti.GeneralLinear.pointsContinuousMulEquiv` carries the
points vanishing on `I` onto this matrix subgroup. The vanishing locus is closed in the point
topology (`TauCeti.PointTopology.isClosed_quotientPointsSubgroup`).

The identification of the points of the quotient coordinate ring with this matrix subgroup is a
homeomorphism for the subspace topology and transfers finiteness of connected components.
For real points, importing `TauCeti.Topology.Algebra.PointTopology.RealComponents` supplies
finiteness on the quotient coordinate algebra, which is of finite type. This gives the component
assertion of Platonov, Rapinchuk and Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
second edition, Theorem 3.12.

A continuous homomorphism `f : B → A` of topological rings induces a continuous map from the points
over `B` to the points over `A`. Its image is open if `f` is an open embedding, and compact if `B`
is compact Hausdorff.

## Main declarations

* `TauCeti.GeneralLinear.isHomeomorph_hopfIdealPointsSubgroupMulEquiv`: the intrinsic point
  topology agrees with that induced from the matrix group.
* `TauCeti.GeneralLinear.instFiniteConnectedComponentsHopfIdealPointsSubgroup`: component
  finiteness transfers from the quotient point space to the matrix subgroup.
* `TauCeti.GeneralLinear.isClosed_hopfIdealPointsSubgroup`: over a T1 topological ring, the
  points of a closed subgroup scheme of `GL_n` form a closed subgroup of `GL (Fin n) R`.
* `TauCeti.GeneralLinear.IntegralPointsPresentation.continuous_map`: the map on points induced by a
  continuous homomorphism of rings is continuous.
* `TauCeti.GeneralLinear.IntegralPointsPresentation.isOpen_range_map`,
  `TauCeti.GeneralLinear.IntegralPointsPresentation.isCompact_range_map`: the image of the points
  over one ring in the points over another is open, respectively compact.
-/

public section

namespace TauCeti.GeneralLinear

variable {k : Type*} [CommRing k] (n : ℕ) {R : Type*} [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R]

open Topology PointTopology in
/-- Evaluating a point of a quotient of the coordinate Hopf algebra of `GLₙ` gives a
homeomorphism onto the corresponding matrix subgroup, with its subspace topology. -/
theorem isHomeomorph_hopfIdealPointsSubgroupMulEquiv
    (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    IsHomeomorph (hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of k R)) := by
  let H := coordinateHopfAlgebra k n
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨?_, MulEquiv.surjective _⟩
  rw [← IsEmbedding.subtypeVal.of_comp_iff]
  have heq : Subtype.val ∘ hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of k R) =
      pointsContinuousMulEquiv n ∘ CommHopfAlgCat.quotientPointsHom H I (CommAlgCat.of k R) := by
    funext x
    simpa only [Function.comp_apply, pointsContinuousMulEquiv_apply] using
      coe_hopfIdealPointsSubgroupMulEquiv_apply n I (CommAlgCat.of k R) x
  rw [heq]
  exact (pointsContinuousMulEquiv (k := k) n).isEmbedding.comp (isEmbedding_quotientPointsHom R H I)

/-- The matrix subgroup has finitely many connected components whenever the points of the
quotient coordinate algebra do. -/
instance instFiniteConnectedComponentsHopfIdealPointsSubgroup
    (I : HopfIdeal k (coordinateHopfAlgebra k n))
    [Finite (ConnectedComponents (WithConv (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I
      →ₐ[k] R)))] : Finite (ConnectedComponents (hopfIdealPointsSubgroup n I R)) := by
  have h := isHomeomorph_hopfIdealPointsSubgroupMulEquiv (R := R) n I
  exact h.continuous.finite_connectedComponents_of_surjective h.surjective

/-- **The points of a closed subgroup scheme of `GL_n` form a closed subgroup.** Over a T1
topological ring `R`, the invertible matrices cut out by a Hopf ideal `I` of the coordinate Hopf
algebra are a closed subset of `GL (Fin n) R`: they are the image under the homeomorphism
`pointsContinuousMulEquiv` of the points vanishing on `I`, an intersection of zero sets of
continuous evaluations. -/
theorem isClosed_hopfIdealPointsSubgroup [T1Space R] (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    IsClosed (hopfIdealPointsSubgroup n I R : Set (Matrix.GeneralLinearGroup (Fin n) R)) := by
  -- The definition of `hopfIdealPointsSubgroup` is not exposed outside its module, so the
  -- subgroup is identified with the preimage through its membership lemma.
  have h : (hopfIdealPointsSubgroup n I R : Set (Matrix.GeneralLinearGroup (Fin n) R)) =
      (pointsContinuousMulEquiv (k := k) n).symm ⁻¹'
        (CommHopfAlgCat.quotientPointsSubgroup _ I (CommAlgCat.of k R)) := by
    ext g
    rw [Set.mem_preimage, pointsContinuousMulEquiv_symm_apply, SetLike.mem_coe, SetLike.mem_coe,
      mem_hopfIdealPointsSubgroup_iff, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  rw [h]
  exact (PointTopology.isClosed_quotientPointsSubgroup R _ I).preimage
    (pointsContinuousMulEquiv (k := k) n).symm.continuous

namespace IntegralPointsPresentation

variable {n} {I : HopfIdeal ℤ (coordinateHopfAlgebra ℤ n)} {A B : Type*} [CommRing A] [CommRing B]
  [TopologicalSpace A] [TopologicalSpace B]
  (P : IntegralPointsPresentation n I A) (Q : IntegralPointsPresentation n I B)

open PointTopology in
/-- The representing equivalence is a homeomorphism from the points of the quotient coordinate
algebra, with the point topology, onto the matrix subgroup, with the subspace topology. -/
theorem isHomeomorph_mulEquiv [IsTopologicalRing A] :
    IsHomeomorph (P.mulEquiv (A := CommAlgCat.of ℤ A)) := by
  obtain ⟨_, rfl⟩ := P
  have h : ⇑(mulEquiv (A := CommAlgCat.of ℤ A) ⟨hopfIdealPointsSubgroup n I A, rfl⟩) =
      hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of ℤ A) :=
    funext fun q ↦ Subtype.ext <| (coe_mulEquiv_apply _ q).trans
      (coe_hopfIdealPointsSubgroupMulEquiv_apply n I _ q).symm
  rw [h]
  exact isHomeomorph_hopfIdealPointsSubgroupMulEquiv n I

/-- Along a continuous homomorphism `f : B → A` of topological rings, the map from the points over
`B` to the points over `A` is continuous. -/
@[fun_prop]
theorem continuous_map {f : B →+* A} (hf : Continuous f) : Continuous (Q.map P f) :=
  Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    (hf.generalLinearGroup_map.comp continuous_subtypeVal).congr fun g ↦ (Q.coe_map P f g).symm

/-- Along an open embedding `f : B → A` of topological rings, the points over `B` have open image
in the points over `A`. -/
theorem isOpen_range_map {f : B →+* A} (hf : Topology.IsOpenEmbedding f) :
    IsOpen ((Q.map P f).range : Set P.val) := by
  have h : ((Q.map P f).range : Set P.val) =
      Subtype.val ⁻¹' Set.range (Matrix.GeneralLinearGroup.map (n := Fin n) f) :=
    Set.ext fun _ ↦ P.mem_range_map_iff Q hf.injective
  rw [h]
  exact hf.generalLinearGroup_map.isOpen_range.preimage continuous_subtypeVal

/-- Along a continuous homomorphism `f : B → A` from a compact Hausdorff ring, the points over `B`
have compact image in the points over `A`. -/
theorem isCompact_range_map [IsTopologicalRing B] [CompactSpace B] [T2Space B] {f : B →+* A}
    (hf : Continuous f) : IsCompact ((Q.map P f).range : Set P.val) := by
  have hQ : IsClosed (Q.val : Set (Matrix.GeneralLinearGroup (Fin n) B)) := by
    rw [Q.property]
    exact isClosed_hopfIdealPointsSubgroup n I
  have : CompactSpace Q.val := isCompact_iff_compactSpace.1 hQ.isCompact
  rw [MonoidHom.coe_range]
  exact isCompact_range (P.continuous_map Q hf)

end IntegralPointsPresentation

end TauCeti.GeneralLinear
