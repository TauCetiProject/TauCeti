/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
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

## Main declarations

* `TauCeti.GeneralLinear.isHomeomorph_hopfIdealPointsSubgroupMulEquiv`: the intrinsic point
  topology agrees with that induced from the matrix group.
* `TauCeti.GeneralLinear.hopfIdealPointsSubgroupContinuousMulEquiv`: the resulting topological
  group isomorphism.
* `TauCeti.GeneralLinear.hopfIdealPointsCongr`: comparison of the matrix points of two
  isomorphic quotient coordinate algebras.
* `TauCeti.GeneralLinear.instFiniteConnectedComponentsHopfIdealPointsSubgroup`: component
  finiteness transfers from the quotient point space to the matrix subgroup.
* `TauCeti.GeneralLinear.isClosed_hopfIdealPointsSubgroup`: over a T1 topological ring, the
  points of a closed subgroup scheme of `GL_n` form a closed subgroup of `GL (Fin n) R`.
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

/-- The quotient's points with their evaluation topology are isomorphic as a topological group
to the matrix subgroup cut out by the Hopf ideal. -/
noncomputable def hopfIdealPointsSubgroupContinuousMulEquiv
    (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    HopfAlgebra.points (R := k) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) I)
      (CommAlgCat.of k R) ≃ₜ* hopfIdealPointsSubgroup n I R := by
  have h := isHomeomorph_hopfIdealPointsSubgroupMulEquiv (R := R) n I
  exact (hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of k R)).toContinuousMulEquiv
    (fun _ ↦ (h.isOpenMap.isQuotientMap h.continuous h.surjective).isCoinducing.isOpen_preimage)

/-- Forgetting continuity recovers the matrix realization of quotient points. -/
@[simp]
theorem toMulEquiv_hopfIdealPointsSubgroupContinuousMulEquiv
    (I : HopfIdeal k (coordinateHopfAlgebra k n)) :
    (hopfIdealPointsSubgroupContinuousMulEquiv (R := R) n I : _ ≃* _) =
      hopfIdealPointsSubgroupMulEquiv n I (CommAlgCat.of k R) :=
  (rfl)

section Congr

variable {n} {m : ℕ} {I : HopfIdeal k (coordinateHopfAlgebra k m)}
  {J : HopfIdeal k (coordinateHopfAlgebra k n)}
  (e : CommHopfAlgCat.quotient (coordinateHopfAlgebra k n) J ≃ₐc[k]
    CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I)

/-- A coordinate bialgebra isomorphism induces a topological group isomorphism between the
matrix point subgroups, going in the opposite direction. -/
noncomputable def hopfIdealPointsCongr :
    hopfIdealPointsSubgroup m I R ≃ₜ* hopfIdealPointsSubgroup n J R :=
  ((hopfIdealPointsSubgroupContinuousMulEquiv m I).symm.trans
    (e.mapDomainContinuousMulEquiv (R := R))).trans
      (hopfIdealPointsSubgroupContinuousMulEquiv n J)

/-- In intrinsic point coordinates, the comparison sends a point to its precomposition with
the given bialgebra isomorphism. -/
@[simp]
theorem hopfIdealPointsCongr_apply_point
    (x : HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra k m) I) (CommAlgCat.of k R)) :
    hopfIdealPointsCongr e (hopfIdealPointsSubgroupContinuousMulEquiv (R := R) m I x) =
      hopfIdealPointsSubgroupContinuousMulEquiv (R := R) n J (e.toBialgHom.mapDomain x) := by
  simp [hopfIdealPointsCongr]

/-- Inverting the point comparison corresponds to inverting the coordinate isomorphism. -/
@[simp]
theorem hopfIdealPointsCongr_symm :
    (hopfIdealPointsCongr (R := R) e).symm = hopfIdealPointsCongr e.symm := by
  ext x
  simp only [hopfIdealPointsCongr, ContinuousMulEquiv.symm_trans_apply,
    BialgEquiv.mapDomainContinuousMulEquiv_symm, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.symm_symm]

end Congr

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

end TauCeti.GeneralLinear
