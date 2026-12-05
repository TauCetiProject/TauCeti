/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Borel

/-!
# The upper triangular Borel subgroup of `ker(det) ⊆ O(q_l)`

Let `R` be a commutative ring in which `2` is invertible and `q_l` the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`). The isomorphism `SO_l^J ≅ ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSplitForm`) is conjugation by the
diagonal matrix `δ` inside `GL_l`, and conjugation by a diagonal matrix preserves upper
triangularity. So it carries the upper triangular Borel subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`) to the subgroup of
upper triangular matrices of `ker(det) ⊆ O(q_l)`, which is therefore a Borel subgroup. For odd `l`,
`ker(det) ⊆ O(q_l)` is the special orthogonal group scheme `SO(q_l)` of the split form.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `splitFormBorelHopfIdeal`: the Hopf ideal of `ker(det) ⊆ O(q_l)` cutting out the image of the
  upper triangular subgroup of `SO_l^J`.
* `mem_quotientPointsSubgroup_splitFormBorelHopfIdeal_iff`: a point of `ker(det) ⊆ O(q_l)` lies in
  it exactly when its matrix is upper triangular.
* `isBorelOver_splitFormBorelHopfIdeal`: it is a Borel subgroup of `ker(det) ⊆ O(q_l)` over every
  commutative ring in which `2` is invertible.
* `isBorel_splitFormBorelHopfIdeal`: the same over fields of characteristic not two.
-/

public section

open CategoryTheory Matrix
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u v

section Ring

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ)

/-- **The upper triangular Borel subgroup of `ker(det) ⊆ O(q_l)`.** When `2` is invertible, the
Hopf ideal of `ker(det) ⊆ O(q_l)` obtained by pulling the upper triangular Hopf ideal of
`O(SO_l^J)` back along the inverse of the isomorphism `O(SO_l^J) ≅ O(ker(det) ⊆ O(q_l))`. -/
noncomputable def splitFormBorelHopfIdeal :
    HopfIdeal R (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l)) :=
  (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
    (coordinateHopfAlgebraIsoSplitForm R l).inv.hom
    (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSplitForm R l).inv).2

/-- The upper triangular Borel subgroup of `ker(det) ⊆ O(q_l)` is the pullback of the upper
triangular subgroup of `SO_l^J` along the inverse of the split-form isomorphism. -/
theorem splitFormBorelHopfIdeal_def :
    splitFormBorelHopfIdeal R l =
      (UpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
        (coordinateHopfAlgebraIsoSplitForm R l).inv.hom
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSplitForm R l).inv).2 :=
  (rfl)

/-- Pulling the Borel subgroup of `ker(det) ⊆ O(q_l)` back along the split-form isomorphism
recovers the upper triangular subgroup of `SO_l^J`. -/
@[simp]
theorem comapOfSurjective_splitFormBorelHopfIdeal :
    (splitFormBorelHopfIdeal R l).comapOfSurjective
        (coordinateHopfAlgebraIsoSplitForm R l).hom.hom
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSplitForm R l).hom).2 =
      UpperTriangular.orthogonalHopfIdeal R l :=
  CommHopfAlgCat.comapOfSurjective_inv_hom _ _

/-- Conjugation by an invertible diagonal matrix preserves upper triangularity. -/
private theorem diag_conj_mem_upperTriangularGroup_iff {A : Type*} [CommRing A]
    {d g : GL (Fin l) A} (hd : d ∈ upperTriangularGroup (Fin l) A) :
    d * g * d⁻¹ ∈ upperTriangularGroup (Fin l) A ↔ g ∈ upperTriangularGroup (Fin l) A := by
  rw [Subgroup.mul_mem_cancel_right _ (inv_mem hd), Subgroup.mul_mem_cancel_left _ hd]

/-- **The Borel subgroup of `ker(det) ⊆ O(q_l)` on points**: a point lies in it exactly when its
matrix is upper triangular. -/
theorem mem_quotientPointsSubgroup_splitFormBorelHopfIdeal_iff (A : Type v) [CommRing A]
    [Algebra R A]
    (f : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
      (CommAlgCat.of R A)) :
    f ∈ CommHopfAlgCat.quotientPointsSubgroup
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
        (splitFormBorelHopfIdeal R l) (CommAlgCat.of R A) ↔
      (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A f : GL (Fin l) A) ∈
        upperTriangularGroup (Fin l) A := by
  set e := coordinateHopfAlgebraIsoSplitForm R l
  -- Every point of `ker(det) ⊆ O(q_l)` is the image of a point of `SO_l^J`.
  obtain ⟨g, rfl⟩ : ∃ g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l)
      (CommAlgCat.of R A),
      (CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g = f :=
    (CommHopfAlgCat.mapPointsFunctor_app_bijective_of_isIso e.inv (CommAlgCat.of R A)).2 f
  refine (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff e.inv.hom _ _ _
    g).trans ?_
  have h := pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraIsoSplitForm_hom R l A
    ((CommHopfAlgCat.Hom.mapPointsFunctor e.inv).app (CommAlgCat.of R A) g)
  rw [← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, e.hom_inv_id,
    CommHopfAlgCat.Hom.mapPointsFunctor_id, NatTrans.id_app] at h
  rw [UpperTriangular.mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff,
    show (pointsMulEquiv R l (A := A) g : GL (Fin l) A) = _ from h,
    diag_conj_mem_upperTriangularGroup_iff]
  -- `δ⁻¹` is diagonal, hence upper triangular.
  rw [map_inv]
  refine inv_mem (UpperTriangularGroup.mem_iff.mpr fun i j hji ↦ ?_)
  simp [coe_splitDelta, Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from hji))]

/-- **`ker(det) ⊆ O(q_l)` has a Borel subgroup over every commutative ring in which `2` is
invertible**: the image of the upper triangular subgroup of `SO_l^J` under the split-form
isomorphism. For odd `l` this is a Borel subgroup of `SO(q_l)`. -/
theorem isBorelOver_splitFormBorelHopfIdeal :
    HopfIdeal.IsBorelOver R (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
      (splitFormBorelHopfIdeal R l) :=
  (UpperTriangular.isBorelOver_orthogonalHopfIdeal R l).comapOfIso
    (coordinateHopfAlgebraIsoSplitForm R l).symm

end Ring

variable (k : Type u) [Field k] [Invertible (2 : k)] (l : ℕ) in
/-- **`ker(det) ⊆ O(q_l)` has a Borel subgroup over every field of characteristic not two**: the
image of the upper triangular subgroup of `SO_l^J`. -/
theorem isBorel_splitFormBorelHopfIdeal :
    HopfIdeal.IsBorel k (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra k l (splitForm k l))
      (splitFormBorelHopfIdeal k l) :=
  (isBorelOver_splitFormBorelHopfIdeal k l).isBorel

end TauCeti.AntidiagonalSpecialOrthogonal
