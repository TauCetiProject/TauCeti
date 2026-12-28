/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Basic

/-!
# Comparison of the upper triangular subgroups of `SO_l^J` and `ker(det) ⊆ O(q_l)`

Let `R` be a commutative ring in which `2` is invertible and `q_l` the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`). The isomorphism `SO_l^J ≅ ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.coordinateHopfAlgebraIsoSplitForm`) is conjugation by the
diagonal matrix `δ` inside `GL_l`, and conjugation by a diagonal matrix preserves upper
triangularity. So it carries the upper triangular subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular.orthogonalHopfIdeal`) to that of
`ker(det) ⊆ O(q_l)`
(`TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular.orthogonalHopfIdeal`), which is
defined, and is a Borel subgroup, with no assumption on `2`.

## Main declarations

* `TauCeti.AntidiagonalSpecialOrthogonal.comapOfSurjective_orthogonalHopfIdeal_splitForm`: the
  split-form isomorphism identifies the two upper triangular subgroups.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u

variable (R : Type u) [CommRing R] [Invertible (2 : R)] (l : ℕ)

/-- **The split-form isomorphism identifies the upper triangular subgroups**: pulling the upper
triangular subgroup of `ker(det) ⊆ O(q_l)` back along `O(SO_l^J) ≅ O(ker(det) ⊆ O(q_l))` gives the
upper triangular subgroup of `SO_l^J`. -/
@[simp]
theorem comapOfSurjective_orthogonalHopfIdeal_splitForm :
    (SplitFormUpperTriangular.orthogonalHopfIdeal R l).comapOfSurjective
        (coordinateHopfAlgebraIsoSplitForm R l).hom.hom
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraIsoSplitForm R l).hom).2 =
      UpperTriangular.orthogonalHopfIdeal R l := by
  set e := coordinateHopfAlgebraIsoSplitForm R l
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext g
  -- Every point of `SO_l^J` is the image of a point of `ker(det) ⊆ O(q_l)`.
  obtain ⟨f, rfl⟩ := (CommHopfAlgCat.mapPointsFunctor_app_bijective_of_isIso e.hom A).2 g
  -- `δ⁻¹` is diagonal, hence upper triangular, so conjugating by it preserves upper triangularity.
  have hd : GeneralLinearGroup.map (algebraMap R A) (splitDelta R l)⁻¹ ∈
      upperTriangularGroup (Fin l) A := by
    rw [map_inv, ← UpperTriangularGroup.coe_map _ ⟨_, splitDelta_mem_upperTriangularGroup R l⟩]
    exact inv_mem (Subtype.prop _)
  refine (BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff e.hom.hom _ _ _
    f).trans ?_
  refine (SplitFormUpperTriangular.mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff R l f).trans
    (Iff.trans ?_ (UpperTriangular.mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff R l _).symm)
  have h := pointsMulEquiv_mapPointsFunctor_coordinateHopfAlgebraIsoSplitForm_hom R l A f
  exact ((Subgroup.mul_mem_cancel_right _ (inv_mem hd)).trans
    (Subgroup.mul_mem_cancel_left _ hd)).symm.trans
      (iff_of_eq (congrArg (· ∈ upperTriangularGroup (Fin l) A) h.symm))

end TauCeti.AntidiagonalSpecialOrthogonal
