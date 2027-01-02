/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Filtration.Reconstruction
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Limit
import TauCeti.Algebra.Category.Grp.Ulift

/-!
# Representability of the split filtered tensor automorphism groups

A cocharacter of a flat affine group over a Noetherian ring supplies a splitting. The tensor
automorphisms preserving the filtration, preserving the grading, and acting trivially on the
graded pieces are represented by the coordinate rings of the dynamic parabolic, Levi and
unipotent subgroup respectively. Over a field all three are flat. If the ambient group is smooth,
`Dynamic.Smooth` gives smoothness of all three subgroups.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*,
  arXiv:1111.1981v4, Theorem 3.11 for the graded group, Theorem 4.39(i)–(ii) for flatness
  and conditional smoothness of the filtered group and kernel.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter TauCeti.Tannaka

namespace BialgHom

universe u

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] (l : H →ₐc[k] LaurentPolynomial k)

/-- The dynamic parabolic represents tensor automorphisms of the split filtered functor. -/
noncomputable def filteredTensorAutPointsIso :
    HopfAlgebra.pointsFunctor (R := k)
        (H := CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l)) ⋙
      GrpCat.uliftFunctor.{u + 1, u} ≅ filteredTensorAutFunctor l :=
  Functor.isoWhiskerRight (parabolicPointsIso l) _ ≪≫
    parabolicFunctorIsoFilteredTensorAutFunctor l

/-- The dynamic Levi represents tensor automorphisms of the split graded functor. -/
noncomputable def gradedTensorAutPointsIso :
    HopfAlgebra.pointsFunctor (R := k)
        (H := CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal l)) ⋙
      GrpCat.uliftFunctor.{u + 1, u} ≅ gradedTensorAutFunctor l :=
  Functor.isoWhiskerRight (leviPointsIso l) _ ≪≫ leviFunctorIsoGradedTensorAutFunctor l

/-- The dynamic unipotent subgroup represents tensor automorphisms acting trivially on
every consecutive quotient. -/
noncomputable def trivialOnGradedTensorAutPointsIso :
    HopfAlgebra.pointsFunctor (R := k)
        (H := CommHopfAlgCat.quotient (.of k H) l.unipotentDefiningHopfIdeal) ⋙
      GrpCat.uliftFunctor.{u + 1, u} ≅ trivialOnGradedTensorAutFunctor l :=
  Functor.isoWhiskerRight l.unipotentPointsIso _ ≪≫
    unipotentFunctorIsoTrivialOnGradedTensorAutFunctor l

/-- On points the filtered representation is reconstruction of the ambient parabolic point. -/
@[simp↓]
theorem filteredTensorAutPointsIso_hom_app_apply (A : CommAlgCat.{u} k)
    (g : ULift.{u + 1} (HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.quotient (.of k H) (parabolicDefiningHopfIdeal l)) A)) :
    (filteredTensorAutPointsIso l).hom.app A g =
      parabolicEquivFilteredTensorAut l A ((parabolicPointsIso l).hom.app A g.down) := by
  rw [filteredTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app_apply
    (fun φ ↦ parabolic_le_comap φ.hom) (fun φ ↦ l.filteredTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A) (parabolicPointsIso l) A g

/-- The inverse recovers the represented parabolic point. -/
@[simp↓]
theorem filteredTensorAutPointsIso_inv_app_apply (A : CommAlgCat.{u} k)
    (η : l.filteredTensorAut A) :
    ((l.filteredTensorAutPointsIso).inv.app A η).down =
      (parabolicPointsIso l).inv.app A ((l.parabolicEquivFilteredTensorAut A).symm η) := by
  rw [filteredTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app_apply
    (fun φ ↦ parabolic_le_comap φ.hom) (fun φ ↦ l.filteredTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_filteredTensorAut_of_flat A) (parabolicPointsIso l) A η

/-- On points the graded representation is reconstruction of the ambient Levi point. -/
@[simp↓]
theorem gradedTensorAutPointsIso_hom_app_apply (A : CommAlgCat.{u} k)
    (g : ULift.{u + 1} (HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.quotient (.of k H) (leviDefiningHopfIdeal l)) A)) :
    (gradedTensorAutPointsIso l).hom.app A g =
      leviEquivGradedTensorAut l A ((leviPointsIso l).hom.app A g.down) := by
  rw [gradedTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app_apply
    (fun φ ↦ levi_le_comap φ.hom) (fun φ ↦ l.gradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A) (leviPointsIso l) A g

/-- The inverse recovers the represented Levi point. -/
@[simp↓]
theorem gradedTensorAutPointsIso_inv_app_apply (A : CommAlgCat.{u} k)
    (η : l.gradedTensorAut A) :
    ((l.gradedTensorAutPointsIso).inv.app A η).down =
      (leviPointsIso l).inv.app A ((l.leviEquivGradedTensorAut A).symm η) := by
  rw [gradedTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app_apply
    (fun φ ↦ levi_le_comap φ.hom) (fun φ ↦ l.gradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_gradedTensorAut_of_flat A) (leviPointsIso l) A η

/-- On points the kernel representation is reconstruction of the ambient unipotent point. -/
@[simp↓]
theorem trivialOnGradedTensorAutPointsIso_hom_app_apply (A : CommAlgCat.{u} k)
    (g : ULift.{u + 1} (HopfAlgebra.points (R := k)
      (H := CommHopfAlgCat.quotient (.of k H) l.unipotentDefiningHopfIdeal) A)) :
    (trivialOnGradedTensorAutPointsIso l).hom.app A g =
      unipotentEquivTrivialOnGradedTensorAut l A (l.unipotentPointsIso.hom.app A g.down) := by
  rw [trivialOnGradedTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app_apply
    (fun φ ↦ unipotent_le_comap φ.hom) (fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A)
    l.unipotentPointsIso A g

/-- The inverse recovers the represented unipotent point. -/
@[simp↓]
theorem trivialOnGradedTensorAutPointsIso_inv_app_apply (A : CommAlgCat.{u} k)
    (η : l.trivialOnGradedTensorAut A) :
    ((l.trivialOnGradedTensorAutPointsIso).inv.app A η).down =
      l.unipotentPointsIso.inv.app A ((l.unipotentEquivTrivialOnGradedTensorAut A).symm η) := by
  rw [trivialOnGradedTensorAutPointsIso]
  exact isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app_apply
    (fun φ ↦ unipotent_le_comap φ.hom) (fun φ ↦ l.trivialOnGradedTensorAut_le_comap φ.hom)
    (fun A ↦ l.comap_fgPointTensorIsoHom_trivialOnGradedTensorAut_of_flat A)
    l.unipotentPointsIso A η

/-- The dynamic Levi projection represents the associated graded action. -/
@[simp↓, reassoc (attr := simp↓)]
theorem filteredTensorAutPointsIso_hom_comp_filteredToGradedTensorAutNatTrans :
    l.filteredTensorAutPointsIso.hom ≫ l.filteredToGradedTensorAutNatTrans =
      Functor.whiskerRight (CommHopfAlgCat.Hom.mapPointsFunctor l.parabolicLimitToLeviCoordinateMap)
        GrpCat.uliftFunctor.{u + 1, u} ≫ l.gradedTensorAutPointsIso.hom := by
  refine NatTrans.ext (funext fun A ↦ GrpCat.ext fun g ↦ ?_)
  simp only [NatTrans.comp_app_apply, filteredToGradedTensorAutNatTrans_app,
    Functor.whiskerRight_app]
  -- `erw` identifies the values of the functors with the bundled subgroups and the universe lift.
  erw [GrpCat.uliftFunctor_map_apply, GrpCat.ofHom_apply]
  erw [filteredTensorAutPointsIso_hom_app_apply, gradedTensorAutPointsIso_hom_app_apply,
    filteredToGradedTensorAut_parabolicEquivFilteredTensorAut]
  apply congrArg (l.leviEquivGradedTensorAut A)
  apply Subtype.ext
  refine (coe_limitToLevi_apply A l _).trans ?_
  exact (l.quotientPointsHom_parabolicLimitToLeviCoordinateMap A g.down).symm.trans
    (coe_leviPointsIso_hom_app_apply l A _).symm

end BialgHom
