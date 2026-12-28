/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.FiniteLocallyFree.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.UniversalSubgroup

import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of the universal subgroup over the Hopf-ideal locus

Let `G` be a group scheme over a scheme `X` whose structure morphism is affine, `k` a natural
number and `f : Y ⟶ X` a morphism of schemes, and write `G' = G ×_X Y` for the base change of `G`.
Let `L` and `L'` be the closed subschemes of Hopf ideals of the relative Grassmannians of `G` and of
`G'` (`CategoryTheory.Over.grassmannianHopfIdealLocus`), and `φ : L' ⟶ L` the comparison
(`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom`), which exhibits `L'` as the base
change `Y ×_X L`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`). This file
proves that the universal subgroup over `L'` (`CategoryTheory.Over.grassmannianUniversalSubgroup`)
is the base change along `φ` of the universal subgroup over `L`, as closed subgroup schemes, so with
their group structures
(`CategoryTheory.Over.grassmannianUniversalSubgroup_pullback_eq_mapIso_baseChange`).

The two ambient group schemes, the base change `(G ×_X L) ×_L L'` of `G ×_X L` along `φ` and the
base change `G' ×_Y L'` of `G'`, are both base changes of `G` along the same morphism `L' ⟶ X`, and
are identified by `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusGrpIso`. The universal
family `Z'` over `L'` is the base change of the universal family `Z` over `L` along `φ`
(`CategoryTheory.Over.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap`), and the resulting
isomorphism `Z' ≅ Z ×_L L'` over `L'` is compatible with the inclusions into the ambient group
schemes. Since the inclusion of `Z ×_L L'` is a monomorphism and a homomorphism, this isomorphism
is a homomorphism of group schemes (`TauCeti.isMonHom_of_comp_mono`); this is
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyGrpIso`.

## Main definitions

* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusGrpIso G f k`: the identification of the
  base change of `G ×_X L` along `φ` with `G' ×_Y L'`, as group schemes over `L'`.
* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyGrpIso G f k`: the identification of
  the universal family over `L'` with the base change of the universal family over `L`, as group
  schemes over `L'`.

## Main results

* `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyGrpIso_hom_comp`: the identification
  of universal families is compatible with their inclusions into the ambient group schemes.
* `CategoryTheory.Over.grassmannianUniversalSubgroup_pullback_eq_mapIso_baseChange`: **base change
  of the universal subgroup**.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §6.5, for the parameter scheme
  of finite locally free subgroup schemes.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace CategoryTheory.Over

variable {X Y : Scheme.{u}} (G : Over X) [GrpObj G] [IsAffineHom G.hom] (f : Y ⟶ X) (k : ℕ)

/-- The base change along `φ : L' ⟶ L` of the ambient group scheme `G ×_X L` of the universal
subgroup over `L` is the ambient group scheme `G' ×_Y L'` of the universal subgroup over `L'`: both
are base changes of `G` along the same morphism `L' ⟶ X`. -/
noncomputable def pullbackGrassmannianHopfIdealLocusGrpIso :
    (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.obj
        (G.grassmannianHopfIdealLocusGrp k) ≅
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusGrp k :=
  (Over.mapGrpPullbackCompOfEq _
      (G.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus f k).w).app (Grp.mk G) ≪≫
    ((Over.mapGrpPullbackCompOfEq _ rfl).app (Grp.mk G)).symm

/-- The identification of ambient group schemes is compatible with the projections to `G`. -/
@[reassoc (attr := simp)]
theorem pullbackGrassmannianHopfIdealLocusGrpIso_hom_hom_hom_left_fst_fst :
    (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom.hom.hom.left ≫
        pullback.fst (pullback.snd G.hom f)
          ((((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase
              (pullback.snd G.hom f).pushforwardStructureAlgebra.X k) ≫
        pullback.fst G.hom f =
      pullback.fst (pullback.snd G.hom
          ((G.grassmannianHopfIdealLocus k).subschemeι ≫ Scheme.Modules.grassmannianToBase _ k))
          (G.pullbackGrassmannianHopfIdealLocusHom f k) ≫
        pullback.fst G.hom
          ((G.grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase _ k) := by
  have w := (G.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus f k).w
  -- `h` unfolds the definition of the composite isomorphism. Its factors are composed below
  -- rather than rewritten: the intermediate objects agree with those of the projection lemmas
  -- only up to unfolding `CategoryTheory.Functor.mapGrp`.
  have h : (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom.hom.hom.left =
      ((Over.mapGrpPullbackCompOfEq _ w).hom.app (Grp.mk G)).hom.hom.left ≫
        ((Over.mapGrpPullbackCompOfEq _ (rfl : _ ≫ f = _)).inv.app (Grp.mk G)).hom.hom.left :=
    (rfl)
  rw [h, Over.mapGrpPullbackCompOfEq_hom_app_hom_hom_eq_pullbackCompIsoOfEq_hom_app,
    Over.mapGrpPullbackCompOfEq_inv_app_hom_hom_eq_pullbackCompIsoOfEq_inv_app]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Over.pullbackCompIsoOfEq_inv_app_left_fst_fst _ G)).trans
      (Over.pullbackCompIsoOfEq_hom_app_left_fst w G))

/-- The universal family over `L'` is the base change of the universal family over `L` along `φ`,
as schemes over `L'`. -/
private noncomputable def familyIso :
    Over.mk (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k) ≅
      (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).obj
        (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)) :=
  Over.isoMk (G.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap f k).isoPullback
    (IsPullback.isoPullback_hom_snd _)

/-- The component in `G` of the comparison of the universal families with the ambient group
schemes. -/
private theorem familyIso_hom_left_comp_fst_fst :
    (familyIso G f k).hom.left ≫
        ((Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).map
          (G.grassmannianHopfIdealLocusFamilyToGrp k)).left ≫
        (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom.hom.hom.left ≫
        pullback.fst ((Over.pullback f).obj G).hom
          ((((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase _ k) ≫
        pullback.fst G.hom f =
      (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyToGrp k).left ≫
        pullback.fst ((Over.pullback f).obj G).hom
          ((((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
            Scheme.Modules.grassmannianToBase _ k) ≫
        pullback.fst G.hom f := by
  let φ := G.pullbackGrassmannianHopfIdealLocusHom f k
  let i := G.grassmannianHopfIdealLocusFamilyToGrp k
  -- each step is stated separately: the composites mix the slice objects of
  -- `CategoryTheory.Functor.mapGrp` with the underlying pullbacks, so the goal is not
  -- type-correct at implicit transparency and `rw` cannot reassociate it
  calc _ = (familyIso G f k).hom.left ≫ ((Over.pullback φ).map i).left ≫
        pullback.fst (G.grassmannianHopfIdealLocusGrp k).X.hom φ ≫ pullback.fst G.hom
          ((G.grassmannianHopfIdealLocus k).subschemeι ≫ Scheme.Modules.grassmannianToBase _ k) :=
        congrArg (_ ≫ _ ≫ ·)
          (G.pullbackGrassmannianHopfIdealLocusGrpIso_hom_hom_hom_left_fst_fst f k)
    _ = (G.isPullback_pullbackGrassmannianHopfIdealLocusFamilyMap f k).isoPullback.hom ≫
        pullback.fst (G.grassmannianHopfIdealLocusFamilyHom k) φ ≫ i.left ≫ pullback.fst G.hom
          ((G.grassmannianHopfIdealLocus k).subschemeι ≫ Scheme.Modules.grassmannianToBase _ k) :=
        congrArg (_ ≫ ·) ((Over.isPullback_pullback_map_left φ i).w_assoc _)
    _ = (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyι k ≫
          (((Over.pullback f).obj G).hom.grassmannianUniversalIdeal k).subschemeι ≫
          pullback.snd _ _) ≫ pullback.fst G.hom f := by
      rw [IsPullback.isoPullback_hom_fst_assoc, grassmannianHopfIdealLocusFamilyToGrp_left_fst,
        pullbackGrassmannianHopfIdealLocusFamilyMap_grassmannianHopfIdealLocusFamilyι_assoc,
        pullbackGrassmannianUniversalIdealMap_subschemeι_assoc, pullbackGrassmannianPullbackHom_snd]
      simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ _)
        (grassmannianHopfIdealLocusFamilyToGrp_left_fst _ k).symm).trans (Category.assoc _ _ _)

/-- A morphism to `(G ×_X Y) ×_Y L'`, followed by the projection to `Y`, factors through its
structure morphism to `L'`. -/
private theorem grp_left_fst_snd {T : Scheme.{u}}
    (c : T ⟶ (((Over.pullback f).obj G).grassmannianHopfIdealLocusGrp k).X.left) :
    (c ≫ pullback.fst ((Over.pullback f).obj G).hom
        ((((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k)) ≫ pullback.snd G.hom f =
      (c ≫ (((Over.pullback f).obj G).grassmannianHopfIdealLocusGrp k).X.hom) ≫
        (((Over.pullback f).obj G).grassmannianHopfIdealLocus k).subschemeι ≫
          Scheme.Modules.grassmannianToBase _ k :=
  (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) pullback.condition).trans
    (Category.assoc _ _ _).symm)

/-- The identification of the universal families is compatible with their inclusions into the
ambient group schemes. -/
private theorem familyIso_hom_comp :
    (familyIso G f k).hom ≫
        ((Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.map
          (Grp.homMk (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
            (G.grassmannianHopfIdealLocusFamilyToGrp k)) ≫
          (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom).hom.hom =
      ((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyToGrp k := by
  refine Over.OverMorphism.ext (pullback.hom_ext (pullback.hom_ext ?_ ?_)
    ((Over.w _).trans (Over.w _).symm))
  · exact (Category.assoc _ _ _).trans ((familyIso_hom_left_comp_fst_fst G f k).trans
      (Category.assoc _ _ _).symm)
  · exact (grp_left_fst_snd G f k _).trans ((congrArg (· ≫ _)
      ((Over.w _).trans (Over.w _).symm)).trans (grp_left_fst_snd G f k _).symm)

/-- The identification of the universal families is a homomorphism: its composite with the
inclusion of the base change of the universal family over `L`, a monomorphism and a homomorphism,
is the inclusion of the universal family over `L'`. -/
private instance : IsMonHom (familyIso G f k).hom := by
  let j := (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.map
    (Grp.homMk (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
      (G.grassmannianHopfIdealLocusFamilyToGrp k)) ≫
    (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom
  have hcomp : IsMonHom ((familyIso G f k).hom ≫ j.hom.hom) := by
    rw [familyIso_hom_comp]
    infer_instance
  have : IsClosedImmersion
      (Grp.homMk (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
        (G.grassmannianHopfIdealLocusFamilyToGrp k)).hom.hom.left := by
    rw [Grp.homMk_hom_hom]
    infer_instance
  have : IsClosedImmersion j.hom.hom.left :=
    TauCeti.ClosedSubgroupScheme.isClosedImmersion_comp_iso_hom _ _
  have hmono : Mono j.hom.hom := Over.mono_of_mono_left _
  -- the instances are passed explicitly: the source of `j.hom.hom` is the target of `familyIso`
  -- only up to unfolding `CategoryTheory.Functor.mapGrp`, which instance search does not do
  exact @TauCeti.isMonHom_of_comp_mono _ _ _ _ _ _ _ _ _ _ j.hom.hom hmono j.hom.isMonHom_hom hcomp

/-- The universal family over the Hopf-ideal locus `L'` of `G ×_X Y` is, as a group scheme over
`L'`, the base change along `L' ⟶ L` of the universal family over the Hopf-ideal locus `L` of
`G`. -/
noncomputable def pullbackGrassmannianHopfIdealLocusFamilyGrpIso :
    Grp.mk (Over.mk (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyHom k)) ≅
      (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.obj
        (Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k))) :=
  Grp.mkIso' (familyIso G f k)

/-- The identification of universal families followed by the projection to the universal family
over `L` is the comparison `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusFamilyMap`. -/
@[simp, reassoc]
theorem pullbackGrassmannianHopfIdealLocusFamilyGrpIso_hom_hom_hom_left_fst :
    (G.pullbackGrassmannianHopfIdealLocusFamilyGrpIso f k).hom.hom.hom.left ≫
        pullback.fst (G.grassmannianHopfIdealLocusFamilyHom k)
          (G.pullbackGrassmannianHopfIdealLocusHom f k) =
      G.pullbackGrassmannianHopfIdealLocusFamilyMap f k :=
  IsPullback.isoPullback_hom_fst _

/-- The identification of universal families is compatible with their inclusions into the
ambient group schemes. -/
@[reassoc]
theorem pullbackGrassmannianHopfIdealLocusFamilyGrpIso_hom_comp :
    (G.pullbackGrassmannianHopfIdealLocusFamilyGrpIso f k).hom ≫
        (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.map
          (Grp.homMk (A := Grp.mk (Over.mk (G.grassmannianHopfIdealLocusFamilyHom k)))
            (G.grassmannianHopfIdealLocusFamilyToGrp k)) ≫
        (G.pullbackGrassmannianHopfIdealLocusGrpIso f k).hom =
      Grp.homMk (((Over.pullback f).obj G).grassmannianHopfIdealLocusFamilyToGrp k) :=
  Grp.hom_ext _ _ (familyIso_hom_comp G f k)

/-- **Base change of the universal subgroup over the Hopf-ideal locus.** For a group scheme `G`
affine over `X` and a morphism `f : Y ⟶ X`, the universal subgroup over the Hopf-ideal locus `L'` of
`G ×_X Y` is the base change along `CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusHom :
L' ⟶ L` of the universal subgroup over the Hopf-ideal locus `L` of `G`, transported to the ambient
group scheme `(G ×_X Y) ×_Y L'` by
`CategoryTheory.Over.pullbackGrassmannianHopfIdealLocusGrpIso`. -/
theorem grassmannianUniversalSubgroup_pullback_eq_mapIso_baseChange :
    ((Over.pullback f).obj G).grassmannianUniversalSubgroup k =
      TauCeti.ClosedSubgroupScheme.mapIso (G.pullbackGrassmannianHopfIdealLocusGrpIso f k)
        ((G.grassmannianUniversalSubgroup k).baseChange
          (G.pullbackGrassmannianHopfIdealLocusHom f k)) := by
  refine Subtype.ext ((Subobject.mk_arrow _).symm.trans ?_)
  rw [TauCeti.ClosedSubgroupScheme.coe_mapIso, TauCeti.ClosedSubgroupScheme.baseChange_def,
    TauCeti.ClosedSubgroupScheme.coe_mk, Subobject.map_mk]
  refine Subobject.mk_eq_mk_of_comm _ _
    (((Over.pullback f).obj G).grassmannianUniversalSubgroupIso k ≪≫
      G.pullbackGrassmannianHopfIdealLocusFamilyGrpIso f k ≪≫
      (Over.pullback (G.pullbackGrassmannianHopfIdealLocusHom f k)).mapGrp.mapIso
        (G.grassmannianUniversalSubgroupIso k).symm) ?_
  rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, ← Functor.map_comp_assoc, grassmannianUniversalSubgroupIso_inv_arrow,
    pullbackGrassmannianHopfIdealLocusFamilyGrpIso_hom_comp,
    ← grassmannianUniversalSubgroupIso_inv_arrow, Iso.hom_inv_id_assoc]

end CategoryTheory.Over
