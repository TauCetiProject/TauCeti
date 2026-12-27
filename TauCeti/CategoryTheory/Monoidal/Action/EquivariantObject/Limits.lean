/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Creates
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Basic

/-!
# Limits and colimits of equivariant objects

The functor `TauCeti.EquivariantObject.forget H C` that forgets the equivariant structure creates
the limits and the colimits that the action functors preserve. Indeed, if every action functor
preserves the limit of the underlying diagram `K`, then the point `L` of a limit cone of `K` has
isomorphisms `h ⊙ₗ L ≅ L`, because `h ⊙ₗ L` is a limit of the twisted diagram, which is
isomorphic to `K`. The case of colimits is dual.

For an action of a group all action functors are equivalences, so the hypothesis always holds:
the category of equivariant objects has all limits and colimits that `C` has, and the forgetful
functor preserves them.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), §2.7 and §4.15, for equivariant objects of a group action.
-/

public section

namespace TauCeti.EquivariantObject

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalLeftAction (Discrete H) C]
  {J : Type*} [Category* J] (F : J ⥤ EquivariantObject H C)

/-- The equivariant structures of the objects of a diagram of equivariant objects, as a natural
isomorphism from the twisted underlying diagram to the underlying diagram. -/
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
@[expose, simps!]
def diagramIso (c : Discrete H) :
    (F ⋙ forget H C) ⋙ actionLeft C c ≅ F ⋙ forget H C :=
  NatIso.ofComponents (fun j ↦ (F.obj j).iso c) (fun f ↦ (F.map f).comm c)

section Limit

variable [∀ c : Discrete H, PreservesLimit (F ⋙ forget H C) (actionLeft C c)]
  {s : Cone (F ⋙ forget H C)} (hs : IsLimit s)

/-- The isomorphism `c ⊙ₗ s.pt ≅ s.pt` for a limit cone `s` of the underlying diagram. -/
noncomputable def limitIso (c : Discrete H) : c ⊙ₗ s.pt ≅ s.pt :=
  (isLimitOfPreserves (actionLeft C c) hs).conePointsIsoOfNatIso hs (diagramIso F c)

/-- The projections of the limit commute with the equivariant structures. -/
@[reassoc]
lemma limitIso_hom_π (c : Discrete H) (j : J) :
    (limitIso F hs c).hom ≫ s.π.app j = c ⊴ₗ s.π.app j ≫ ((F.obj j).iso c).hom :=
  IsLimit.conePointsIsoOfNatIso_hom_comp _ _ _ _

/-- The point of a limit cone of the underlying diagram, as an equivariant object. -/
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
@[expose, simps]
noncomputable def limitObj : EquivariantObject H C where
  obj := s.pt
  iso := limitIso F hs
  iso_tensor c c' := hs.hom_ext fun j ↦ by
    let π : s.pt ⟶ (F.obj j).obj := s.π.app j
    have h (d : Discrete H) : (limitIso F hs d).hom ≫ π = d ⊴ₗ π ≫ ((F.obj j).iso d).hom :=
      limitIso_hom_π F hs d j
    have key : (limitIso F hs (c ⊗ c')).hom ≫ π =
        ((αₗ c c' s.pt).hom ≫ c ⊴ₗ (limitIso F hs c').hom ≫ (limitIso F hs c).hom) ≫ π := by
      rw [h, Category.assoc, Category.assoc, h, ← actionHomRight_comp_assoc, h,
        actionHomRight_comp_assoc, (F.obj j).iso_tensor, tensor_actionHomRight_assoc,
        Iso.inv_hom_id_assoc]
    exact key

/-- The cone of equivariant objects over a limit cone of the underlying diagram. -/
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
@[expose, simps]
noncomputable def limitCone : Cone F where
  pt := limitObj F hs
  π :=
    { app j := { hom := s.π.app j, comm c := (limitIso_hom_π F hs c j).symm }
      naturality _ _ f := hom_ext (s.π.naturality f) }

/-- The cone of equivariant objects over a limit cone of the underlying diagram is a limit. -/
noncomputable def isLimitLimitCone : IsLimit (limitCone F hs) :=
  IsLimit.ofFaithful (forget H C)
    (hs.ofIsoLimit (Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm))
    (fun t ↦
      { hom := hs.lift ((forget H C).mapCone t)
        comm c := hs.hom_ext fun j ↦ by
          let π : s.pt ⟶ (F.obj j).obj := s.π.app j
          let l : t.pt.obj ⟶ s.pt := hs.lift ((forget H C).mapCone t)
          have h : (limitIso F hs c).hom ≫ π = c ⊴ₗ π ≫ ((F.obj j).iso c).hom :=
            limitIso_hom_π F hs c j
          have hl : l ≫ π = (t.π.app j).hom := hs.fac ((forget H C).mapCone t) j
          have key : (c ⊴ₗ l ≫ (limitIso F hs c).hom) ≫ π = ((t.pt.iso c).hom ≫ l) ≫ π := by
            rw [Category.assoc, h, ← actionHomRight_comp_assoc, hl, Category.assoc, hl]
            exact (t.π.app j).comm c
          exact key })
    (fun _ ↦ (Category.comp_id _).symm)

/-- The forgetful functor creates the limits that the action functors preserve. -/
noncomputable instance forgetCreatesLimit : CreatesLimit F (forget H C) :=
  createsLimitOfReflectsIso fun _ hs ↦
    { liftedCone := limitCone F hs
      validLift := Cone.ext (Iso.refl _) fun _ ↦ (Category.id_comp _).symm
      makesLimit := isLimitLimitCone F hs }

end Limit

section Colimit

variable [∀ c : Discrete H, PreservesColimit (F ⋙ forget H C) (actionLeft C c)]
  {s : Cocone (F ⋙ forget H C)} (hs : IsColimit s)

/-- The isomorphism `c ⊙ₗ s.pt ≅ s.pt` for a colimit cocone `s` of the underlying diagram. -/
noncomputable def colimitIso (c : Discrete H) : c ⊙ₗ s.pt ≅ s.pt :=
  (isColimitOfPreserves (actionLeft C c) hs).coconePointsIsoOfNatIso hs (diagramIso F c)

/-- The coprojections of the colimit commute with the equivariant structures. -/
@[reassoc]
lemma ι_colimitIso_hom (c : Discrete H) (j : J) :
    c ⊴ₗ s.ι.app j ≫ (colimitIso F hs c).hom = ((F.obj j).iso c).hom ≫ s.ι.app j :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves (actionLeft C c) hs) hs (diagramIso F c) j

/-- The point of a colimit cocone of the underlying diagram, as an equivariant object. -/
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
@[expose, simps]
noncomputable def colimitObj : EquivariantObject H C where
  obj := s.pt
  iso := colimitIso F hs
  iso_tensor c c' := (isColimitOfPreserves (actionLeft C (c ⊗ c')) hs).hom_ext fun j ↦ by
    let ι : (F.obj j).obj ⟶ s.pt := s.ι.app j
    have h (d : Discrete H) : d ⊴ₗ ι ≫ (colimitIso F hs d).hom = ((F.obj j).iso d).hom ≫ ι :=
      ι_colimitIso_hom F hs d j
    have key : (c ⊗ c') ⊴ₗ ι ≫ (colimitIso F hs (c ⊗ c')).hom = (c ⊗ c') ⊴ₗ ι ≫
        (αₗ c c' s.pt).hom ≫ c ⊴ₗ (colimitIso F hs c').hom ≫ (colimitIso F hs c).hom := by
      rw [h, (F.obj j).iso_tensor, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc,
        ← actionHomRight_comp_assoc, h, actionHomRight_comp_assoc, h]
      simp only [Category.assoc]
    exact key

/-- The cocone of equivariant objects under a colimit cocone of the underlying diagram. -/
-- Exposed: users of this definition reduce its objects and morphisms definitionally.
@[expose, simps]
noncomputable def colimitCocone : Cocone F where
  pt := colimitObj F hs
  ι :=
    { app j := { hom := s.ι.app j, comm c := ι_colimitIso_hom F hs c j }
      naturality _ _ f := hom_ext (s.ι.naturality f) }

/-- The cocone of equivariant objects under a colimit cocone of the underlying diagram is a
colimit. -/
noncomputable def isColimitColimitCocone : IsColimit (colimitCocone F hs) :=
  IsColimit.ofFaithful (forget H C)
    (hs.ofIsoColimit (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _))
    (fun t ↦
      { hom := hs.desc ((forget H C).mapCocone t)
        comm c := (isColimitOfPreserves (actionLeft C c) hs).hom_ext fun j ↦ by
          let ι : (F.obj j).obj ⟶ s.pt := s.ι.app j
          let d : s.pt ⟶ t.pt.obj := hs.desc ((forget H C).mapCocone t)
          have h : c ⊴ₗ ι ≫ (colimitIso F hs c).hom = ((F.obj j).iso c).hom ≫ ι :=
            ι_colimitIso_hom F hs c j
          have hd : ι ≫ d = (t.ι.app j).hom := hs.fac ((forget H C).mapCocone t) j
          have key : c ⊴ₗ ι ≫ c ⊴ₗ d ≫ (t.pt.iso c).hom =
              c ⊴ₗ ι ≫ (colimitIso F hs c).hom ≫ d := by
            rw [← actionHomRight_comp_assoc, hd, reassoc_of% h, hd]
            exact (t.ι.app j).comm c
          exact key })
    (fun _ ↦ (Category.id_comp _).symm)

/-- The forgetful functor creates the colimits that the action functors preserve. -/
noncomputable instance forgetCreatesColimit : CreatesColimit F (forget H C) :=
  createsColimitOfReflectsIso fun _ hs ↦
    { liftedCocone := colimitCocone F hs
      validLift := Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _
      makesColimit := isColimitColimitCocone F hs }

end Colimit

section Shape

variable (H C) (J : Type*) [Category* J]

/-- The forgetful functor creates limits of shape `J` when the action functors preserve them. -/
noncomputable instance forgetCreatesLimitsOfShape
    [∀ c : Discrete H, PreservesLimitsOfShape J (actionLeft C c)] :
    CreatesLimitsOfShape J (forget H C) := {}

/-- The forgetful functor creates colimits of shape `J` when the action functors preserve them. -/
noncomputable instance forgetCreatesColimitsOfShape
    [∀ c : Discrete H, PreservesColimitsOfShape J (actionLeft C c)] :
    CreatesColimitsOfShape J (forget H C) := {}

/-- Equivariant objects have the limits of shape `J` that `C` has and the action preserves. -/
instance hasLimitsOfShape [∀ c : Discrete H, PreservesLimitsOfShape J (actionLeft C c)]
    [HasLimitsOfShape J C] : HasLimitsOfShape J (EquivariantObject H C) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (forget H C)

/-- Equivariant objects have the colimits of shape `J` that `C` has and the action preserves. -/
instance hasColimitsOfShape [∀ c : Discrete H, PreservesColimitsOfShape J (actionLeft C c)]
    [HasColimitsOfShape J C] : HasColimitsOfShape J (EquivariantObject H C) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget H C)

end Shape

end TauCeti.EquivariantObject
