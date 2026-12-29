/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Tensoring morphisms at a common stage of a filtered 2-colimit

Suppose the objects of two colimit arrows come from a single monoidal stage. If its inclusion
is fully faithful, each arrow has a unique representative there. The operation `tensorHomAt`
tensors these representatives and returns the resulting colimit arrow. It preserves identities
and composition. For a diagram with fully faithful transitions, `full_ι` and `faithful_ι`
supply the hypotheses on the stage inclusions.

For a strong monoidal transition, `tensorStageIso` compares the two choices of tensor object.
The square `tensorHomAt_transition` commutes for arbitrary colimit arrows between the stage
objects. It uses only one transition and does not assume a tensor product on the colimit.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})

section

variable (i : J) [MonoidalCategory (F.obj (.mk i))] [(ι F i).Full]
  {X Y Z X' Y' Z' : F.obj (.mk i)}

/-- Tensor two colimit arrows by lifting them to a common stage and mapping the tensor back. -/
noncomputable def tensorHomAt (f : (ι F i).obj X ⟶ (ι F i).obj Y)
    (g : (ι F i).obj X' ⟶ (ι F i).obj Y') :
    (ι F i).obj (X ⊗ X') ⟶ (ι F i).obj (Y ⊗ Y') :=
  (ι F i).map ((ι F i).preimage f ⊗ₘ (ι F i).preimage g)

variable [(ι F i).Faithful]

/-- On arrows represented in the given stage, tensoring takes the image of their tensor. -/
@[simp]
theorem tensorHomAt_map (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHomAt F i ((ι F i).map f) ((ι F i).map g) = (ι F i).map (f ⊗ₘ g) := by
  rw [tensorHomAt, Functor.preimage_map, Functor.preimage_map]

/-- Tensoring two identity arrows gives the identity of the tensor object. -/
@[simp]
theorem tensorHomAt_id (X X' : F.obj (.mk i)) :
    tensorHomAt F i (𝟙 ((ι F i).obj X)) (𝟙 ((ι F i).obj X')) =
      𝟙 ((ι F i).obj (X ⊗ X')) := by
  rw [tensorHomAt, Functor.preimage_id, Functor.preimage_id, id_tensorHom_id, (ι F i).map_id]

/-- Tensoring at one stage respects simultaneous composition of colimit arrows. -/
@[reassoc (attr := simp)]
theorem tensorHomAt_comp_tensorHomAt (f : (ι F i).obj X ⟶ (ι F i).obj Y)
    (g : (ι F i).obj X' ⟶ (ι F i).obj Y') (h : (ι F i).obj Y ⟶ (ι F i).obj Z)
    (k : (ι F i).obj Y' ⟶ (ι F i).obj Z') :
    tensorHomAt F i f g ≫ tensorHomAt F i h k = tensorHomAt F i (f ≫ h) (g ≫ k) := by
  simp only [tensorHomAt, Functor.preimage_comp, ← Functor.map_comp, tensorHom_comp_tensorHom]

end

variable {i j : J} [MonoidalCategory (F.obj (.mk i))] [MonoidalCategory (F.obj (.mk j))]
  (a : i ⟶ j) [(F.map a.toLoc).toFunctor.Monoidal]

/-- The transition tensorator followed by the stage comparison identifies the tensor
of the transported objects with the image of their original tensor. -/
noncomputable def tensorStageIso (X Y : F.obj (.mk i)) :
    (ι F j).obj ((F.map a.toLoc).toFunctor.obj X ⊗ (F.map a.toLoc).toFunctor.obj Y) ≅
      (ι F i).obj (X ⊗ Y) :=
  (ι F j).mapIso (Functor.Monoidal.μIso (F.map a.toLoc).toFunctor X Y) ≪≫
    (ιCompIso (F := F) a).app (X ⊗ Y)

/-- The forward comparison applies the tensorator before changing the stage. -/
@[simp]
theorem tensorStageIso_hom (X Y : F.obj (.mk i)) :
    (tensorStageIso F a X Y).hom =
      (ι F j).map (Functor.LaxMonoidal.μ (F.map a.toLoc).toFunctor X Y) ≫
        (ιCompIso (F := F) a).hom.app (X ⊗ Y) := by
  rw [tensorStageIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Iso.app_hom]

/-- The reverse comparison changes the stage before applying the inverse tensorator. -/
@[simp]
theorem tensorStageIso_inv (X Y : F.obj (.mk i)) :
    (tensorStageIso F a X Y).inv =
      (ιCompIso (F := F) a).inv.app (X ⊗ Y) ≫
        (ι F j).map (Functor.OplaxMonoidal.δ (F.map a.toLoc).toFunctor X Y) := by
  rw [tensorStageIso, Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.μIso_inv, Iso.app_inv]

/-- Transporting two colimit arrows to a later stage and tensoring there agrees with
tensoring at the original stage, via the tensor comparisons at both endpoints. -/
@[reassoc]
theorem tensorHomAt_transition [(ι F i).Full] [(ι F j).Full] [(ι F j).Faithful]
    {X Y X' Y' : F.obj (.mk i)} (f : (ι F i).obj X ⟶ (ι F i).obj Y)
    (g : (ι F i).obj X' ⟶ (ι F i).obj Y') :
    tensorHomAt F j
        ((ιCompIso (F := F) a).hom.app X ≫ f ≫ (ιCompIso (F := F) a).inv.app Y)
        ((ιCompIso (F := F) a).hom.app X' ≫ g ≫ (ιCompIso (F := F) a).inv.app Y') ≫
      (tensorStageIso F a Y Y').hom =
    (tensorStageIso F a X X').hom ≫ tensorHomAt F i f g := by
  have move {A B : F.obj (.mk i)} (u : (ι F i).obj A ⟶ (ι F i).obj B) :
      (ιCompIso (F := F) a).hom.app A ≫ u ≫ (ιCompIso (F := F) a).inv.app B =
        (ι F j).map ((F.map a.toLoc).toFunctor.map ((ι F i).preimage u)) := by
    simpa only [Functor.map_preimage, Functor.comp_map] using
      NatIso.naturality_2 (ιCompIso (F := F) a) ((ι F i).preimage u)
  rw [move f, move g, tensorHomAt_map, tensorStageIso_hom, tensorStageIso_hom,
    ← Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural, Functor.map_comp,
    Category.assoc, Category.assoc, tensorHomAt]
  simpa only [Functor.comp_map] using congrArg
    (fun t ↦ (ι F j).map (Functor.LaxMonoidal.μ (F.map a.toLoc).toFunctor X X') ≫ t)
    ((ιCompIso (F := F) a).hom.naturality ((ι F i).preimage f ⊗ₘ (ι F i).preimage g))

end TauCeti.CategoryTheory.FilteredTwoColimit
