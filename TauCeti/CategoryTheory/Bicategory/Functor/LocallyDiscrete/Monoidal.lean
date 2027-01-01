/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Cocone

/-!
# Tensoring morphisms at a common stage of a pseudo-cocone

Suppose two arrows in the target of a pseudo-cocone have endpoints from one monoidal stage.
If the stage functor is full, `Cocone.tensorHomAt` lifts both arrows, tensors the chosen lifts
and maps the result back. If it is faithful as well, the lifts are unique and the operation
preserves identities and composition.

For a strong monoidal transition, the image of its tensorator and the cocone comparison
identify the two tensor objects. If both legs are full and the later leg is faithful,
`Cocone.tensorHomAt_transition` shows that the two computations agree under this identification.
The target category need not have a tensor product.
-/

public section

universe w' w v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}

namespace Cocone

variable {D : Type w} [Category.{w'} D] (c : Cocone F D)

section

variable (i : J) [MonoidalCategory (F.obj (.mk i))] [(c.app i).Full]
  {X Y Z X' Y' Z' : F.obj (.mk i)}

/-- Lift two target arrows to a common stage and map their tensor back. -/
noncomputable def tensorHomAt (f : (c.app i).obj X ⟶ (c.app i).obj Y)
    (g : (c.app i).obj X' ⟶ (c.app i).obj Y') :
    (c.app i).obj (X ⊗ X') ⟶ (c.app i).obj (Y ⊗ Y') :=
  (c.app i).map ((c.app i).preimage f ⊗ₘ (c.app i).preimage g)

/-- The operation maps the tensor of the two preimages chosen by fullness. -/
theorem tensorHomAt_def (f : (c.app i).obj X ⟶ (c.app i).obj Y)
    (g : (c.app i).obj X' ⟶ (c.app i).obj Y') :
    tensorHomAt c i f g = (c.app i).map ((c.app i).preimage f ⊗ₘ (c.app i).preimage g) :=
  (rfl)

variable [(c.app i).Faithful]

/-- On arrows represented in the given stage, tensoring takes the image of their tensor. -/
@[simp]
theorem tensorHomAt_map (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorHomAt c i ((c.app i).map f) ((c.app i).map g) = (c.app i).map (f ⊗ₘ g) := by
  rw [tensorHomAt_def, Functor.preimage_map, Functor.preimage_map]

/-- Tensoring two identity arrows gives the identity of the tensor object. -/
@[simp]
theorem tensorHomAt_id (X X' : F.obj (.mk i)) :
    tensorHomAt c i (𝟙 ((c.app i).obj X)) (𝟙 ((c.app i).obj X')) =
      𝟙 ((c.app i).obj (X ⊗ X')) := by
  rw [tensorHomAt_def, Functor.preimage_id, Functor.preimage_id, id_tensorHom_id, (c.app i).map_id]

/-- Tensoring at one stage respects simultaneous composition. -/
@[reassoc (attr := simp)]
theorem tensorHomAt_comp_tensorHomAt (f : (c.app i).obj X ⟶ (c.app i).obj Y)
    (g : (c.app i).obj X' ⟶ (c.app i).obj Y') (h : (c.app i).obj Y ⟶ (c.app i).obj Z)
    (k : (c.app i).obj Y' ⟶ (c.app i).obj Z') :
    tensorHomAt c i f g ≫ tensorHomAt c i h k = tensorHomAt c i (f ≫ h) (g ≫ k) := by
  simp only [tensorHomAt_def, Functor.preimage_comp, ← Functor.map_comp, tensorHom_comp_tensorHom]

end

variable {i j : J} [MonoidalCategory (F.obj (.mk i))] [MonoidalCategory (F.obj (.mk j))]
  (a : i ⟶ j) [(F.map a.toLoc).toFunctor.Monoidal]

/-- The transition tensorator followed by the stage comparison identifies the tensor
of the transported objects with the image of their original tensor. -/
noncomputable def tensorStageIso (X Y : F.obj (.mk i)) :
    (c.app j).obj ((F.map a.toLoc).toFunctor.obj X ⊗ (F.map a.toLoc).toFunctor.obj Y) ≅
      (c.app i).obj (X ⊗ Y) :=
  (c.app j).mapIso (Functor.Monoidal.μIso (F.map a.toLoc).toFunctor X Y) ≪≫
    (c.iso a).app (X ⊗ Y)

/-- The forward comparison applies the tensorator before changing the stage. -/
@[simp]
theorem tensorStageIso_hom (X Y : F.obj (.mk i)) :
    (tensorStageIso c a X Y).hom =
      (c.app j).map (Functor.LaxMonoidal.μ (F.map a.toLoc).toFunctor X Y) ≫
        (c.iso a).hom.app (X ⊗ Y) := by
  rw [tensorStageIso, Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Iso.app_hom]

/-- The reverse comparison changes the stage before applying the inverse tensorator. -/
@[simp]
theorem tensorStageIso_inv (X Y : F.obj (.mk i)) :
    (tensorStageIso c a X Y).inv =
      (c.iso a).inv.app (X ⊗ Y) ≫
        (c.app j).map (Functor.OplaxMonoidal.δ (F.map a.toLoc).toFunctor X Y) := by
  rw [tensorStageIso, Iso.trans_inv, Functor.mapIso_inv, Functor.Monoidal.μIso_inv, Iso.app_inv]

/-- Transporting two arrows to a later stage and tensoring there agrees with
tensoring at the original stage, via the tensor comparisons at both endpoints. -/
@[reassoc]
theorem tensorHomAt_transition [(c.app i).Full] [(c.app j).Full] [(c.app j).Faithful]
    {X Y X' Y' : F.obj (.mk i)} (f : (c.app i).obj X ⟶ (c.app i).obj Y)
    (g : (c.app i).obj X' ⟶ (c.app i).obj Y') :
    tensorHomAt c j
        ((c.iso a).hom.app X ≫ f ≫ (c.iso a).inv.app Y)
        ((c.iso a).hom.app X' ≫ g ≫ (c.iso a).inv.app Y') ≫
      (tensorStageIso c a Y Y').hom =
    (tensorStageIso c a X X').hom ≫ tensorHomAt c i f g := by
  have move {A B : F.obj (.mk i)} (u : (c.app i).obj A ⟶ (c.app i).obj B) :
      (c.iso a).hom.app A ≫ u ≫ (c.iso a).inv.app B =
        (c.app j).map ((F.map a.toLoc).toFunctor.map ((c.app i).preimage u)) := by
    simpa only [Functor.map_preimage, Functor.comp_map] using
      NatIso.naturality_2 (c.iso a) ((c.app i).preimage u)
  simp only [move f, move g, tensorHomAt_map, tensorStageIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Functor.LaxMonoidal.μ_natural, Functor.map_comp_assoc,
    tensorHomAt_def]
  simpa only [Functor.comp_map] using congrArg
    (fun t ↦ (c.app j).map (Functor.LaxMonoidal.μ (F.map a.toLoc).toFunctor X X') ≫ t)
    ((c.iso a).hom.naturality ((c.app i).preimage f ⊗ₘ (c.app i).preimage g))

end Cocone

end TauCeti.CategoryTheory.FilteredTwoColimit
