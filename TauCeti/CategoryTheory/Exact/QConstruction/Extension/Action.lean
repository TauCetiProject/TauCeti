/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Exact.Cartesian
public import TauCeti.CategoryTheory.Exact.QConstruction.Extension.Fiber
public import TauCeti.CategoryTheory.Monoidal.Core
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback

/-!
# Direct sum acting on Quillen's category of extensions

Let `E` be an exact category. The groupoid of isomorphisms of the category, with direct sum, acts on
Quillen's category of extensions `ExtQ(E)`: an object `X` sends a conflation `A ↣ B ↠ Z` to
`X ⊕ A ↣ X ⊕ B ↠ Z`. This does not change the quotient term, so the action commutes with the functor
to `Q(E)` and restricts to an action on each fibre. The comparison of the Q-construction with the
group completion of the groupoid localizes `ExtQ(E)` at this action.

The direct sum is given by a cartesian monoidal structure `⊗` on the category. Only isomorphisms
act, since a morphism of `ExtQ(E)` runs in opposite directions on the kernels and on the middle
terms.

## Main definitions

* `TauCeti.ExactStructure.ExtQ.instMonoidalLeftActionCore`: the action of `Core C` on `ExtQ(E)`.
* `TauCeti.ExactStructure.ExtQ.instMonoidalLeftActionCoreFiber`: the action of `Core C` on a fibre
  of `ExtQ(E) ⥤ Q(E)`.

## Main results

* `TauCeti.ExactStructure.ExtQ.quotient_map_actionHomRight` and
  `TauCeti.ExactStructure.ExtQ.quotient_map_actionHomLeft`: the action does not change the image in
  `Q(E)`.
* `TauCeti.ExactStructure.ExtQ.actionHomLeft_injective`: the action on an object is faithful.

## References

* Daniel Grayson, *Higher algebraic K-theory: II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Mathematics **551** (1976), 217--240.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV, Section 7.
-/

public section

open CategoryTheory Limits Functor MonoidalCategory CartesianMonoidalCategory MonoidalLeftAction

universe v u

namespace TauCeti.ExactStructure.ExtQ

open QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [CartesianMonoidalCategory C] {E : ExactStructure C}

/-! ### The action on the category of extensions -/

/-- The operations of the action of `Core C` on `ExtQ(E)`, by direct sum on the kernel and on the
middle term. -/
@[simps! actionObj actionHomLeft_kernelMap actionHomLeft_middleMap actionHomRight_kernelMap
  actionHomRight_middleMap actionHom_kernelMap actionHom_middleMap actionAssocIso_hom_kernelMap
  actionAssocIso_hom_middleMap actionAssocIso_inv_kernelMap actionAssocIso_inv_middleMap
  actionUnitIso_hom_kernelMap actionUnitIso_hom_middleMap actionUnitIso_inv_kernelMap
  actionUnitIso_inv_middleMap]
instance instMonoidalLeftActionStructCore : MonoidalLeftActionStruct (Core C) E.ExtQ where
  actionObj X S := ⟨_, E.conflation_whiskerLeft_snd X.of S.conflation⟩
  actionHomLeft {X Y} f S := ⟨f.iso.inv ▷ S.X₁, f.iso.hom ▷ S.X₂, E.isInflation_of_isIso _,
    E.isInflation_of_isIso _, by simp [whisker_exchange]⟩
  actionHomRight X {S T} h := ⟨X.of ◁ h.kernelMap, X.of ◁ h.middleMap,
    E.isInflation_whiskerLeft _ h.isInflation_kernelMap,
    E.isInflation_whiskerLeft _ h.isInflation_middleMap, by
      simp only [← MonoidalCategory.whiskerLeft_comp, Hom.w]⟩
  actionAssocIso X Y S := isoMk (α_ X.of Y.of S.X₁) (α_ X.of Y.of S.X₂) (by simp)
  actionUnitIso S := isoMk (λ_ S.X₁) (λ_ S.X₂) (by simp)

/-- **Direct sum acts on Quillen's category of extensions.** -/
instance instMonoidalLeftActionCore : MonoidalLeftAction (Core C) E.ExtQ where

/-- The action of an object on a morphism does not change its image in `Q(E)`. -/
@[simp]
theorem quotient_map_actionHomRight (X : Core C) {S T : E.ExtQ} (h : S ⟶ T) :
    (quotient E).map (X ⊴ₗ h) = (quotient E).map h := by
  have hX := ofDeflation_comp (E.isDeflation_snd X.of T.X₂) T.isDeflation_g
  have hS := homMk_comp_ofDeflation S.isDeflation_g h.isInflation_middleMap
    (E.isDeflation_snd X.of T.X₂) (isPullback_snd_whiskerLeft X.of h.middleMap)
  -- The quotient terms of `X ⊙ₗ S` and `X ⊙ₗ T` are those of `S` and `T` by definition.
  exact (quotient_map_eq_iff (X ⊴ₗ h) _).2 <| (congrArg ((quotient E).map h ≫ ·) hX).trans <|
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ ofDeflation _ _) (quotient_map_comp_ofDeflation h)).trans hS

/-- An isomorphism acting on a conflation lies over the identity of its quotient term. -/
@[simp]
theorem quotient_map_actionHomLeft {X Y : Core C} (f : X ⟶ Y) (S : E.ExtQ) :
    (quotient E).map (f ⊵ₗ S) = 𝟙 ((quotient E).obj S) :=
  ((quotient_map_eq_ofIso_hom_iff (f ⊵ₗ S) (Iso.refl S.X₃)).2
    ⟨by rw [actionHomLeft_middleMap]; infer_instance, by simp⟩).trans (by simp)

/-- The associativity isomorphism of the action lies over the identity of the quotient term. -/
@[simp]
theorem quotient_map_actionAssocIso_hom (X Y : Core C) (S : E.ExtQ) :
    (quotient E).map (αₗ X Y S).hom = 𝟙 ((quotient E).obj S) :=
  ((quotient_map_eq_ofIso_hom_iff (αₗ X Y S).hom (Iso.refl S.X₃)).2
    ⟨by rw [actionAssocIso_hom_middleMap]; infer_instance, by simp⟩).trans (by simp)

@[simp]
theorem quotient_map_actionAssocIso_inv (X Y : Core C) (S : E.ExtQ) :
    (quotient E).map (αₗ X Y S).inv = 𝟙 ((quotient E).obj S) :=
  congrArg Iso.inv (Iso.ext (quotient_map_actionAssocIso_hom X Y S) :
    (quotient E).mapIso (αₗ X Y S) = Iso.refl ((quotient E).obj S))

/-- The unit isomorphism of the action lies over the identity of the quotient term. -/
@[simp]
theorem quotient_map_actionUnitIso_hom (S : E.ExtQ) :
    (quotient E).map (λₗ[Core C] S).hom = 𝟙 ((quotient E).obj S) :=
  ((quotient_map_eq_ofIso_hom_iff (λₗ[Core C] S).hom (Iso.refl S.X₃)).2
    ⟨by rw [actionUnitIso_hom_middleMap]; infer_instance, by simp [leftUnitor_hom]⟩).trans (by simp)

@[simp]
theorem quotient_map_actionUnitIso_inv (S : E.ExtQ) :
    (quotient E).map (λₗ[Core C] S).inv = 𝟙 ((quotient E).obj S) :=
  congrArg Iso.inv (Iso.ext (quotient_map_actionUnitIso_hom S) :
    (quotient E).mapIso (λₗ[Core C] S) = Iso.refl ((quotient E).obj S))

/-- The groupoid of isomorphisms acts faithfully on every conflation. -/
theorem actionHomLeft_injective (X Y : Core C) (S : E.ExtQ) :
    Function.Injective fun f : X ⟶ Y ↦ f ⊵ₗ S := fun f g h ↦ by
  have hm : f.iso.hom ▷ S.X₂ = g.iso.hom ▷ S.X₂ := congrArg Hom.middleMap h
  refine Core.hom_ext ?_
  simpa using congrArg (lift (𝟙 X.of) 0 ≫ · ≫ fst _ _) hm

/-! ### The action on a fibre -/

section Fiber

variable {Z : E.QConstruction}

/-- The action of an object on a morphism of a fibre is again over the identity. -/
instance isHomLift_actionHomRight (X : Core C) {a b : Fiber (quotient E) Z} (φ : a ⟶ b) :
    (quotient E).IsHomLift (𝟙 Z) (X ⊴ₗ Fiber.fiberInclusion.map φ) :=
  IsHomLift.of_fac' (quotient E) _ _ a.property b.property <|
    (quotient_map_actionHomRight X _).trans
      (IsHomLift.fac' (quotient E) (𝟙 Z) (Fiber.fiberInclusion.map φ))

/-- An isomorphism acting on an object of a fibre is over the identity. -/
instance isHomLift_actionHomLeft {X Y : Core C} (f : X ⟶ Y) (a : Fiber (quotient E) Z) :
    (quotient E).IsHomLift (𝟙 Z) (f ⊵ₗ Fiber.fiberInclusion.obj a) := by
  obtain ⟨S, rfl⟩ := a
  exact quotient_map_actionHomLeft f S ▸ IsHomLift.map (quotient E) (f ⊵ₗ S)

/-- The associativity isomorphism at an object of a fibre is over the identity. -/
instance isHomLift_actionAssocIso_hom (X Y : Core C) (a : Fiber (quotient E) Z) :
    (quotient E).IsHomLift (𝟙 Z) (αₗ X Y (Fiber.fiberInclusion.obj a)).hom := by
  obtain ⟨S, rfl⟩ := a
  exact quotient_map_actionAssocIso_hom X Y S ▸ IsHomLift.map (quotient E) (αₗ X Y S).hom

/-- The unit isomorphism at an object of a fibre is over the identity. -/
instance isHomLift_actionUnitIso_hom (a : Fiber (quotient E) Z) :
    (quotient E).IsHomLift (𝟙 Z) (λₗ[Core C] (Fiber.fiberInclusion.obj a)).hom := by
  obtain ⟨S, rfl⟩ := a
  exact quotient_map_actionUnitIso_hom S ▸ IsHomLift.map (quotient E) (λₗ[Core C] S).hom

/-- The operations of the action of `Core C` on the fibre of `ExtQ(E) ⥤ Q(E)` over `Z`, which are
those of the action on `ExtQ(E)`. -/
noncomputable instance instMonoidalLeftActionStructCoreFiber :
    MonoidalLeftActionStruct (Core C) (Fiber (quotient E) Z) where
  actionObj X a := ⟨X ⊙ₗ Fiber.fiberInclusion.obj a, a.property⟩
  actionHomLeft f a :=
    Fiber.homOfLift (hφ := isHomLift_actionHomLeft f a) (f ⊵ₗ Fiber.fiberInclusion.obj a)
  actionHomRight X _ _ φ :=
    Fiber.homOfLift (hφ := isHomLift_actionHomRight X φ) (X ⊴ₗ Fiber.fiberInclusion.map φ)
  actionAssocIso X Y a :=
    Fiber.isoOfLift (he := isHomLift_actionAssocIso_hom X Y a) (αₗ X Y (Fiber.fiberInclusion.obj a))
  actionUnitIso a :=
    Fiber.isoOfLift (he := isHomLift_actionUnitIso_hom a) (λₗ[Core C] (Fiber.fiberInclusion.obj a))

@[simp]
theorem fiberInclusion_obj_actionObj (X : Core C) (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.obj (X ⊙ₗ a) = X ⊙ₗ Fiber.fiberInclusion.obj a :=
  rfl

@[simp]
theorem fiberInclusion_map_actionHomLeft {X Y : Core C} (f : X ⟶ Y) (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.map (f ⊵ₗ a) = f ⊵ₗ Fiber.fiberInclusion.obj a :=
  Fiber.fiberInclusion_map_homOfLift (hφ := isHomLift_actionHomLeft f a) _

@[simp]
theorem fiberInclusion_map_actionHomRight (X : Core C) {a b : Fiber (quotient E) Z} (φ : a ⟶ b) :
    Fiber.fiberInclusion.map (X ⊴ₗ φ) = X ⊴ₗ Fiber.fiberInclusion.map φ :=
  Fiber.fiberInclusion_map_homOfLift (hφ := isHomLift_actionHomRight X φ) _

@[simp]
theorem fiberInclusion_map_actionHom {X Y : Core C} (f : X ⟶ Y) {a b : Fiber (quotient E) Z}
    (φ : a ⟶ b) : Fiber.fiberInclusion.map (f ⊙ₗₘ φ) = f ⊙ₗₘ Fiber.fiberInclusion.map φ := by
  -- This is the default value of the field `actionHom`.
  have h : f ⊙ₗₘ φ = f ⊵ₗ a ≫ Y ⊴ₗ φ := rfl
  rw [h, Functor.map_comp, fiberInclusion_map_actionHomLeft, fiberInclusion_map_actionHomRight]
  exact (actionHom_def f (Fiber.fiberInclusion.map φ)).symm

@[simp]
theorem fiberInclusion_map_actionAssocIso_hom (X Y : Core C) (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.map (αₗ X Y a).hom = (αₗ X Y (Fiber.fiberInclusion.obj a)).hom :=
  Fiber.fiberInclusion_map_isoOfLift_hom (he := isHomLift_actionAssocIso_hom X Y a) _

@[simp]
theorem fiberInclusion_map_actionAssocIso_inv (X Y : Core C) (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.map (αₗ X Y a).inv = (αₗ X Y (Fiber.fiberInclusion.obj a)).inv :=
  Fiber.fiberInclusion_map_isoOfLift_inv (he := isHomLift_actionAssocIso_hom X Y a) _

@[simp]
theorem fiberInclusion_map_actionUnitIso_hom (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.map (λₗ[Core C] a).hom = (λₗ[Core C] (Fiber.fiberInclusion.obj a)).hom :=
  Fiber.fiberInclusion_map_isoOfLift_hom (he := isHomLift_actionUnitIso_hom a) _

@[simp]
theorem fiberInclusion_map_actionUnitIso_inv (a : Fiber (quotient E) Z) :
    Fiber.fiberInclusion.map (λₗ[Core C] a).inv = (λₗ[Core C] (Fiber.fiberInclusion.obj a)).inv :=
  Fiber.fiberInclusion_map_isoOfLift_inv (he := isHomLift_actionUnitIso_hom a) _

/-- **Direct sum acts on the fibres of `ExtQ(E) ⥤ Q(E)`**: an object `X` sends the conflation
`A ↣ B ↠ Z` to `X ⊕ A ↣ X ⊕ B ↠ Z`. -/
noncomputable instance instMonoidalLeftActionCoreFiber :
    MonoidalLeftAction (Core C) (Fiber (quotient E) Z) where
  actionHom_def _ _ := rfl
  actionHomRight_id _ _ := Fiber.hom_ext (by simp)
  id_actionHomLeft _ _ := Fiber.hom_ext (by simp)
  actionHom_comp _ _ _ _ := Fiber.hom_ext (by simp)
  actionAssocIso_hom_naturality f g φ := Fiber.hom_ext <| by
    simpa using actionAssocIso_hom_naturality f g (Fiber.fiberInclusion.map φ)
  actionUnitIso_hom_naturality _ := Fiber.hom_ext (by simp)
  whiskerLeft_actionHomLeft _ _ _ _ _ := Fiber.hom_ext (by simp)
  whiskerRight_actionHomLeft X f a := Fiber.hom_ext <| by
    simpa using whiskerRight_actionHomLeft X f (Fiber.fiberInclusion.obj a)
  associator_actionHom _ _ _ _ := Fiber.hom_ext (by simp)
  leftUnitor_actionHom _ _ := Fiber.hom_ext (by simp)
  rightUnitor_actionHom _ _ := Fiber.hom_ext (by simp)

end Fiber

end TauCeti.ExactStructure.ExtQ
