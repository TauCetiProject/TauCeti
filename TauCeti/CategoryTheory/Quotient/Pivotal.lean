/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Quotient.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic

/-!
# Pivotal and spherical quotients by monoidal relations

The pivotal isomorphism of a rigid monoidal category descends to its quotient by any monoidal
relation. With the descended duals, its component is simply the class of the original component.
The quotient functor is pivotal and preserves both traces. A pivotal functor identifying related
morphisms factors through the quotient as a pivotal functor. Consequently sphericality also
descends. In particular, these structures permit taking quotients by tensor ideals, including
negligible quotients, without losing the trace and dimension operations.

## References

* J. W. Barrett and B. W. Westbury, *Spherical categories*, Adv. Math. 143 (1999), 357–375.
* F. M. Goodman and H. Wenzl, *Ideals in the Temperley–Lieb category*, Sections 1–3.
-/

public section

universe v u

namespace CategoryTheory.Quotient

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {r : HomRel C} [r.IsMonoidal] [RigidCategory C]

section OfMap

variable (hom : ∀ X : C, X ⟶ (Xᘁ : C)ᘁ)
    (inv : ∀ X : C, (Xᘁ : C)ᘁ ⟶ X)
    (hom_inv : ∀ X, (functor r).map (hom X ≫ inv X) = (functor r).map (𝟙 X))
    (inv_hom : ∀ X, (functor r).map (inv X ≫ hom X) = (functor r).map (𝟙 (Xᘁ : C)ᘁ))
    (naturality : ∀ {X Y : C} (f : X ⟶ Y),
      (functor r).map (f ≫ hom Y) =
        (functor r).map (hom X ≫ (doubleRightDualFunctor C).map f))
    (unit : (functor r).map (hom (𝟙_ C)) = (functor r).map (ε (doubleRightDualFunctor C)))
    (tensor : ∀ X Y, (functor r).map (hom (X ⊗ Y)) =
      (functor r).map ((hom X ⊗ₘ hom Y) ≫ μ (doubleRightDualFunctor C) X Y))

/-- Forward and inverse bidual components in a rigid category give a pivotal structure on
its monoidal quotient if the inverse, naturality, unit and tensor equations hold there. -/
@[expose, instance_reducible]
noncomputable def pivotalCategoryOfMap : PivotalCategory (Quotient r) where
  pivotalIso := NatIso.ofComponents (fun X => {
    hom := (functor r).map (hom X.as)
    inv := (functor r).map (inv X.as)
    hom_inv_id := ((functor r).map_comp _ _).symm.trans
      ((hom_inv X.as).trans ((functor r).map_id _))
    inv_hom_id := ((functor r).map_comp _ _).symm.trans
      ((inv_hom X.as).trans ((functor r).map_id _)) }) (by
      intro X Y f
      obtain ⟨f, rfl⟩ := (functor r).map_surjective f
      simp only [Functor.id_map, doubleRightDualFunctor_map, rightAdjointMate_map]
      -- The quotient bidual is the class of the source bidual, so these endpoints
      -- are definitionally the endpoints of the mapped families.
      exact ((functor r).map_comp _ _).symm.trans
        ((naturality f).trans ((functor r).map_comp _ _)))
  pivotalIso_isMonoidal := {
    unit := by
      rw [Functor.LaxMonoidal.id_ε, Category.id_comp, doubleRightDualFunctor_ε_eq_map]
      -- At the quotient unit, the component of NatIso.ofComponents is the image of hom (𝟙_ C).
      exact unit
    tensor X Y := by
      rw [Functor.LaxMonoidal.id_μ, Category.id_comp]
      -- The quotient tensor and bidual objects are classes of the source tensor
      -- and bidual objects. Compare the morphisms with those common endpoints.
      exact ((tensor X.as Y.as).trans ((functor r).map_comp _ _)).trans
        (congrArg₂ (· ≫ ·) (map_tensorHom_map _ _).symm
          (doubleRightDualFunctor_μ_obj X.as Y.as).symm) }

/-- The forward component of the pivotal structure constructed on the quotient is the image
of the specified forward morphism. -/
theorem pivotalCategoryOfMap_hom_app (X : Quotient r) :
    letI := pivotalCategoryOfMap hom inv hom_inv inv_hom naturality unit tensor
    (pivotalIsoApp X).hom = (functor r).map (hom X.as) := by
  let := pivotalCategoryOfMap hom inv hom_inv inv_hom naturality unit tensor
  exact (TauCeti.pivotalIso_hom_app X).symm.trans rfl

/-- The inverse component of the pivotal structure constructed on the quotient is the image
of the specified inverse morphism. -/
theorem pivotalCategoryOfMap_inv_app (X : Quotient r) :
    letI := pivotalCategoryOfMap hom inv hom_inv inv_hom naturality unit tensor
    (pivotalIsoApp X).inv = (functor r).map (inv X.as) := by
  let := pivotalCategoryOfMap hom inv hom_inv inv_hom naturality unit tensor
  exact (TauCeti.pivotalIso_inv_app X).symm.trans rfl

end OfMap

variable [PivotalCategory C]

/-- A pivotal structure descends through any monoidal relation: its components are the classes
of the original pivotal components, for the descended dual choices. -/
noncomputable instance instPivotalCategory : PivotalCategory (Quotient r) :=
  pivotalCategoryOfMap (fun X => (pivotalIsoApp X).hom) (fun X => (pivotalIsoApp X).inv)
    (fun X => congrArg (functor r).map (pivotalIsoApp X).hom_inv_id)
    (fun X => congrArg (functor r).map (pivotalIsoApp X).inv_hom_id)
    (fun f => congrArg (functor r).map (pivotalIsoApp_hom_naturality f))
    (congrArg (functor r).map (pivotalIsoApp_unit_hom (C := C)))
    (fun X Y => congrArg (functor r).map (pivotalIsoApp_tensor_hom X Y))

/-- Each descended pivotal component is the class of the original component. -/
theorem pivotalIsoApp_hom (X : Quotient r) :
    (pivotalIsoApp X).hom = (functor r).map (pivotalIsoApp X.as).hom :=
  pivotalCategoryOfMap_hom_app
    (naturality := fun f => congrArg (functor r).map (pivotalIsoApp_hom_naturality f)) ..

/-- The inverse pivotal component is the class of the original inverse component. -/
theorem pivotalIsoApp_inv (X : Quotient r) :
    (pivotalIsoApp X).inv = (functor r).map (pivotalIsoApp X.as).inv :=
  pivotalCategoryOfMap_inv_app
    (naturality := fun f => congrArg (functor r).map (pivotalIsoApp_hom_naturality f)) ..

/-- The pivotal component at an image object is the image of its source component. -/
theorem pivotalIsoApp_hom_obj (X : C) :
    (pivotalIsoApp ((functor r).obj X)).hom = (functor r).map (pivotalIsoApp X).hom :=
  pivotalIsoApp_hom (Quotient.mk X)

/-- The inverse pivotal component at an image object is the image of its source inverse. -/
theorem pivotalIsoApp_inv_obj (X : C) :
    (pivotalIsoApp ((functor r).obj X)).inv = (functor r).map (pivotalIsoApp X).inv :=
  pivotalIsoApp_inv (Quotient.mk X)

/-- The quotient functor preserves the pivotal structure, with its descended duals. -/
instance isPivotal_functor : (functor r).IsPivotal :=
  Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom.mpr fun X => by
    rw [functor_mapDoubleRightDualIso, Iso.refl_hom]
    -- Descended bidual endpoints are definitionally the images of source biduals.
    exact (Category.comp_id _).trans (pivotalIsoApp_hom_obj X).symm

/-- A pivotal functor identifying related morphisms factors as a pivotal functor. -/
instance isPivotal_lift {D : Type*} [Category* D] [MonoidalCategory D] [RigidCategory D]
    [PivotalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (H : ∀ (X Y : C) (f g : X ⟶ Y), r f g → F.map f = F.map g) :
    (lift r F H).IsPivotal where
  map_pivotalIsoApp_hom X := by
    simp only [pivotalIsoApp_hom, lift_mapRightDualIso]
    -- The underlying object (Xᘁ).as is definitionally (X.as)ᘁ, and the lift sends
    -- a class (functor r).map f definitionally to F.map f.
    exact Functor.IsPivotal.map_pivotalIsoApp_hom (F := F) X.as

/-- Sphericality descends through any monoidal relation. -/
instance instSphericalCategory [SphericalCategory C] : SphericalCategory (Quotient r) where
  leftTrace_eq_rightTrace := by
    rintro ⟨X⟩ f
    obtain ⟨f, rfl⟩ := (functor r).map_surjective f
    rw [Functor.leftTrace_map, Functor.rightTrace_map, SphericalCategory.leftTrace_eq_rightTrace]

-- The general pivotal-functor API gives trace and dimension preservation without extra
-- quotient-specific wrappers or any assumption of nondegeneracy.
example [SphericalCategory C] {X : C} (f : X ⟶ X) :
    trace ((functor r).map f) = (functor r).map (trace f) := by
  simp [Functor.trace_map]

example [SphericalCategory C] (X : C) :
    quantumDim ((functor r).obj X) = (functor r).map (quantumDim X) := by
  simp [Functor.quantumDim_map]

end CategoryTheory.Quotient
