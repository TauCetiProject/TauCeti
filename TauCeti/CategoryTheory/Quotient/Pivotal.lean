/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Quotient.Rigid
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Monoidal

/-!
# Pivotal and spherical quotients by monoidal relations

A monoidal natural isomorphism from the quotient functor of a monoidal relation on a rigid
monoidal category to the double right dual functor followed by the quotient functor gives a pivotal
structure on the quotient (`CategoryTheory.Quotient.pivotalCategoryOfIso`); the source need not be
pivotal. In particular, the pivotal isomorphism of a pivotal category descends to its quotient by
any monoidal relation. With the descended duals, its component is simply the class of the original
component. The quotient functor is pivotal and preserves both traces. A pivotal functor identifying
related morphisms factors through the quotient as a pivotal functor. Consequently sphericality also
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

section OfIso

variable (θ : functor r ≅ doubleRightDualFunctor C ⋙ functor r) [NatTrans.IsMonoidal θ.hom]

/-- The pivotal structure on the quotient of a rigid monoidal category by a monoidal relation given
by a monoidal natural isomorphism `θ` from the quotient functor to the double right dual functor
followed by the quotient functor. No pivotal structure on the source is needed. This is not an
instance, because it depends on `θ`. -/
@[instance_reducible]
noncomputable def pivotalCategoryOfIso : PivotalCategory (Quotient r) where
  pivotalIso := natIsoLift r
    ((functor r).rightUnitor ≪≫ θ ≪≫ (functor r).mapDoubleRightDualNatIso)
  pivotalIso_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (natTransLift r
    ((functor r).rightUnitor.hom ≫ θ.hom ≫ (functor r).mapDoubleRightDualNatIso.hom)))

/-- The pivotal component of `pivotalCategoryOfIso θ` at the class of `X` is the component of `θ`
at `X`. -/
theorem pivotalIsoApp_pivotalCategoryOfIso_hom (X : C) :
    letI := pivotalCategoryOfIso θ
    (pivotalIsoApp ((functor r).obj X)).hom = θ.hom.app X := by
  let := pivotalCategoryOfIso θ
  rw [← TauCeti.pivotalIso_hom_app]
  refine (natTransLift_app _ _ _ _ X).trans ?_
  simp only [NatTrans.comp_app, Iso.trans_hom, Functor.rightUnitor_hom_app,
    Functor.mapDoubleRightDualNatIso_hom_app, functor_mapDoubleRightDualIso_hom]
  -- The identities are typed at `(functor r).obj X` and at the image of the source bidual, which
  -- agree with the objects of the composite only after unfolding the functors.
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The inverse pivotal component of `pivotalCategoryOfIso θ` at the class of `X` is the inverse
component of `θ` at `X`. -/
theorem pivotalIsoApp_pivotalCategoryOfIso_inv (X : C) :
    letI := pivotalCategoryOfIso θ
    (pivotalIsoApp ((functor r).obj X)).inv = θ.inv.app X := by
  let := pivotalCategoryOfIso θ
  exact (Iso.inv_eq_inv _ (θ.app X)).mpr (pivotalIsoApp_pivotalCategoryOfIso_hom θ X)

end OfIso

variable [PivotalCategory C]

/-- The pivotal isomorphism of a pivotal category `C`, followed by the quotient functor, is monoidal
as an isomorphism from the quotient functor to the double right dual functor followed by it. -/
instance isMonoidal_whiskerRight_pivotalIso_hom :
    NatTrans.IsMonoidal ((functor r).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight PivotalCategory.pivotalIso (functor r)).hom :=
  -- Instance search does not see through `Iso.symm` and `Iso.trans` to the monoidal components.
  inferInstanceAs (NatTrans.IsMonoidal ((functor r).leftUnitor.inv ≫
    Functor.whiskerRight PivotalCategory.pivotalIso.hom (functor r)))

/-- A pivotal structure descends through any monoidal relation: its components are the classes
of the original pivotal components, for the descended dual choices. -/
noncomputable instance instPivotalCategory : PivotalCategory (Quotient r) :=
  pivotalCategoryOfIso ((functor r).leftUnitor.symm ≪≫
    Functor.isoWhiskerRight PivotalCategory.pivotalIso (functor r))

/-- Each descended pivotal component is the class of the original component. -/
theorem pivotalIsoApp_hom (X : Quotient r) :
    (pivotalIsoApp X).hom = (functor r).map (pivotalIsoApp X.as).hom :=
  (pivotalIsoApp_pivotalCategoryOfIso_hom _ X.as).trans (by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, TauCeti.pivotalIso_hom_app]
    exact Category.id_comp _)

/-- The inverse pivotal component is the class of the original inverse component. -/
theorem pivotalIsoApp_inv (X : Quotient r) :
    (pivotalIsoApp X).inv = (functor r).map (pivotalIsoApp X.as).inv :=
  (Iso.inv_eq_inv _ ((functor r).mapIso (pivotalIsoApp X.as))).mpr (pivotalIsoApp_hom X)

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
