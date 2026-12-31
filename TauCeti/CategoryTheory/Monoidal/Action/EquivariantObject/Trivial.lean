/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.FunctorLift
public import TauCeti.CategoryTheory.Monoidal.Action.Trivial
public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal

/-!
# Equivariant objects of the trivial action

Every monoidal category `S` acts trivially on every category `C`, by `s ⊙ₗ X = X`. If `C` is
monoidal, this is an action by monoidal functors. For the trivial action of a group `H`, an
equivariant object is an object of `C` with an action of `H`. So the equivariant objects form the
monoidal category `Action C H`. For `C` the category of vector spaces over `k`, this is the category
of representations of `H` over `k`.

The trivial action is a scoped instance. Use `open scoped TauCeti.TrivialAction` to select it.

## Main definitions

* `TauCeti.EquivariantObject.toAction`: the monoidal functor from equivariant objects of the trivial
  action of a monoid `H` to `Action C H`. It is fully faithful.
* `TauCeti.EquivariantObject.equivAction`: the monoidal equivalence for a group `H`.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205 (2015), Section 4.15.
-/

public section

namespace TauCeti

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor

namespace EquivariantObject

open scoped TrivialAction

variable (H : Type*) [Monoid H] (C : Type*) [Category* C]

/-- The action defined by the structure isomorphisms of a trivial-action equivariant object. -/
-- The lifted action needs its underlying endomorphisms to reduce to the structure maps.
@[expose]
def structureAction (X : EquivariantObject H C) : H →* End X.obj where
  toFun h := End.of (X := X.obj) (X.iso ⟨h⟩).hom
  map_one' := End.ext (congrArg Iso.hom X.iso_unit)
  map_mul' h h' := End.ext ((X.iso_tensor ⟨h⟩ ⟨h'⟩).trans (Category.id_comp _))

@[simp]
theorem structureAction_asHom (X : EquivariantObject H C) (h : H) :
    (structureAction H C X h).asHom = (X.iso ⟨h⟩).hom := (rfl)

/-- The functor from equivariant objects of the trivial action to objects with an action. -/
-- The equivalence uses the underlying objects and morphisms by definition.
@[expose]
def toAction : EquivariantObject H C ⥤ Action C H :=
  (forget H C).toAction (structureAction H C) fun h _ _ f => (f.comm ⟨h⟩).symm

variable {H C}

@[simp]
theorem toAction_obj_V (X : EquivariantObject H C) : ((toAction H C).obj X).V = X.obj := (rfl)

@[simp]
theorem toAction_obj_ρ (X : EquivariantObject H C) (h : H) :
    (((toAction H C).obj X).ρ h).asHom = (X.iso ⟨h⟩).hom := (rfl)

@[simp]
theorem toAction_map_hom {X Y : EquivariantObject H C} (f : X ⟶ Y) :
    ((toAction H C).map f).hom = f.hom := (rfl)

variable (H C)

instance : (toAction H C).Faithful where
  map_injective h := hom_ext (congrArg Action.Hom.hom h)

instance : (toAction H C).Full where
  map_surjective f := ⟨{ hom := f.hom, comm := fun c => (f.comm c.as).symm }, rfl⟩

section Monoidal

variable [MonoidalCategory C]

/-- The unit comparison of the forgetful functor is invariant under the structure action. -/
-- Use this as a compatibility witness. Simplification already reduces the comparison by `forget_ε`.
theorem structureAction_unit (h : H) :
    LaxMonoidal.ε (forget H C) ≫ (structureAction H C (𝟙_ _) h).asHom =
      LaxMonoidal.ε (forget H C) := by
  have e : (structureAction H C (𝟙_ _) h).asHom = 𝟙 (𝟙_ C) := by
    rw [structureAction_asHom, tensorUnit_iso, TrivialAction.actionTensorUnitIso_hom]
  rw [forget_ε]
  exact (Category.id_comp _).trans e

/-- The tensor comparison of the forgetful functor intertwines the structure actions. -/
-- Both sides simplify separately by `forget_μ` and `structureAction_asHom`.
theorem structureAction_tensor (h : H) (X Y : EquivariantObject H C) :
    ((structureAction H C X h).asHom ⊗ₘ (structureAction H C Y h).asHom) ≫
      LaxMonoidal.μ (forget H C) X Y =
    LaxMonoidal.μ (forget H C) X Y ≫ (structureAction H C (X ⊗ Y) h).asHom := by
  have e : (structureAction H C (X ⊗ Y) h).asHom =
      (structureAction H C X h).asHom ⊗ₘ (structureAction H C Y h).asHom := by
    simp only [structureAction_asHom, tensorObj_iso, Iso.trans_hom,
      TrivialAction.actionTensorObjIso_hom, MonoidalCategory.tensorIso_hom]
    exact Category.id_comp _
  rw [forget_μ]
  exact (Category.comp_id _).trans (e.symm.trans (Category.id_comp _).symm)

/-- The functor `toAction` is monoidal, with identities as comparisons. -/
instance : (toAction H C).Monoidal :=
  (forget H C).toActionMonoidal (structureAction H C) (fun h _ _ f => (f.comm ⟨h⟩).symm)
    (structureAction_unit H C) (structureAction_tensor H C)

@[simp]
theorem toAction_ε_hom : (Functor.LaxMonoidal.ε (toAction H C)).hom = 𝟙 (𝟙_ C) :=
  ((forget H C).toActionMonoidal_ε_hom (structureAction H C)
    (fun h _ _ f => (f.comm ⟨h⟩).symm) (structureAction_unit H C)
    (structureAction_tensor H C)).trans (forget_ε (H := H) (C := C))

@[simp]
theorem toAction_η_hom : (Functor.OplaxMonoidal.η (toAction H C)).hom = 𝟙 (𝟙_ C) :=
  ((forget H C).toActionMonoidal_η_hom (structureAction H C)
    (fun h _ _ f => (f.comm ⟨h⟩).symm) (structureAction_unit H C)
    (structureAction_tensor H C)).trans (forget_η (H := H) (C := C))

@[simp]
theorem toAction_μ_hom (X Y : EquivariantObject H C) :
    (Functor.LaxMonoidal.μ (toAction H C) X Y).hom = 𝟙 (X.obj ⊗ Y.obj) :=
  ((forget H C).toActionMonoidal_μ_hom (structureAction H C)
    (fun h _ _ f => (f.comm ⟨h⟩).symm) (structureAction_unit H C)
    (structureAction_tensor H C) X Y).trans (forget_μ (H := H) (C := C) X Y)

@[simp]
theorem toAction_δ_hom (X Y : EquivariantObject H C) :
    (Functor.OplaxMonoidal.δ (toAction H C) X Y).hom = 𝟙 (X.obj ⊗ Y.obj) :=
  ((forget H C).toActionMonoidal_δ_hom (structureAction H C)
    (fun h _ _ f => (f.comm ⟨h⟩).symm) (structureAction_unit H C)
    (structureAction_tensor H C) X Y).trans (forget_δ (H := H) (C := C) X Y)

end Monoidal

section Group

variable (G : Type*) [Group G]

/-- An object with an action of a group `G` is an equivariant object of the trivial action. -/
-- The equivalence uses the underlying objects and morphisms by definition.
@[expose]
def ofAction : Action C G ⥤ EquivariantObject G C where
  obj V :=
    { obj := V.V
      iso := fun c => (V.ρAut c.as).asIso
      iso_tensor := fun c c' =>
        (congrArg End.asHom (V.ρ.map_mul c.as c'.as)).trans (Category.id_comp _).symm }
  map f :=
    { hom := f.hom
      comm := fun c => (f.comm c.as).symm }

/-- **Equivariant objects of the trivial action** of a group `G` are the objects of `C` with an
action of `G`. -/
-- The named functors inherit instances through the projections of this equivalence.
@[expose]
def equivAction : EquivariantObject G C ≌ Action C G where
  functor := toAction G C
  inverse := ofAction C G
  unitIso := NatIso.ofComponents
    (fun _ => isoMk (Iso.refl _) fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun _ => hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  counitIso := NatIso.ofComponents
    (fun _ => Action.mkIso (Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ => Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  functor_unitIso_comp _ := Action.hom_ext _ _ (Category.comp_id _)

variable {C G}

@[simp]
theorem _root_.Action.ofAction_obj_obj (V : Action C G) : ((ofAction C G).obj V).obj = V.V := (rfl)

@[simp]
theorem _root_.Action.ofAction_obj_iso_hom (V : Action C G) (g : G) :
    (((ofAction C G).obj V).iso ⟨g⟩).hom = (V.ρ g).asHom := (rfl)

@[simp]
theorem _root_.Action.ofAction_obj_iso_inv (V : Action C G) (g : G) :
    (((ofAction C G).obj V).iso ⟨g⟩).inv = (V.ρ g⁻¹).asHom := (rfl)

@[simp]
theorem _root_.Action.Hom.ofAction_map_hom {V W : Action C G} (f : V ⟶ W) :
    ((ofAction C G).map f).hom = f.hom := (rfl)

@[simp]
theorem equivAction_unitIso_hom_app_hom (X : EquivariantObject G C) :
    ((equivAction C G).unitIso.hom.app X).hom = 𝟙 X.obj := (rfl)

@[simp]
theorem equivAction_unitIso_inv_app_hom (X : EquivariantObject G C) :
    ((equivAction C G).unitIso.inv.app X).hom = 𝟙 X.obj := (rfl)

@[simp]
theorem _root_.Action.equivAction_counitIso_hom_app_hom (V : Action C G) :
    ((equivAction C G).counitIso.hom.app V).hom = 𝟙 V.V := (rfl)

@[simp]
theorem _root_.Action.equivAction_counitIso_inv_app_hom (V : Action C G) :
    ((equivAction C G).counitIso.inv.app V).hom = 𝟙 V.V := (rfl)

variable (C G)

@[simp]
theorem equivAction_functor : (equivAction C G).functor = toAction G C := (rfl)

@[simp]
theorem equivAction_inverse : (equivAction C G).inverse = ofAction C G := (rfl)

instance : (toAction G C).IsEquivalence :=
  inferInstanceAs (equivAction C G).functor.IsEquivalence

instance : (ofAction C G).IsEquivalence :=
  inferInstanceAs (equivAction C G).inverse.IsEquivalence

variable [MonoidalCategory C]

instance : (equivAction C G).functor.Monoidal := inferInstanceAs (toAction G C).Monoidal

noncomputable instance : (equivAction C G).inverse.Monoidal := (equivAction C G).inverseMonoidal

instance : (equivAction C G).IsMonoidal := inferInstance

noncomputable instance : (ofAction C G).Monoidal :=
  inferInstanceAs (equivAction C G).inverse.Monoidal

@[simp]
theorem ofAction_ε_hom : (LaxMonoidal.ε (ofAction C G)).hom = 𝟙 (𝟙_ C) := by
  have h := congrArg Action.Hom.hom
    (equivAction C G).functor_map_ε_inverse_comp_counitIso_hom_app
  simp only [Action.comp_hom, Action.equivAction_counitIso_hom_app_hom] at h
  -- The comparison instances depend on the functors, so simp cannot rewrite their projections.
  -- Unfold only the functor and inverse of the equivalence to toAction and ofAction.
  have h : ((toAction G C).map (LaxMonoidal.ε (ofAction C G))).hom ≫ 𝟙 (𝟙_ C) =
      (OplaxMonoidal.η (toAction G C)).hom := h
  simp only [toAction_map_hom] at h
  exact (Category.comp_id _).symm.trans (h.trans (toAction_η_hom G C))

@[simp]
theorem ofAction_η_hom : (OplaxMonoidal.η (ofAction C G)).hom = 𝟙 (𝟙_ C) := by
  have h : (LaxMonoidal.ε (ofAction C G)).hom ≫ (OplaxMonoidal.η (ofAction C G)).hom =
      𝟙 (𝟙_ C) := congrArg Hom.hom (Functor.Monoidal.ε_η (ofAction C G))
  simp only [ofAction_ε_hom] at h
  exact (Category.id_comp _).symm.trans h

variable {C G}

@[simp]
theorem _root_.Action.ofAction_μ_hom (V W : Action C G) :
    (LaxMonoidal.μ (ofAction C G) V W).hom = 𝟙 (V.V ⊗ W.V) := by
  have h := congrArg Action.Hom.hom
    ((equivAction C G).functor_map_μ_inverse_comp_counitIso_hom_app_tensor V W)
  simp only [Action.comp_hom, Action.tensorHom_hom, Action.equivAction_counitIso_hom_app_hom] at h
  -- The comparison instances depend on the functors, so simp cannot rewrite their projections.
  -- Unfold only the functor and inverse of the equivalence to toAction and ofAction.
  have h : ((toAction G C).map (LaxMonoidal.μ (ofAction C G) V W)).hom ≫ 𝟙 (V.V ⊗ W.V) =
      (OplaxMonoidal.δ (toAction G C) ((ofAction C G).obj V) ((ofAction C G).obj W)).hom ≫
        (𝟙 V.V ⊗ₘ 𝟙 W.V) := h
  simp only [toAction_map_hom, toAction_δ_hom] at h
  exact (Category.comp_id _).symm.trans
    (h.trans ((Category.id_comp _).trans (id_tensorHom_id V.V W.V)))

@[simp]
theorem _root_.Action.ofAction_δ_hom (V W : Action C G) :
    (OplaxMonoidal.δ (ofAction C G) V W).hom = 𝟙 (V.V ⊗ W.V) := by
  have h : (LaxMonoidal.μ (ofAction C G) V W).hom ≫
      (OplaxMonoidal.δ (ofAction C G) V W).hom = 𝟙 (V.V ⊗ W.V) :=
    congrArg Hom.hom (Functor.Monoidal.μ_δ (ofAction C G) V W)
  simp only [Action.ofAction_μ_hom] at h
  exact (Category.id_comp _).symm.trans h

end Group

end EquivariantObject

end TauCeti
