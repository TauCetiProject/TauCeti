/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Monoidal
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

* `TauCeti.TrivialAction.monoidalLeftAction`: the trivial action.
* `TauCeti.TrivialAction.tensorAction`: it is an action by monoidal functors.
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

namespace TrivialAction

variable (S C : Type*) [Category* S] [MonoidalCategory S] [Category* C]

-- The body is exposed: users of the action need that `s ⊙ₗ X` is `X` by definition.
/-- The **trivial action** of a monoidal category `S` on a category `C`: `s ⊙ₗ X = X`. -/
@[instance_reducible, expose]
def monoidalLeftAction : MonoidalLeftAction S C where
  actionObj _ X := X
  actionHomLeft _ X := 𝟙 X
  actionHomRight _ _ _ f := f
  actionHom _ g := g
  actionAssocIso _ _ X := Iso.refl X
  actionUnitIso X := Iso.refl X

attribute [scoped instance] monoidalLeftAction

variable {S C}

@[simp]
theorem actionObj_eq (s : S) (X : C) : s ⊙ₗ X = X := rfl

@[simp]
theorem actionHomRight_eq (s : S) {X Y : C} (f : X ⟶ Y) : s ⊴ₗ f = f := rfl

@[simp]
theorem actionHomLeft_eq {s t : S} (f : s ⟶ t) (X : C) : f ⊵ₗ X = 𝟙 X := rfl

@[simp]
theorem actionAssocIso_eq (s t : S) (X : C) : αₗ s t X = Iso.refl X := rfl

@[simp]
theorem actionUnitIso_eq (X : C) : (λₗ X : 𝟙_ S ⊙ₗ X ≅ X) = Iso.refl X := rfl

variable [MonoidalCategory C]

/-- The functors of the trivial action are monoidal: each of them is the identity functor. -/
instance monoidalActionLeft (s : S) : (actionLeft C s).Monoidal :=
  inferInstanceAs (𝟭 C).Monoidal

/-- The trivial action is an action by monoidal functors. -/
instance tensorAction : TensorAction S C where
  monoidal := monoidalActionLeft
  isMonoidal_map _ := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C)))
  isMonoidal_assoc s t :=
    { unit := by
        -- All comparisons and all components of the associator are identities.
        rw [actionLeftTensorIso_hom_app]
        rfl
      tensor := fun X Y => by
        simp only [actionLeftTensorIso_hom_app]
        -- State the identity comparisons of the two action functors as identities.
        change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)
        simp }

/-- The unit comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorUnitIso_hom (s : S) : (TensorAction.actionTensorUnitIso C s).hom =
    𝟙 (𝟙_ C) := by
  rw [TensorAction.actionTensorUnitIso_hom]
  rfl

/-- The tensor comparison of the trivial action is the identity. -/
@[simp]
theorem actionTensorObjIso_hom (s : S) (X Y : C) :
    (TensorAction.actionTensorObjIso s X Y).hom = 𝟙 (X ⊗ Y) := by
  rw [TensorAction.actionTensorObjIso_hom]
  rfl

end TrivialAction

namespace EquivariantObject

open scoped TrivialAction

variable (H : Type*) [Monoid H] (C : Type*) [Category* C]

/-- The functor from equivariant objects of the trivial action to objects with an action: the
element `h` of `H` acts by the equivariant structure at `h`. -/
@[expose]
def toAction : EquivariantObject H C ⥤ Action C H where
  obj X :=
    { V := X.obj
      ρ :=
        { toFun := fun h => End.of (X := X.obj) (show X.obj ⟶ X.obj from (X.iso ⟨h⟩).hom)
          map_one' := End.ext (congrArg Iso.hom X.iso_unit)
          map_mul' := fun h h' =>
            End.ext ((X.iso_tensor ⟨h⟩ ⟨h'⟩).trans (Category.id_comp _)) } }
  map f :=
    { hom := f.hom
      comm := fun h => (f.comm ⟨h⟩).symm }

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

/-- The functor `toAction` is monoidal, with identities as comparisons. -/
instance : (toAction H C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl (𝟙_ C)) fun h => by
        dsimp
        simp
        rfl
      μIso := fun X Y => Action.mkIso (Iso.refl (X.obj ⊗ Y.obj)) fun h => by
        -- The twists of the tensor product in `Action C H` and in `EquivariantObject H C`.
        change ((X.iso ⟨h⟩).hom ⊗ₘ (Y.iso ⟨h⟩).hom) ≫ 𝟙 (X.obj ⊗ Y.obj) =
          𝟙 (X.obj ⊗ Y.obj) ≫ (TensorAction.actionTensorObjIso (⟨h⟩ : Discrete H) X.obj Y.obj).hom ≫
            ((X.iso ⟨h⟩).hom ⊗ₘ (Y.iso ⟨h⟩).hom)
        rw [TrivialAction.actionTensorObjIso_hom]
        exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
      μIso_hom_natural_left := fun _ _ =>
        Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ _ =>
        Action.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => Action.hom_ext _ _ <| by
        simp only [Action.comp_hom, toAction_map_hom,
          Action.whiskerLeft_hom, Action.whiskerRight_hom,
          Action.associator_hom_hom, associator_hom_hom]
        exact Functor.LaxMonoidal.associativity (𝟭 C) X.obj Y.obj Z.obj
      left_unitality := fun X => Action.hom_ext _ _ <| by
        simp only [Action.comp_hom, toAction_map_hom,
          Action.whiskerRight_hom, Action.leftUnitor_hom_hom, leftUnitor_hom_hom]
        exact Functor.LaxMonoidal.left_unitality (𝟭 C) X.obj
      right_unitality := fun X => Action.hom_ext _ _ <| by
        simp only [Action.comp_hom, toAction_map_hom,
          Action.whiskerLeft_hom, Action.rightUnitor_hom_hom, rightUnitor_hom_hom]
        exact Functor.LaxMonoidal.right_unitality (𝟭 C) X.obj }

@[simp]
theorem toAction_ε_hom : (Functor.LaxMonoidal.ε (toAction H C)).hom = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem toAction_η_hom : (Functor.OplaxMonoidal.η (toAction H C)).hom = 𝟙 (𝟙_ C) := (rfl)

@[simp]
theorem toAction_μ_hom (X Y : EquivariantObject H C) :
    (Functor.LaxMonoidal.μ (toAction H C) X Y).hom = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

@[simp]
theorem toAction_δ_hom (X Y : EquivariantObject H C) :
    (Functor.OplaxMonoidal.δ (toAction H C) X Y).hom = 𝟙 (X.obj ⊗ Y.obj) := (rfl)

end Monoidal

section Group

variable (G : Type*) [Group G]

/-- An object with an action of a group `G` is an equivariant object of the trivial action. -/
@[expose]
def ofAction : Action C G ⥤ EquivariantObject G C where
  obj V :=
    { obj := V.V
      iso := fun c =>
        { hom := (V.ρ c.as).asHom
          inv := (V.ρ c.as⁻¹).asHom
          hom_inv_id := congrArg End.asHom
            ((V.ρ.map_mul c.as⁻¹ c.as).symm.trans (by rw [inv_mul_cancel, map_one]; rfl))
          inv_hom_id := congrArg End.asHom
            ((V.ρ.map_mul c.as c.as⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]; rfl)) }
      iso_tensor := fun c c' =>
        (congrArg End.asHom (V.ρ.map_mul c.as c'.as)).trans (Category.id_comp _).symm }
  map f :=
    { hom := f.hom
      comm := fun c => (f.comm c.as).symm }

/-- **Equivariant objects of the trivial action** of a group `G` are the objects of `C` with an
action of `G`. -/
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
theorem ofAction_obj_obj (V : Action C G) : ((ofAction C G).obj V).obj = V.V := (rfl)

@[simp]
theorem ofAction_obj_iso_hom (V : Action C G) (g : G) :
    (((ofAction C G).obj V).iso ⟨g⟩).hom = (V.ρ g).asHom := (rfl)

@[simp]
theorem ofAction_map_hom {V W : Action C G} (f : V ⟶ W) : ((ofAction C G).map f).hom = f.hom :=
  (rfl)

variable (C G)

@[simp]
theorem equivAction_functor : (equivAction C G).functor = toAction G C := (rfl)

@[simp]
theorem equivAction_inverse : (equivAction C G).inverse = ofAction C G := (rfl)

variable [MonoidalCategory C]

instance : (equivAction C G).functor.Monoidal := inferInstanceAs (toAction G C).Monoidal

noncomputable instance : (equivAction C G).inverse.Monoidal := (equivAction C G).inverseMonoidal

instance : (equivAction C G).IsMonoidal := inferInstance

end Group

end EquivariantObject

end TauCeti
