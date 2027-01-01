/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic

/-!
# Modules over an equivariant algebra

Let a monoid `H` act on a monoidal category `C` by monoidal functors, and let `A` be a monoid
object in the category `C^H` of equivariant objects. The underlying object of `A` is a monoid
object in `C`. The action of `H` on `C` then induces an action on the category of `A`-modules in
`C`: an element `c` sends a module `M` to `c ⊙ₗ M`, on which `A` acts through the inverse of the
isomorphism `c ⊙ₗ A ≅ A`. The equivariant objects of this action are the modules over `A` in the
monoidal category `C^H`.

## Main definitions

* `TauCeti.EquivariantObject.actionMod`: the functor `M ↦ c ⊙ₗ M` on the `A`-modules in `C`.
* `TauCeti.EquivariantObject.instMonoidalLeftActionMod`: the induced action of `H` on the
  category of `A`-modules in `C`.
* `TauCeti.EquivariantObject.modEquivalence`: the equivalence between the modules over `A` in
  `C^H` and the equivariant objects in the category of `A`-modules in `C`.

## Main results

* `TauCeti.EquivariantObject.actionMod_obj_smul`: the action of `A` on `c ⊙ₗ M`.
* `TauCeti.EquivariantObject.actionSMul_comp_eq_iff`: a morphism `c ⊙ₗ M ⟶ N` of `C` is `A`-linear
  if and only if it is compatible with the two actions of `A` and the isomorphism `c ⊙ₗ A ≅ A`.

## References

* V. Drinfeld, S. Gelaki, D. Nikshych, V. Ostrik, *On braided fusion categories I*, Selecta Math.
  16 (2010), §4.2.4.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor MonObj
open scoped Obj

namespace TauCeti.EquivariantObject

open TensorAction

variable {H C : Type*} [Monoid H] [Category* C] [MonoidalCategory C]
  [MonoidalLeftAction (Discrete H) C] [TensorAction (Discrete H) C]

section Obj

variable (A : EquivariantObject H C) [MonObj A]

/-- The underlying object of a monoid object in the category of equivariant objects is a monoid
object. -/
instance instMonObjObj : MonObj A.obj where
  one := η[A].hom
  mul := μ[A].hom
  one_mul := congrArg Hom.hom (MonObj.one_mul A)
  mul_one := congrArg Hom.hom (MonObj.mul_one A)
  mul_assoc := congrArg Hom.hom (MonObj.mul_assoc A)

/-- The unit of the underlying monoid object. -/
@[simp]
theorem one_hom : η[A].hom = η[A.obj] := rfl

/-- The multiplication of the underlying monoid object. -/
@[simp]
theorem mul_hom : μ[A].hom = μ[A.obj] := rfl

/-- The underlying object of a module over `A` in the category of equivariant objects is a module
over the underlying monoid object of `A`. -/
instance instModObjObj (X : EquivariantObject H C) [ModObj A X] : ModObj A.obj X.obj where
  smul := γ[A, X].hom
  one_smul := congrArg Hom.hom (ModObj.one_smul (M := A) X)
  mul_smul := congrArg Hom.hom (ModObj.mul_smul (M := A) X)

/-- The action on the underlying module object. -/
@[simp]
theorem smul_hom (X : EquivariantObject H C) [ModObj A X] :
    γ[A, X].hom = γ[A.obj, X.obj] := rfl

/-- The isomorphism `c ⊙ₗ A ≅ A` of an equivariant monoid object is a morphism of monoid
objects. -/
instance isMonHom_iso_hom (c : Discrete H) :
    IsMonHom (M := (actionLeft C c).obj A.obj) (A.iso c).hom where
  one_hom := by
    have h : (actionLeft C c).map η[A.obj] ≫ (A.iso c).hom =
        OplaxMonoidal.η (actionLeft C c) ≫ η[A.obj] := by
      have k := η[A].comm c
      rw [tensorUnit_iso, one_hom, actionTensorUnitIso_hom] at k
      exact k
    refine Eq.trans ?_ ((congrArg (LaxMonoidal.ε (actionLeft C c) ≫ ·) h).trans
      (Monoidal.ε_η_assoc _ _))
    rw [Functor.obj.η_def]
    exact Category.assoc _ _ _
  mul_hom := by
    have h : (actionLeft C c).map μ[A.obj] ≫ (A.iso c).hom =
        OplaxMonoidal.δ (actionLeft C c) A.obj A.obj ≫
          ((A.iso c).hom ⊗ₘ (A.iso c).hom) ≫ μ[A.obj] := by
      have k := μ[A].comm c
      rw [tensorObj_iso, mul_hom, Iso.trans_hom, tensorIso_hom, actionTensorObjIso_hom] at k
      exact k.trans (Category.assoc _ _ _)
    refine Eq.trans ?_ ((congrArg (LaxMonoidal.μ (actionLeft C c) A.obj A.obj ≫ ·) h).trans
      (Monoidal.μ_δ_assoc _ _ _ _))
    rw [Functor.obj.μ_def]
    exact Category.assoc _ _ _

/-- The inverse of the isomorphism `c ⊙ₗ A ≅ A` is a morphism of monoid objects. -/
instance isMonHom_iso_inv (c : Discrete H) :
    IsMonHom (N := (actionLeft C c).obj A.obj) (A.iso c).inv :=
  let e : (actionLeft C c).obj A.obj ≅ A.obj := A.iso c
  have : IsMonHom e.hom := isMonHom_iso_hom A c
  inferInstanceAs (IsMonHom e.inv)

variable {A}

/-- The underlying morphism of a morphism of monoid objects is a morphism of monoid objects. -/
instance isMonHom_hom {B : EquivariantObject H C} [MonObj B] (f : A ⟶ B) [IsMonHom f] :
    IsMonHom f.hom where
  one_hom := congrArg Hom.hom (IsMonHom.one_hom f)
  mul_hom := congrArg Hom.hom (IsMonHom.mul_hom f)

/-- The underlying morphism of a linear morphism is linear. -/
instance isModHom_hom {X Y : EquivariantObject H C} [ModObj A X] [ModObj A Y] (f : X ⟶ Y)
    [IsModHom A f] : IsModHom A.obj f.hom where
  smul_hom := congrArg Hom.hom (IsModHom.smul_hom (A := A) (f := f))

end Obj

section ActionSMul

variable {A : EquivariantObject H C}

variable (A) in
/-- For a morphism `s : A ⊗ X ⟶ X` of `C`, for example an action of `A` on `X`, the morphism
`A ⊗ (c ⊙ₗ X) ⟶ c ⊙ₗ X` which is the image of `s` under `c`, after the inverse of `c ⊙ₗ A ≅ A`. -/
def actionSMul (c : Discrete H) {X : C} (s : A.obj ⊗ X ⟶ X) : A.obj ⊗ (c ⊙ₗ X) ⟶ c ⊙ₗ X :=
  (A.iso c).inv ▷ (c ⊙ₗ X) ≫ (actionTensorObjIso c A.obj X).inv ≫ c ⊴ₗ s

/-- The formula for `TauCeti.EquivariantObject.actionSMul`. -/
theorem actionSMul_def (c : Discrete H) {X : C} (s : A.obj ⊗ X ⟶ X) :
    actionSMul A c s =
      (A.iso c).inv ▷ (c ⊙ₗ X) ≫ (actionTensorObjIso c A.obj X).inv ≫ c ⊴ₗ s :=
  (rfl)

/-- The morphism `actionSMul A c s`, precomposed with the isomorphism
`c ⊙ₗ (A ⊗ X) ≅ A ⊗ (c ⊙ₗ X)`, is the image of `s` under `c`. -/
@[reassoc]
theorem iso_hom_whiskerRight_comp_actionSMul (c : Discrete H) {X : C} (s : A.obj ⊗ X ⟶ X) :
    (actionTensorObjIso c A.obj X).hom ≫ (A.iso c).hom ▷ (c ⊙ₗ X) ≫ actionSMul A c s =
      c ⊴ₗ s := by
  rw [actionSMul_def, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- A morphism `f : c ⊙ₗ X ⟶ Y` of `C` is linear for the actions `actionSMul A c s` and `t` of `A`
if and only if it is compatible with `s`, `t` and the isomorphism `c ⊙ₗ A ≅ A`. -/
theorem actionSMul_comp_eq_iff {c : Discrete H} {X Y : C} (s : A.obj ⊗ X ⟶ X) (t : A.obj ⊗ Y ⟶ Y)
    (f : c ⊙ₗ X ⟶ Y) :
    actionSMul A c s ≫ f = A.obj ◁ f ≫ t ↔
      c ⊴ₗ s ≫ f = (actionTensorObjIso c A.obj X).hom ≫ ((A.iso c).hom ⊗ₘ f) ≫ t := by
  rw [← cancel_epi ((A.iso c).hom ▷ (c ⊙ₗ X)), ← cancel_epi (actionTensorObjIso c A.obj X).hom,
    iso_hom_whiskerRight_comp_actionSMul_assoc, tensorHom_def, Category.assoc]

/-- For an equivariant object `X`, a morphism `s : A ⊗ X ⟶ X` of `C` is a morphism of equivariant
objects if and only if the isomorphisms `c ⊙ₗ X ≅ X` are linear for `actionSMul A c s` and `s`. -/
theorem actionSMul_comp_iso_hom_iff (X : EquivariantObject H C) (c : Discrete H)
    (s : A.obj ⊗ X.obj ⟶ X.obj) :
    actionSMul A c s ≫ (X.iso c).hom = A.obj ◁ (X.iso c).hom ≫ s ↔
      c ⊴ₗ s ≫ (X.iso c).hom = ((A ⊗ X).iso c).hom ≫ s := by
  rw [actionSMul_comp_eq_iff, tensorObj_iso, Iso.trans_hom, tensorIso_hom, Category.assoc]

/-- A morphism of `Discrete H` acts by a linear morphism. -/
theorem actionSMul_comp_actionHomLeft {c c' : Discrete H} (f : c ⟶ c') {X : C}
    (s : A.obj ⊗ X ⟶ X) :
    actionSMul A c s ≫ f ⊵ₗ X = A.obj ◁ (f ⊵ₗ X) ≫ actionSMul A c' s := by
  rw [actionSMul_comp_eq_iff, action_exchange f s, ← iso_hom_whiskerRight_comp_actionSMul c' s,
    actionTensorObjIso_hom_naturality_left_assoc, ← A.iso_naturality f, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The associator of the action on `C` is linear. -/
theorem actionSMul_comp_actionAssocIso_hom (c c' : Discrete H) {X : C} (s : A.obj ⊗ X ⟶ X) :
    actionSMul A (c ⊗ c') s ≫ (αₗ c c' X).hom =
      A.obj ◁ (αₗ c c' X).hom ≫ actionSMul A c (actionSMul A c' s) := by
  have h := actionTensorObjIso_hom_naturality c (A.iso c').hom (𝟙 (c' ⊙ₗ X))
  rw [tensorHom_id, actionHomRight_id, tensorHom_id] at h
  have h' : (c ⊗ c') ⊴ₗ s ≫ (αₗ c c' X).hom = (αₗ c c' (A.obj ⊗ X)).hom ≫ c ⊴ₗ c' ⊴ₗ s := by
    rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [actionSMul_comp_eq_iff, h', ← iso_hom_whiskerRight_comp_actionSMul c' s,
    actionHomRight_comp, actionHomRight_comp,
    ← iso_hom_whiskerRight_comp_actionSMul c (actionSMul A c' s), reassoc_of% h,
    ← actionTensorObjIso_hom_tensor_assoc, A.iso_tensor, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.comp_id, Category.assoc]

/-- The unitor of the action on `C` is linear. -/
theorem actionSMul_comp_actionUnitIso_hom {X : C} (s : A.obj ⊗ X ⟶ X) :
    actionSMul A (𝟙_ (Discrete H)) s ≫ (λₗ X).hom = A.obj ◁ (λₗ X).hom ≫ s := by
  rw [actionSMul_comp_eq_iff, A.iso_unit, actionTensorObjIso_hom_unit_assoc]
  exact (actionUnitIso_hom_naturality (C := Discrete H) s).symm

end ActionSMul

variable {A : EquivariantObject H C} [MonObj A]

variable (A) in
/-- The functor `M ↦ c ⊙ₗ M` on the modules over the underlying monoid object of `A`: the functor
`c ⊙ₗ -` on module objects, followed by the restriction of scalars along the inverse of
`c ⊙ₗ A ≅ A`. The body is exposed, because the underlying object is `c ⊙ₗ M.X` by definition. -/
@[expose]
def actionMod (c : Discrete H) : Mod C A.obj ⥤ Mod C A.obj :=
  (actionLeft C c).mapMod A.obj ⋙
    Mod.comap (A := A.obj) (B := (actionLeft C c).obj A.obj) (A.iso c).inv

/-- The underlying object of `c ⊙ₗ M`. -/
@[simp]
theorem actionMod_obj_X (c : Discrete H) (M : Mod C A.obj) :
    ((actionMod A c).obj M).X = c ⊙ₗ M.X := rfl

/-- The underlying morphism of `c ⊴ₗ f`. -/
@[simp]
theorem actionMod_map_hom (c : Discrete H) {M N : Mod C A.obj} (f : M ⟶ N) :
    ((actionMod A c).map f).hom = c ⊴ₗ f.hom := rfl

/-- The action of `A` on `c ⊙ₗ M`. -/
@[simp]
theorem actionMod_obj_smul (c : Discrete H) (M : Mod C A.obj) :
    γ[A.obj, ((actionMod A c).obj M).X] = actionSMul A c γ[A.obj, M.X] := by
  -- The module `(Mod.comap f).obj N` carries `Mod.scalarRestriction f N.X` by definition, so
  -- this lemma gives its action.
  have h := Mod.scalarRestriction_smul (A := A.obj) (B := (actionLeft C c).obj A.obj)
    (A.iso c).inv (((actionLeft C c).mapMod A.obj).obj M).X
  rw [actionSMul_def, actionTensorObjIso_inv]
  exact h.trans (congrArg ((A.iso c).inv ▷ (c ⊙ₗ M.X) ≫ ·) ((actionLeft C c).mapMod_obj_smul _ M))

/-- A morphism of `Discrete H` acts by a linear morphism on the modules over the underlying monoid
object of `A`. The body is exposed, because the action on morphisms is defined by it. -/
@[expose, simps!]
def actionModHomLeft {c c' : Discrete H} (f : c ⟶ c') (M : Mod C A.obj) :
    (actionMod A c).obj M ⟶ (actionMod A c').obj M :=
  .mk' (f ⊵ₗ M.X) <| by
    rw [actionMod_obj_smul, actionMod_obj_smul]
    exact actionSMul_comp_actionHomLeft f γ[A.obj, M.X]

/-- The associator `(c ⊗ c') ⊙ₗ M ≅ c ⊙ₗ (c' ⊙ₗ M)` as an isomorphism of modules. -/
def actionModAssocIso (c c' : Discrete H) (M : Mod C A.obj) :
    (actionMod A (c ⊗ c')).obj M ≅ (actionMod A c).obj ((actionMod A c').obj M) :=
  Mod.mkIso (αₗ c c' M.X) <| by
    rw [actionMod_obj_smul, actionMod_obj_smul, actionMod_obj_smul]
    exact actionSMul_comp_actionAssocIso_hom c c' γ[A.obj, M.X]

/-- The underlying morphism of `actionModAssocIso`. -/
@[simp]
theorem actionModAssocIso_hom_hom (c c' : Discrete H) (M : Mod C A.obj) :
    (actionModAssocIso c c' M).hom.hom = (αₗ c c' M.X).hom :=
  Mod.mkIso_hom_hom _ _

/-- The underlying morphism of the inverse of `actionModAssocIso`. -/
@[simp]
theorem actionModAssocIso_inv_hom (c c' : Discrete H) (M : Mod C A.obj) :
    (actionModAssocIso c c' M).inv.hom = (αₗ c c' M.X).inv :=
  Mod.mkIso_inv_hom _ _

/-- The unitor `𝟙_ ⊙ₗ M ≅ M` as an isomorphism of modules. -/
def actionModUnitIso (M : Mod C A.obj) : (actionMod A (𝟙_ (Discrete H))).obj M ≅ M :=
  Mod.mkIso (λₗ M.X) <| by
    rw [actionMod_obj_smul]
    exact actionSMul_comp_actionUnitIso_hom γ[A.obj, M.X]

/-- The underlying morphism of `actionModUnitIso`. -/
@[simp]
theorem actionModUnitIso_hom_hom (M : Mod C A.obj) :
    (actionModUnitIso M).hom.hom = (actionUnitIso (C := Discrete H) M.X).hom :=
  Mod.mkIso_hom_hom _ _

/-- The underlying morphism of the inverse of `actionModUnitIso`. -/
@[simp]
theorem actionModUnitIso_inv_hom (M : Mod C A.obj) :
    (actionModUnitIso M).inv.hom = (actionUnitIso (C := Discrete H) M.X).inv :=
  Mod.mkIso_inv_hom _ _

/-- **The induced action on modules over an equivariant algebra.** An action of `H` on `C` by
monoidal functors induces an action of `H` on the category of modules over the underlying monoid
object of an equivariant monoid object `A`. The underlying objects and morphisms are those of the
action on `C`. -/
instance instMonoidalLeftActionMod : MonoidalLeftAction (Discrete H) (Mod C A.obj) where
  actionObj c M := (actionMod A c).obj M
  actionHomLeft f M := actionModHomLeft f M
  actionHomRight c _ _ f := (actionMod A c).map f
  actionHom {_ c'} {M _} f g := actionModHomLeft f M ≫ (actionMod A c').map g
  actionAssocIso c c' M := actionModAssocIso c c' M
  actionUnitIso M := actionModUnitIso M
  actionHom_def _ _ := rfl
  actionHomRight_id c M := (actionMod A c).map_id M
  id_actionHomLeft c M := Mod.hom_ext _ _ (id_actionHomLeft c M.X)
  actionHom_comp f₁ f₂ g₁ g₂ := Mod.hom_ext _ _ <| by
    have k := actionHom_comp f₁ f₂ g₁.hom g₂.hom
    simp only [actionHom_def] at k
    exact k
  actionAssocIso_hom_naturality f g h := Mod.hom_ext _ _ <| by
    have k := actionAssocIso_hom_naturality f g h.hom
    simp only [actionHom_def] at k
    simp only [Mod.comp_hom', actionModAssocIso_hom_hom]
    exact k
  actionUnitIso_hom_naturality f := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionModUnitIso_hom_hom]
    exact actionUnitIso_hom_naturality (C := Discrete H) f.hom
  whiskerLeft_actionHomLeft c _ _ f M := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionModAssocIso_hom_hom, actionModAssocIso_inv_hom]
    exact whiskerLeft_actionHomLeft c f M.X
  whiskerRight_actionHomLeft c f M := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionModAssocIso_hom_hom, actionModAssocIso_inv_hom]
    exact whiskerRight_actionHomLeft c f M.X
  associator_actionHom c₁ c₂ c₃ M := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionMod_map_hom, actionModAssocIso_hom_hom]
    exact associator_actionHom c₁ c₂ c₃ M.X
  leftUnitor_actionHom c M := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionModAssocIso_hom_hom, actionModUnitIso_hom_hom]
    exact leftUnitor_actionHom c M.X
  rightUnitor_actionHom c M := Mod.hom_ext _ _ <| by
    simp only [Mod.comp_hom', actionMod_map_hom, actionModAssocIso_hom_hom,
      actionModUnitIso_hom_hom]
    exact rightUnitor_actionHom c M.X

section Underlying

variable (c c' : Discrete H) (M : Mod C A.obj)

/-- The underlying object of `c ⊙ₗ M` for the induced action. -/
@[simp]
theorem actionObj_mod_X : (c ⊙ₗ M).X = c ⊙ₗ M.X := rfl

/-- The action of `A` on `c ⊙ₗ M` for the induced action. -/
@[simp]
theorem actionObj_mod_smul : γ[A.obj, (c ⊙ₗ M).X] = actionSMul A c γ[A.obj, M.X] :=
  actionMod_obj_smul c M

/-- The underlying morphism of `c ⊴ₗ f` for the induced action. -/
@[simp]
theorem actionHomRight_mod_hom {M N : Mod C A.obj} (f : M ⟶ N) :
    (c ⊴ₗ f).hom = c ⊴ₗ f.hom := rfl

variable {c c'} in
/-- The underlying morphism of `f ⊵ₗ M` for the induced action. -/
@[simp]
theorem actionHomLeft_mod_hom (f : c ⟶ c') : (f ⊵ₗ M).hom = f ⊵ₗ M.X := rfl

/-- The underlying morphism of the associator of the induced action. -/
@[simp]
theorem actionAssocIso_mod_hom_hom : (αₗ c c' M).hom.hom = (αₗ c c' M.X).hom :=
  actionModAssocIso_hom_hom c c' M

/-- The underlying morphism of the inverse associator of the induced action. -/
@[simp]
theorem actionAssocIso_mod_inv_hom : (αₗ c c' M).inv.hom = (αₗ c c' M.X).inv :=
  actionModAssocIso_inv_hom c c' M

/-- The underlying morphism of the unitor of the induced action. -/
@[simp]
theorem actionUnitIso_mod_hom_hom :
    (actionUnitIso (C := Discrete H) M).hom.hom = (actionUnitIso (C := Discrete H) M.X).hom :=
  actionModUnitIso_hom_hom M

/-- The underlying morphism of the inverse unitor of the induced action. -/
@[simp]
theorem actionUnitIso_mod_inv_hom :
    (actionUnitIso (C := Discrete H) M).inv.hom = (actionUnitIso (C := Discrete H) M.X).inv :=
  actionModUnitIso_inv_hom M

end Underlying

variable (A)

/-- For a module `X` over `A` in the category of equivariant objects, the isomorphism
`c ⊙ₗ X ≅ X` as an isomorphism of modules over the underlying monoid object of `A`. -/
def isoMod (X : Mod (EquivariantObject H C) A) (c : Discrete H) :
    c ⊙ₗ (⟨X.X.obj⟩ : Mod C A.obj) ≅ ⟨X.X.obj⟩ :=
  Mod.mkIso (X.X.iso c) <| by
    rw [actionObj_mod_smul]
    exact (actionSMul_comp_iso_hom_iff X.X c γ[A.obj, X.X.obj]).2 (γ[A, X.X].comm c)

/-- The underlying morphism of `isoMod`. -/
@[simp]
theorem isoMod_hom_hom (X : Mod (EquivariantObject H C) A) (c : Discrete H) :
    (isoMod A X c).hom.hom = (X.X.iso c).hom :=
  Mod.mkIso_hom_hom _ _

/-- The underlying morphism of the inverse of `isoMod`. -/
@[simp]
theorem isoMod_inv_hom (X : Mod (EquivariantObject H C) A) (c : Discrete H) :
    (isoMod A X c).inv.hom = (X.X.iso c).inv :=
  Mod.mkIso_inv_hom _ _

/-- A module over `A` in the category of equivariant objects, as an equivariant object in the
category of modules over the underlying monoid object of `A`. The body is exposed, because the
underlying object does not change. -/
@[expose, simps]
def ofMod : Mod (EquivariantObject H C) A ⥤ EquivariantObject H (Mod C A.obj) where
  obj X :=
    { obj := ⟨X.X.obj⟩
      iso c := isoMod A X c
      iso_tensor c c' := Mod.hom_ext _ _ <| by
        simp only [Mod.comp_hom', isoMod_hom_hom, actionAssocIso_mod_hom_hom,
          actionHomRight_mod_hom]
        exact X.X.iso_tensor c c' }
  map f :=
    { hom := ⟨f.hom.hom⟩
      comm c := Mod.hom_ext _ _ <| by
        simp only [Mod.comp_hom', isoMod_hom_hom, actionHomRight_mod_hom]
        exact f.hom.comm c }

/-- An equivariant object in the category of modules over the underlying monoid object of `A`, as
a module over `A` in the category of equivariant objects. The body is exposed, because the
underlying object does not change. -/
@[expose, simps]
def toMod : EquivariantObject H (Mod C A.obj) ⥤ Mod (EquivariantObject H C) A where
  obj X :=
    letI Y : EquivariantObject H C :=
      { obj := X.obj.X
        iso c := (Mod.forget A.obj).mapIso (X.iso c)
        iso_tensor c c' := by
          have h := congrArg Mod.Hom.hom (X.iso_tensor c c')
          simp only [Mod.comp_hom', actionAssocIso_mod_hom_hom, actionHomRight_mod_hom] at h
          exact h }
    { X := Y
      mod :=
        { smul :=
            { hom := γ[A.obj, X.obj.X]
              comm c := (actionSMul_comp_iso_hom_iff Y c γ[A.obj, X.obj.X]).1 <| by
                have h : γ[A.obj, (c ⊙ₗ X.obj).X] ≫ (X.iso c).hom.hom =
                    A.obj ◁ (X.iso c).hom.hom ≫ γ[A.obj, X.obj.X] :=
                  (X.iso c).hom.isModHom.smul_hom
                rw [actionObj_mod_smul] at h
                exact h }
          one_smul := hom_ext (ModObj.one_smul (M := A.obj) X.obj.X)
          mul_smul := hom_ext (ModObj.mul_smul (M := A.obj) X.obj.X) } }
  map f := .mk' { hom := f.hom.hom, comm c := congrArg Mod.Hom.hom (f.comm c) }
    (hom_ext (IsModHom.smul_hom (A := A.obj) (f := f.hom.hom)))

/-- The unit of `TauCeti.EquivariantObject.modEquivalence`: a module `X` over `A` is isomorphic to
the module that `ofMod` and `toMod` give, by the identity of the underlying object. -/
def modUnitIso (X : Mod (EquivariantObject H C) A) : X ≅ (toMod A).obj ((ofMod A).obj X) :=
  Mod.mkIso
    (isoMk (Y := ((toMod A).obj ((ofMod A).obj X)).X) (Iso.refl X.X.obj) fun c ↦
      ((congrArg (· ≫ (isoMod A X c).hom.hom) (actionHomRight_id c X.X.obj)).trans
        (Category.id_comp _)).trans ((isoMod_hom_hom A X c).trans (Category.comp_id _).symm))
    (hom_ext <| by
      have h : γ[A.obj, X.X.obj] ≫ 𝟙 X.X.obj = A.obj ◁ 𝟙 X.X.obj ≫ γ[A.obj, X.X.obj] := by
        rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact h)

/-- The underlying morphism of `modUnitIso` is the identity. -/
@[simp]
theorem modUnitIso_hom_hom_hom (X : Mod (EquivariantObject H C) A) :
    (modUnitIso A X).hom.hom.hom = 𝟙 X.X.obj := by
  rw [modUnitIso, Mod.mkIso_hom_hom]
  -- The underlying morphism of `isoMk (Iso.refl X.X.obj)` is the identity by definition.
  rfl

/-- The underlying morphism of the inverse of `modUnitIso` is the identity. -/
@[simp]
theorem modUnitIso_inv_hom_hom (X : Mod (EquivariantObject H C) A) :
    (modUnitIso A X).inv.hom.hom = 𝟙 X.X.obj := by
  rw [modUnitIso, Mod.mkIso_inv_hom]
  -- The underlying morphism of `isoMk (Iso.refl X.X.obj)` is the identity by definition.
  rfl

/-- The counit of `TauCeti.EquivariantObject.modEquivalence`: `toMod` and `ofMod` do not change an
equivariant object `Y`, up to the identity of the underlying module. -/
def modCounitIso (Y : EquivariantObject H (Mod C A.obj)) : (ofMod A).obj ((toMod A).obj Y) ≅ Y :=
  isoMk (X := (ofMod A).obj ((toMod A).obj Y)) (Iso.refl Y.obj) fun c ↦ Mod.hom_ext _ _ <|
    ((congrArg (· ≫ (Y.iso c).hom.hom) (actionHomRight_id c Y.obj.X)).trans
      (Category.id_comp _)).trans
        ((isoMod_hom_hom A ((toMod A).obj Y) c).symm.trans (Category.comp_id _).symm)

/-- The underlying morphism of `modCounitIso` is the identity. -/
@[simp]
theorem modCounitIso_hom_hom_hom (Y : EquivariantObject H (Mod C A.obj)) :
    (modCounitIso A Y).hom.hom.hom = 𝟙 Y.obj.X :=
  (rfl)

/-- The underlying morphism of the inverse of `modCounitIso` is the identity. -/
@[simp]
theorem modCounitIso_inv_hom_hom (Y : EquivariantObject H (Mod C A.obj)) :
    (modCounitIso A Y).inv.hom.hom = 𝟙 Y.obj.X :=
  (rfl)

/-- **Equivariant modules are modules over the equivariant algebra.** For a monoid object `A` in
the category of equivariant objects of `C`, the modules over `A` in this category are the
equivariant objects in the category of modules over the underlying monoid object of `A`. The body
is exposed, because the lemmas on the unit and the counit use that the composites of the two
functors do not change the underlying objects. -/
@[expose, simps functor inverse]
def modEquivalence : Mod (EquivariantObject H C) A ≌ EquivariantObject H (Mod C A.obj) where
  functor := ofMod A
  inverse := toMod A
  unitIso := NatIso.ofComponents (modUnitIso A) fun {X Y} f ↦ Mod.hom_ext _ _ <| hom_ext <|
    ((congrArg (f.hom.hom ≫ ·) (modUnitIso_hom_hom_hom A Y)).trans (Category.comp_id _)).trans
      ((congrArg (· ≫ f.hom.hom) (modUnitIso_hom_hom_hom A X)).trans (Category.id_comp _)).symm
  counitIso := NatIso.ofComponents (modCounitIso A) fun {X Y} f ↦ hom_ext <| Mod.hom_ext _ _ <|
    ((congrArg (f.hom.hom ≫ ·) (modCounitIso_hom_hom_hom A Y)).trans (Category.comp_id _)).trans
      ((congrArg (· ≫ f.hom.hom) (modCounitIso_hom_hom_hom A X)).trans (Category.id_comp _)).symm
  functor_unitIso_comp X := hom_ext <| Mod.hom_ext _ _ <|
    (congrArg ((modUnitIso A X).hom.hom.hom ≫ ·)
      (modCounitIso_hom_hom_hom A ((ofMod A).obj X))).trans
        ((Category.comp_id _).trans (modUnitIso_hom_hom_hom A X))

section Unit

variable (X : Mod (EquivariantObject H C) A) (Y : EquivariantObject H (Mod C A.obj))

/-- The unit of `modEquivalence` is the identity on underlying objects. -/
@[simp]
theorem modEquivalence_unitIso_hom_app_hom_hom :
    ((modEquivalence A).unitIso.hom.app X).hom.hom = 𝟙 X.X.obj :=
  modUnitIso_hom_hom_hom A X

/-- The inverse of the unit of `modEquivalence` is the identity on underlying objects. -/
@[simp]
theorem modEquivalence_unitIso_inv_app_hom_hom :
    ((modEquivalence A).unitIso.inv.app X).hom.hom = 𝟙 X.X.obj :=
  modUnitIso_inv_hom_hom A X

/-- The counit of `modEquivalence` is the identity on underlying objects. -/
@[simp]
theorem modEquivalence_counitIso_hom_app_hom_hom :
    ((modEquivalence A).counitIso.hom.app Y).hom.hom = 𝟙 Y.obj.X :=
  modCounitIso_hom_hom_hom A Y

/-- The inverse of the counit of `modEquivalence` is the identity on underlying objects. -/
@[simp]
theorem modEquivalence_counitIso_inv_app_hom_hom :
    ((modEquivalence A).counitIso.inv.app Y).hom.hom = 𝟙 Y.obj.X :=
  modCounitIso_inv_hom_hom A Y

end Unit

end TauCeti.EquivariantObject
