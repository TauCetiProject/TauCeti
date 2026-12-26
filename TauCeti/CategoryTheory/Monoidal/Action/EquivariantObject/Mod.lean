/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.EquivariantObject.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Map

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
    have h := η[A].comm c
    rw [tensorUnit_iso, one_hom, actionTensorUnitIso_hom] at h
    exact (Category.assoc _ _ _).trans <|
      (congrArg (LaxMonoidal.ε (actionLeft C c) ≫ ·) h).trans (Monoidal.ε_η_assoc _ _)
  mul_hom := by
    have h := μ[A].comm c
    rw [tensorObj_iso, mul_hom, Iso.trans_hom, actionTensorObjIso_hom] at h
    exact (Category.assoc _ _ _).trans <|
      (congrArg (LaxMonoidal.μ (actionLeft C c) A.obj A.obj ≫ ·)
        (h.trans (Category.assoc _ _ _))).trans (Monoidal.μ_δ_assoc _ _ _ _)

/-- The inverse of the isomorphism `c ⊙ₗ A ≅ A` is a morphism of monoid objects. -/
instance isMonHom_iso_inv (c : Discrete H) :
    IsMonHom (N := (actionLeft C c).obj A.obj) (A.iso c).inv :=
  let e : (actionLeft C c).obj A.obj ≅ A.obj := A.iso c
  have : IsMonHom e.hom := isMonHom_iso_hom A c
  inferInstanceAs (IsMonHom e.inv)

end Obj

variable {A : EquivariantObject H C} [MonObj A]

variable (A) in
/-- For a module `X` over the underlying monoid object of `A`, the action of `A` on `c ⊙ₗ X`: it is
the image under `c` of the action on `X`, after the inverse of `c ⊙ₗ A ≅ A`. -/
@[expose]
def actionSMul (c : Discrete H) (X : C) [ModObj A.obj X] : A.obj ⊗ (c ⊙ₗ X) ⟶ c ⊙ₗ X :=
  (A.iso c).inv ▷ (c ⊙ₗ X) ≫ (actionTensorObjIso c A.obj X).inv ≫ c ⊴ₗ γ[A.obj, X]

/-- The action of `A` on `c ⊙ₗ X`, precomposed with the isomorphism
`c ⊙ₗ (A ⊗ X) ≅ A ⊗ (c ⊙ₗ X)`, is the image under `c` of the action on `X`. -/
@[reassoc]
theorem iso_hom_whiskerRight_comp_actionSMul (c : Discrete H) (X : C) [ModObj A.obj X] :
    (actionTensorObjIso c A.obj X).hom ≫ (A.iso c).hom ▷ (c ⊙ₗ X) ≫ actionSMul A c X =
      c ⊴ₗ γ[A.obj, X] := by
  rw [actionSMul, hom_inv_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- A morphism `f : c ⊙ₗ X ⟶ Y` of `C` is linear over `A` if and only if it is compatible with the
actions of `A` on `X` and `Y` and with the isomorphism `c ⊙ₗ A ≅ A`. -/
theorem actionSMul_comp_eq_iff {c : Discrete H} {X Y : C} [ModObj A.obj X] [ModObj A.obj Y]
    (f : c ⊙ₗ X ⟶ Y) :
    actionSMul A c X ≫ f = A.obj ◁ f ≫ γ[A.obj, Y] ↔
      c ⊴ₗ γ[A.obj, X] ≫ f =
        (actionTensorObjIso c A.obj X).hom ≫ ((A.iso c).hom ⊗ₘ f) ≫ γ[A.obj, Y] := by
  rw [← cancel_epi ((A.iso c).hom ▷ (c ⊙ₗ X)), ← cancel_epi (actionTensorObjIso c A.obj X).hom,
    iso_hom_whiskerRight_comp_actionSMul_assoc, tensorHom_def, Category.assoc]

variable (A) in
/-- For a module `X` over the underlying monoid object of `A`, the object `c ⊙ₗ X` is a module, with
the action `TauCeti.EquivariantObject.actionSMul`. -/
@[expose, instance_reducible]
def actionModObj (c : Discrete H) (X : C) [ModObj A.obj X] : ModObj A.obj (c ⊙ₗ X) :=
  letI : ModObj ((actionLeft C c).obj A.obj) (c ⊙ₗ X) := (actionLeft C c).modObjObj A.obj X
  letI := Mod.scalarRestriction (A := A.obj) (B := (actionLeft C c).obj A.obj) (A.iso c).inv
    (c ⊙ₗ X)
  have h : γ[A.obj, c ⊙ₗ X] = actionSMul A c X := by
    rw [actionSMul, actionTensorObjIso_inv]
    exact congrArg ((A.iso c).inv ▷ (c ⊙ₗ X) ≫ ·) ((actionLeft C c).modObjObj_smul A.obj X)
  { smul := actionSMul A c X
    one_smul := h ▸ ModObj.one_smul (M := A.obj) (c ⊙ₗ X)
    mul_smul := h ▸ ModObj.mul_smul (M := A.obj) (c ⊙ₗ X) }

/-- An element `c` sends linear morphisms to linear morphisms. -/
theorem actionSMul_comp_actionHomRight (c : Discrete H) {X Y : C} [ModObj A.obj X]
    [ModObj A.obj Y] (f : X ⟶ Y) [IsModHom A.obj f] :
    actionSMul A c X ≫ c ⊴ₗ f = A.obj ◁ (c ⊴ₗ f) ≫ actionSMul A c Y := by
  let _ := actionModObj A c Y
  refine (actionSMul_comp_eq_iff (c ⊴ₗ f)).2 ?_
  have hf : γ[A.obj, X] ≫ f = A.obj ◁ f ≫ γ[A.obj, Y] := IsModHom.smul_hom
  have h := actionTensorObjIso_hom_naturality c (𝟙 A.obj) f
  rw [id_tensorHom, actionHomRight_id, id_tensorHom] at h
  calc c ⊴ₗ γ[A.obj, X] ≫ c ⊴ₗ f = c ⊴ₗ (A.obj ◁ f) ≫ c ⊴ₗ γ[A.obj, Y] := by
        rw [← actionHomRight_comp, hf, actionHomRight_comp]
    _ = _ := by
        rw [← iso_hom_whiskerRight_comp_actionSMul, reassoc_of% h, tensorHom_def', Category.assoc]
        rfl

/-- A morphism of `Discrete H` acts by a linear morphism. -/
theorem actionSMul_comp_actionHomLeft {c c' : Discrete H} (f : c ⟶ c') (X : C) [ModObj A.obj X] :
    actionSMul A c X ≫ f ⊵ₗ X = A.obj ◁ (f ⊵ₗ X) ≫ actionSMul A c' X := by
  let _ := actionModObj A c' X
  refine (actionSMul_comp_eq_iff (f ⊵ₗ X)).2 ?_
  calc c ⊴ₗ γ[A.obj, X] ≫ f ⊵ₗ X = f ⊵ₗ (A.obj ⊗ X) ≫ c' ⊴ₗ γ[A.obj, X] :=
        action_exchange f γ[A.obj, X]
    _ = _ := by
        rw [← iso_hom_whiskerRight_comp_actionSMul, actionTensorObjIso_hom_naturality_left_assoc,
          ← A.iso_naturality f, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
        rfl

/-- The associator of the action on `C` is linear. -/
theorem actionSMul_comp_actionAssocIso_hom (c c' : Discrete H) (X : C) [ModObj A.obj X] :
    letI := actionModObj A c' X
    actionSMul A (c ⊗ c') X ≫ (αₗ c c' X).hom =
      A.obj ◁ (αₗ c c' X).hom ≫ actionSMul A c (c' ⊙ₗ X) := by
  let _ := actionModObj A c' X
  let _ := actionModObj A c (c' ⊙ₗ X)
  refine (actionSMul_comp_eq_iff (αₗ c c' X).hom).2 ?_
  have h := actionTensorObjIso_hom_naturality c (A.iso c').hom (𝟙 (c' ⊙ₗ X))
  rw [tensorHom_id, actionHomRight_id, tensorHom_id] at h
  have k : (actionTensorObjIso c A.obj (c' ⊙ₗ X)).hom ≫ (A.iso c).hom ▷ (c ⊙ₗ c' ⊙ₗ X) ≫
      actionSMul A c (c' ⊙ₗ X) = c ⊴ₗ actionSMul A c' X :=
    iso_hom_whiskerRight_comp_actionSMul c (c' ⊙ₗ X)
  calc (c ⊗ c') ⊴ₗ γ[A.obj, X] ≫ (αₗ c c' X).hom =
        (αₗ c c' (A.obj ⊗ X)).hom ≫ c ⊴ₗ c' ⊴ₗ γ[A.obj, X] := by
        rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
        rfl
    _ = _ := by
        rw [← iso_hom_whiskerRight_comp_actionSMul c' X, actionHomRight_comp, actionHomRight_comp,
          ← k, reassoc_of% h, ← actionTensorObjIso_hom_tensor_assoc, A.iso_tensor, ← tensorHom_id,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.comp_id, Category.assoc]
        rfl

/-- The unitor of the action on `C` is linear. -/
theorem actionSMul_comp_actionUnitIso_hom (X : C) [ModObj A.obj X] :
    actionSMul A (𝟙_ (Discrete H)) X ≫ (λₗ X).hom = A.obj ◁ (λₗ X).hom ≫ γ[A.obj, X] := by
  refine (actionSMul_comp_eq_iff (λₗ X).hom).2 ?_
  rw [A.iso_unit, actionTensorObjIso_hom_unit_assoc]
  exact (actionUnitIso_hom_naturality (C := Discrete H) γ[A.obj, X]).symm

variable (A) in
/-- The functor `M ↦ c ⊙ₗ M` on the modules over the underlying monoid object of `A`. The algebra
`A` acts on `c ⊙ₗ M` by `TauCeti.EquivariantObject.actionSMul`. -/
@[expose, simps! obj_X map_hom]
def actionMod (c : Discrete H) : Mod C A.obj ⥤ Mod C A.obj where
  obj M := { X := c ⊙ₗ M.X, mod := actionModObj A c M.X }
  map f := .mk' (c ⊴ₗ f.hom) (actionSMul_comp_actionHomRight c f.hom)
  map_id M := Mod.hom_ext _ _ (actionHomRight_id c M.X)
  map_comp f g := Mod.hom_ext _ _ (actionHomRight_comp c f.hom g.hom)

/-- The action of `A` on `c ⊙ₗ M`. -/
@[simp]
theorem actionMod_obj_smul (c : Discrete H) (M : Mod C A.obj) :
    γ[A.obj, ((actionMod A c).obj M).X] = actionSMul A c M.X := rfl

/-- A morphism of `Discrete H` acts by a linear morphism on the modules over the underlying monoid
object of `A`. -/
@[expose, simps!]
def actionModHomLeft {c c' : Discrete H} (f : c ⟶ c') (M : Mod C A.obj) :
    (actionMod A c).obj M ⟶ (actionMod A c').obj M :=
  .mk' (f ⊵ₗ M.X) (actionSMul_comp_actionHomLeft f M.X)

/-- **The induced action on modules over an equivariant algebra.** An action of `H` on `C` by
monoidal functors induces an action of `H` on the category of modules over the underlying monoid
object of an equivariant monoid object `A`. The underlying objects and morphisms are those of the
action on `C`. -/
@[simps]
instance instMonoidalLeftActionMod : MonoidalLeftAction (Discrete H) (Mod C A.obj) where
  actionObj c M := (actionMod A c).obj M
  actionHomLeft f M := actionModHomLeft f M
  actionHomRight c _ _ f := (actionMod A c).map f
  actionHom {_ c'} {M _} f g := actionModHomLeft f M ≫ (actionMod A c').map g
  actionAssocIso c c' M :=
    Mod.mkIso (M := (actionMod A (c ⊗ c')).obj M)
      (N := (actionMod A c).obj ((actionMod A c').obj M))
      (αₗ c c' M.X) (actionSMul_comp_actionAssocIso_hom c c' M.X)
  actionUnitIso M :=
    Mod.mkIso (M := (actionMod A (𝟙_ (Discrete H))).obj M) (λₗ M.X)
      (actionSMul_comp_actionUnitIso_hom M.X)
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
    exact k
  actionUnitIso_hom_naturality f :=
    Mod.hom_ext _ _ (actionUnitIso_hom_naturality (C := Discrete H) f.hom)
  whiskerLeft_actionHomLeft c _ _ f M := Mod.hom_ext _ _ (whiskerLeft_actionHomLeft c f M.X)
  whiskerRight_actionHomLeft c f M := Mod.hom_ext _ _ (whiskerRight_actionHomLeft c f M.X)
  associator_actionHom c₁ c₂ c₃ M := Mod.hom_ext _ _ (associator_actionHom c₁ c₂ c₃ M.X)
  leftUnitor_actionHom c M := Mod.hom_ext _ _ (leftUnitor_actionHom c M.X)
  rightUnitor_actionHom c M := Mod.hom_ext _ _ (rightUnitor_actionHom c M.X)

variable (A)

/-- A module over `A` in the category of equivariant objects, as an equivariant object in the
category of modules over the underlying monoid object of `A`. -/
@[expose, simps]
def ofMod : Mod (EquivariantObject H C) A ⥤ EquivariantObject H (Mod C A.obj) where
  obj X :=
    { obj := ⟨X.X.obj⟩
      iso c := Mod.mkIso (M := (actionMod A c).obj ⟨X.X.obj⟩) (X.X.iso c) <|
        (actionSMul_comp_eq_iff (X.X.iso c).hom).2 <|
          (γ[A, X.X].comm c).trans (Category.assoc _ _ _)
      iso_tensor c c' := Mod.hom_ext _ _ (X.X.iso_tensor c c') }
  map f :=
    { hom := .mk' f.hom.hom (congrArg Hom.hom (IsModHom.smul_hom (A := A) (f := f.hom)))
      comm c := Mod.hom_ext _ _ (f.hom.comm c) }

/-- An equivariant object in the category of modules over the underlying monoid object of `A`, as
a module over `A` in the category of equivariant objects. -/
@[expose, simps]
def toMod : EquivariantObject H (Mod C A.obj) ⥤ Mod (EquivariantObject H C) A where
  obj X :=
    { X :=
        { obj := X.obj.X
          iso c := (Mod.forget A.obj).mapIso (X.iso c)
          iso_tensor c c' := congrArg Mod.Hom.hom (X.iso_tensor c c') }
      mod :=
        { smul :=
            { hom := γ[A.obj, X.obj.X]
              comm c := ((actionSMul_comp_eq_iff (X.iso c).hom.hom).1
                (X.iso c).hom.isModHom.smul_hom).trans (Category.assoc _ _ _).symm }
          one_smul := hom_ext (ModObj.one_smul (M := A.obj) X.obj.X)
          mul_smul := hom_ext (ModObj.mul_smul (M := A.obj) X.obj.X) } }
  map f := .mk' { hom := f.hom.hom, comm c := congrArg Mod.Hom.hom (f.comm c) }
    (hom_ext (IsModHom.smul_hom (A := A.obj) (f := f.hom.hom)))

/-- **Equivariant modules are modules over the equivariant algebra.** For a monoid object `A` in
the category of equivariant objects of `C`, the modules over `A` in this category are the
equivariant objects in the category of modules over the underlying monoid object of `A`. -/
@[expose, simps functor inverse]
def modEquivalence : Mod (EquivariantObject H C) A ≌ EquivariantObject H (Mod C A.obj) where
  functor := ofMod A
  inverse := toMod A
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := (Category.comp_id _).trans ((ofMod A).map_id X)

end TauCeti.EquivariantObject
