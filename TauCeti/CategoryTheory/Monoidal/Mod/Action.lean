/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Opposite.Mon
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.InternalHom
import Mathlib.CategoryTheory.Monad.Coequalizer
import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right

/-!
# Tensor actions on internal module categories

The existing right tensor functors define a right action on left internal modules, without
braiding. Passing to the monoidal opposite gives the left action on right internal modules.

For this left action, the action `M ⊗ A ⟶ M` of `A` on a right `A`-module `M` is a morphism of
right modules out of the free right module `M ⊗ A`, the action of the underlying object of `M` on
the regular right module (`CategoryTheory.Mod.rightModSmulHom`). For the regular module itself
this is the multiplication `A ⊗ A ⟶ A` (`CategoryTheory.Mod.rightModMulHom`).

Every right `A`-module is presented by free right modules: `M` is the coequalizer, in right
`A`-modules, of the two morphisms `(M ⊗ A) ⊗ A ⇉ M ⊗ A` given by the action on `M` and the
multiplication of `A` (`CategoryTheory.Mod.isColimitRightModSmulHomCofork`). This is Beck's
coequalizer of free algebras (`CategoryTheory.Monad.beckAlgebraCoequalizer`) for the monad
`X ↦ X ⊗ A`, whose algebras are right `A`-modules
(`TauCeti.freeRightModAdjunction_comparison_isEquivalence`), so no colimit assumptions are needed.
A functor that preserves this coequalizer and commutes with the action of `C` on free modules is
thus recovered from its value on the regular module.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.8 and 7.11.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite MonObj Limits

namespace CategoryTheory.Mod

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The inverse associator is equivariant for the action on the first tensor factor. -/
theorem tensorLeftAssocIso_smul (M : Mod C A) (X Y : C) :
    ((tensorLeft M).obj (X ⊗ Y)).mod.smul ≫ (α_ M.X X Y).inv =
      A ◁ (α_ M.X X Y).inv ≫
        ((tensorLeft ((tensorLeft M).obj X)).obj Y).mod.smul := by
  rw [tensorLeft_smul, tensorLeft_smul]
  simp only [Category.assoc]
  -- Expand the module tensor-action carriers and the underlying whiskered maps.
  change (α_ A M.X (X ⊗ Y)).inv ≫ γ[A, M.X] ▷ (X ⊗ Y) ≫
    (α_ M.X X Y).inv = A ◁ (α_ M.X X Y).inv ≫
      (α_ A (M.X ⊗ X) Y).inv ≫ ((tensorLeft M).obj X).mod.smul ▷ Y
  rw [tensorLeft_smul, associator_inv_naturality_left]
  simp only [selfLeftAction_actionObj]
  have h : (α_ A M.X (X ⊗ Y)).inv ≫ (α_ (A ⊗ M.X) X Y).inv =
      A ◁ (α_ M.X X Y).inv ≫ (α_ A (M.X ⊗ X) Y).inv ≫
        (α_ A M.X X).inv ▷ Y := by monoidal
  rw [← Category.assoc, h]
  simp only [Category.assoc, comp_whiskerRight]

/-- The inverse associator is an isomorphism of modules. -/
def tensorLeftAssocIso (M : Mod C A) (X Y : C) :
    (tensorLeft M).obj (X ⊗ Y) ≅ (tensorLeft ((tensorLeft M).obj X)).obj Y :=
  mkIso (α_ M.X X Y).symm (tensorLeftAssocIso_smul M X Y)

/-- The underlying forward map is the inverse associator. -/
@[simp] theorem tensorLeftAssocIso_hom_hom (M : Mod C A) (X Y : C) :
    (tensorLeftAssocIso M X Y).hom.hom = (α_ M.X X Y).inv := by
  unfold tensorLeftAssocIso
  simp only [mkIso_hom_hom, Iso.symm_hom]

/-- The underlying inverse map is the associator. -/
@[simp] theorem tensorLeftAssocIso_inv_hom (M : Mod C A) (X Y : C) :
    (tensorLeftAssocIso M X Y).inv.hom = (α_ M.X X Y).hom := by
  unfold tensorLeftAssocIso
  simp only [mkIso_inv_hom, Iso.symm_inv]

/-- Tensor associativity is natural as an isomorphism of modules. -/
@[reassoc] theorem tensorLeftAssocIso_naturality {M N : Mod C A} (f : M ⟶ N)
    {X X' Y Y' : C} (g : X ⟶ X') (h : Y ⟶ Y') :
    ((tensorRight (X ⊗ Y)).map f ≫ (tensorLeft N).map (g ⊗ₘ h)) ≫
        (tensorLeftAssocIso N X' Y').hom =
      (tensorLeftAssocIso M X Y).hom ≫
        ((tensorRight Y).map ((tensorRight X).map f ≫ (tensorLeft N).map g) ≫
          (tensorLeft ((tensorLeft N).obj X')).map h) := by
  apply hom_ext
  simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom]
  -- Expand the module tensor-action carriers and the underlying whiskered maps.
  change (f.hom ▷ _ ≫ _ ◁ (g ⊗ₘ h)) ≫ (α_ _ _ _).inv =
    (α_ _ _ _).inv ≫ ((f.hom ▷ _ ≫ _ ◁ g) ▷ _ ≫ _ ◁ h)
  simpa only [tensorHom_def] using associator_inv_naturality f.hom g h

/-- The right tensor unit is natural as an isomorphism of modules. -/
@[reassoc] theorem tensorLeftUnitIso_naturality {M N : Mod C A} (f : M ⟶ N) :
    (tensorLeftUnitIso M).hom ≫ f =
      (tensorRight (𝟙_ C)).map f ≫ (tensorLeftUnitIso N).hom := by
  apply hom_ext
  simp only [Mod.comp_hom', tensorLeftUnitIso_hom_hom]
  -- Expand the module tensor-action carriers and the underlying whiskered maps.
  change (ρ_ _).hom ≫ f.hom = f.hom ▷ (𝟙_ C) ≫ (ρ_ _).hom
  exact (rightUnitor_naturality f.hom).symm

/-- The right tensor unitor is compatible with the module associator. -/
@[reassoc] theorem tensorLeft_rightUnitor (M : Mod C A) (X : C) :
    (tensorLeft M).map (ρ_ X).hom =
      (tensorLeftAssocIso M X (𝟙_ C)).hom ≫ (tensorLeftUnitIso ((tensorLeft M).obj X)).hom := by
  apply hom_ext
  simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom, tensorLeftUnitIso_hom_hom]
  -- Expand the module tensor-action carriers and the underlying whiskered maps.
  change M.X ◁ (ρ_ X).hom = (α_ M.X X (𝟙_ C)).inv ≫ (ρ_ (M.X ⊗ X)).hom
  monoidal

/-- The left tensor unitor is compatible with the module associator. -/
@[reassoc] theorem tensorLeft_leftUnitor (M : Mod C A) (X : C) :
    (tensorLeft M).map (λ_ X).hom = (tensorLeftAssocIso M (𝟙_ C) X).hom ≫
      (tensorRight X).map (tensorLeftUnitIso M).hom := by
  apply hom_ext
  simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom, tensorLeftUnitIso_hom_hom]
  -- Expand the module tensor-action carriers and the underlying whiskered maps.
  change M.X ◁ (λ_ X).hom = (α_ M.X (𝟙_ C) X).inv ≫ (ρ_ M.X).hom ▷ X
  monoidal

/-- Tensoring on the right defines a right action on left internal modules.
This construction requires neither braiding nor commutativity of the internal monoid.
An abbreviation keeps underlying tensor objects available in dependent morphism statements. -/
abbrev tensorRightAction : MonoidalRightAction C (Mod C A) where
  actionObj M X := (tensorLeft M).obj X
  actionHomRight M _ _ f := (tensorLeft M).map f
  actionHomLeft f X := (tensorRight X).map f
  actionAssocIso M X Y := tensorLeftAssocIso M X Y
  actionUnitIso M := tensorLeftUnitIso M
  actionHomRight_id X M := by
    apply hom_ext
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change M.X ◁ 𝟙 X = 𝟙 (M.X ⊗ X)
    simp
  id_actionHomLeft X M := by
    apply hom_ext
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change 𝟙 M.X ▷ X = 𝟙 (M.X ⊗ X)
    simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    apply hom_ext
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change (f₁.hom ≫ f₂.hom) ▷ _ ≫ _ ◁ (g₁ ≫ g₂) =
      (f₁.hom ▷ _ ≫ _ ◁ g₁) ≫ (f₂.hom ▷ _ ≫ _ ◁ g₂)
    simpa only [tensorHom_def] using
      (tensorHom_comp_tensorHom f₁.hom g₁ f₂.hom g₂).symm
  actionAssocIso_hom_naturality f g h := tensorLeftAssocIso_naturality f g h
  actionUnitIso_hom_naturality f := tensorLeftUnitIso_naturality f
  actionHomRight_whiskerRight f X M := by
    apply hom_ext
    simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom, tensorLeftAssocIso_inv_hom]
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change M.X ◁ (f ▷ X) =
      (α_ _ _ _).inv ≫ (M.X ◁ f) ▷ X ≫ (α_ _ _ _).hom
    simp
  whiskerRight_actionHomLeft X _ _ f M := by
    apply hom_ext
    simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom, tensorLeftAssocIso_inv_hom]
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change M.X ◁ (X ◁ f) =
      (α_ _ _ _).inv ≫ (M.X ⊗ X) ◁ f ≫ (α_ _ _ _).hom
    simp
  actionHom_associator X Y Z M := by
    apply hom_ext
    simp only [Mod.comp_hom', tensorLeftAssocIso_hom_hom]
    -- Expand the module tensor-action carriers and the underlying whiskered maps.
    change M.X ◁ (α_ X Y Z).hom ≫ (α_ M.X X (Y ⊗ Z)).inv ≫
      (α_ (M.X ⊗ X) Y Z).inv =
        (α_ M.X (X ⊗ Y) Z).inv ≫ (α_ M.X X Y).inv ▷ Z
    monoidal
  actionHom_leftUnitor X M := tensorLeft_leftUnitor M X
  actionHom_rightUnitor X M := tensorLeft_rightUnitor M X

/-- The canonical right tensor action has the existing tensor functor's underlying object. -/
@[simp] theorem tensorRightAction_actionObj_X (M : Mod C A) (X : C) :
    letI := tensorRightAction (C := C) (A := A)
    (MonoidalRightAction.actionObj M X).X = M.X ⊗ X := rfl

/-- The canonical right tensor action on module morphisms is right tensoring. -/
@[simp] theorem tensorRightAction_actionHomLeft_hom {M N : Mod C A} (f : M ⟶ N) (X : C) :
    letI := tensorRightAction (C := C) (A := A)
    (MonoidalRightAction.actionHomLeft f X).hom = f.hom ▷ X := rfl

/-- The canonical right tensor action on ambient morphisms is left tensoring. -/
@[simp] theorem tensorRightAction_actionHomRight_hom (M : Mod C A) {X Y : C} (f : X ⟶ Y) :
    letI := tensorRightAction (C := C) (A := A)
    (MonoidalRightAction.actionHomRight M f).hom = M.X ◁ f := rfl

/-- The right tensor action's associator is the inverse ambient associator. -/
@[simp] theorem tensorRightAction_actionAssocIso_hom_hom (M : Mod C A) (X Y : C) :
    letI := tensorRightAction (C := C) (A := A)
    (MonoidalRightAction.actionAssocIso M X Y).hom.hom = (α_ M.X X Y).inv :=
  tensorLeftAssocIso_hom_hom M X Y

/-- The right tensor action's unit is the right ambient unitor. -/
@[simp] theorem tensorRightAction_actionUnitIso_hom_hom (M : Mod C A) :
    letI := tensorRightAction (C := C) (A := A)
    (MonoidalRightAction.actionUnitIso (C := C) M).hom.hom = (ρ_ M.X).hom :=
  tensorLeftUnitIso_hom_hom M

/-- Right internal modules form a left module category over the original monoidal category.
Use this structure as a local instance to avoid overlapping actions. The abbreviation preserves
the underlying tensor objects in public morphism formulas. -/
abbrev rightModLeftAction : MonoidalLeftAction C (Mod Cᴹᵒᵖ (mop A)) :=
  letI := tensorRightAction (C := Cᴹᵒᵖ) (A := mop A)
  MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C (Mod Cᴹᵒᵖ (mop A))

/-- Left tensoring a right module has its usual underlying tensor product. -/
@[simp] theorem rightModLeftAction_actionObj_X (X : C) (M : Mod Cᴹᵒᵖ (mop A)) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionObj X M).X.unmop = X ⊗ M.X.unmop := rfl

/-- The underlying left action on module morphisms is left tensoring. -/
@[simp] theorem rightModLeftAction_actionHomRight_hom (X : C)
    {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionHomRight X f).hom.unmop = X ◁ f.hom.unmop := rfl

/-- The underlying left action on ambient morphisms is right tensoring. -/
@[simp] theorem rightModLeftAction_actionHomLeft_hom {X Y : C} (f : X ⟶ Y)
    (M : Mod Cᴹᵒᵖ (mop A)) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionHomLeft f M).hom.unmop = f ▷ M.X.unmop := rfl

/-- The canonical left action's underlying associator is the ambient associator. -/
@[simp] theorem rightModLeftAction_actionAssocIso_hom_hom (X Y : C) (M : Mod Cᴹᵒᵖ (mop A)) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionAssocIso X Y M).hom.hom.unmop =
      (α_ X Y M.X.unmop).hom := by
  -- Normalize the opposite right action to its concrete tensor module carrier.
  change (tensorLeftAssocIso M (mop Y) (mop X)).hom.hom.unmop = _
  rw [tensorLeftAssocIso_hom_hom]
  rfl

/-- The canonical left action's underlying unit is the ambient left unitor. -/
@[simp] theorem rightModLeftAction_actionUnitIso_hom_hom (M : Mod Cᴹᵒᵖ (mop A)) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionUnitIso (C := C) M).hom.hom.unmop = (λ_ M.X.unmop).hom := by
  -- Normalize the opposite right action to its concrete tensor module carrier.
  change (tensorLeftUnitIso M).hom.hom.unmop = _
  rw [tensorLeftUnitIso_hom_hom]
  rfl

/-- Left tensoring a right module transports its action through the ambient associator. -/
theorem rightModLeftAction_actionObj_smul (X : C) (M : Mod Cᴹᵒᵖ (mop A)) :
    letI := rightModLeftAction (C := C) (A := A)
    (MonoidalLeftAction.actionObj X M).mod.smul.unmop =
      (α_ X M.X.unmop A).hom ≫ X ◁ M.mod.smul.unmop := by
  -- Normalize the opposite right action to its concrete tensor module carrier.
  change ((tensorLeft M).obj (mop X)).mod.smul.unmop = _
  rw [tensorLeft_smul]
  rfl

/-- A morphism of right modules out of `X ⊗ M` is compatible with the actions of `A`, written in
the ambient category. -/
theorem rightModLeftAction_smul_comp_hom_unmop {X : C} {M N : Mod Cᴹᵒᵖ (mop A)}
    (f : (letI := rightModLeftAction (C := C) (A := A); X ⊙ₗ M) ⟶ N) :
    (α_ X (unmop M.X) A).hom ≫ X ◁ γ[mop A, M.X].unmop ≫ f.hom.unmop =
      f.hom.unmop ▷ A ≫ γ[mop A, N.X].unmop := by
  let _ := rightModLeftAction (C := C) (A := A)
  have h := congrArg Quiver.Hom.unmop (IsModHom.smul_hom (A := mop A) (f := f.hom))
  rw [unmop_comp, unmop_comp, rightModLeftAction_actionObj_smul, Category.assoc] at h
  exact h

section SmulHom

attribute [local instance] rightModLeftAction

/-- The action `M ⊗ A ⟶ M` of `A` on a right module `M`, as a morphism of right modules from the
free right module `M ⊗ A`. This is the counit of the free right-module adjunction
`TauCeti.freeRightModAdjunction`, with the free module written as the action of the underlying
object of `M` on the regular module, the form to which the lineators of module functors apply. -/
def rightModSmulHom (M : Mod Cᴹᵒᵖ (mop A)) : unmop M.X ⊙ₗ regular (mop A) ⟶ M :=
  Hom.mk' γ[mop A, M.X] (by
    rw [tensorLeft_smul]
    exact (Category.assoc _ _ _).trans
      ((Iso.inv_comp_eq _).2 (ModObj.mul_smul_self (mop A) M.X)))

/-- The underlying morphism of `rightModSmulHom M` is the action of `A` on `M`. -/
@[simp]
theorem rightModSmulHom_hom_unmop (M : Mod Cᴹᵒᵖ (mop A)) :
    (rightModSmulHom M).hom.unmop = γ[mop A, M.X].unmop := (rfl)

variable (A) in
/-- The multiplication `A ⊗ A ⟶ A`, as a morphism of right modules from the free right module
`A ⊗ A` to the regular right module. It is `rightModSmulHom` for the regular module, with source
written as the action of `A` itself. -/
def rightModMulHom : A ⊙ₗ regular (mop A) ⟶ regular (mop A) :=
  rightModSmulHom (regular (mop A))

/-- For the regular module, `rightModSmulHom` is the multiplication `rightModMulHom`. -/
theorem rightModSmulHom_regular : rightModSmulHom (regular (mop A)) = rightModMulHom A := (rfl)

/-- The underlying morphism of `rightModMulHom A` is the multiplication of `A`. -/
@[simp]
theorem rightModMulHom_hom_unmop : (rightModMulHom A).hom.unmop = μ[A] := (rfl)

/-- `rightModSmulHom` is natural in the right module. -/
@[reassoc]
theorem actionHomLeft_rightModSmulHom {M N : Mod Cᴹᵒᵖ (mop A)} (f : M ⟶ N) :
    f.hom.unmop ⊵ₗ regular (mop A) ≫ rightModSmulHom N = rightModSmulHom M ≫ f := by
  ext
  exact (IsModHom.smul_hom (A := mop A) (f := f.hom)).symm

/-- Associativity of the action of `A` on a right module `M`, as an identity of morphisms of
right modules `(M ⊗ A) ⊗ A ⟶ M`. -/
@[reassoc]
theorem actionHomLeft_smul_rightModSmulHom (M : Mod Cᴹᵒᵖ (mop A)) :
    γ[mop A, M.X].unmop ⊵ₗ regular (mop A) ≫ rightModSmulHom M =
      (αₗ (unmop M.X) A (regular (mop A))).hom ≫
        unmop M.X ⊴ₗ rightModMulHom A ≫ rightModSmulHom M := by
  ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, rightModLeftAction_actionAssocIso_hom_hom,
    rightModLeftAction_actionHomRight_hom, rightModLeftAction_actionHomLeft_hom,
    rightModSmulHom_hom_unmop, rightModMulHom_hom_unmop]
  have h := congrArg Quiver.Hom.unmop (ModObj.mul_smul_self (mop A) M.X)
  simp only [unmop_comp, unmop_whiskerRight, unmop_hom_associator, unmop_whiskerLeft] at h
  exact (Iso.inv_comp_eq _).1 h.symm

variable (A) in
/-- Associativity of the multiplication of `A`, as an identity of morphisms of right modules
`(A ⊗ A) ⊗ A ⟶ A`. -/
@[reassoc]
theorem actionHomLeft_mul_rightModMulHom :
    μ[A] ⊵ₗ regular (mop A) ≫ rightModMulHom A =
      (αₗ A A (regular (mop A))).hom ≫ A ⊴ₗ rightModMulHom A ≫ rightModMulHom A :=
  actionHomLeft_smul_rightModSmulHom (regular (mop A))

variable (A) in
/-- The unit of `A` acts trivially on the regular right module, as an identity of morphisms of
right modules `𝟙 ⊗ A ⟶ A`. -/
@[reassoc]
theorem actionHomLeft_one_rightModMulHom :
    η[A] ⊵ₗ regular (mop A) ≫ rightModMulHom A = (λₗ (regular (mop A))).hom := by
  ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, rightModLeftAction_actionUnitIso_hom_hom,
    rightModLeftAction_actionHomLeft_hom, rightModMulHom_hom_unmop]
  exact MonObj.one_mul A

/-- The action of `A` on `X ⊗ M` is `X` tensored with the action on `M`. -/
theorem rightModSmulHom_actionObj (X : C) (M : Mod Cᴹᵒᵖ (mop A)) :
    rightModSmulHom (X ⊙ₗ M) =
      (αₗ X (unmop M.X) (regular (mop A))).hom ≫ X ⊴ₗ rightModSmulHom M := by
  ext
  apply Quiver.Hom.unmop_inj
  simp only [Mod.comp_hom', unmop_comp, rightModLeftAction_actionAssocIso_hom_hom,
    rightModLeftAction_actionHomRight_hom, rightModSmulHom_hom_unmop]
  exact rightModLeftAction_actionObj_smul X M

/-! ### The presentation of a right module by free right modules -/

/-- A right `A`-module `M` is the coequalizer, in right `A`-modules, of the two morphisms of free
right modules `(M ⊗ A) ⊗ A ⇉ M ⊗ A` given by the action of `A` on `M` and by the multiplication of
`A`, through the action `rightModSmulHom M : M ⊗ A ⟶ M`. This is the canonical presentation of a
module by free modules: Beck's coequalizer `Monad.beckAlgebraCoequalizer` for the monad
`X ↦ X ⊗ A`, transported along the equivalence between its algebras and right `A`-modules. -/
noncomputable def isColimitRightModSmulHomCofork (M : Mod Cᴹᵒᵖ (mop A)) :
    IsColimit (Cofork.ofπ (rightModSmulHom M)
      ((actionHomLeft_smul_rightModSmulHom M).trans (Category.assoc _ _ _).symm)) := by
  open TauCeti in
  -- The comparison with algebras over `X ↦ X ⊗ A` sends the free right module `X ⊗ A` to the free
  -- algebra on `X`; both have carrier `X ⊗ A` and action `(α_ X A A).hom ≫ X ◁ μ`.
  let e (X : C) : (Monad.comparison (freeRightModAdjunction A)).obj (X ⊙ₗ regular (mop A)) ≅
      (freeRightModAdjunction A).toMonad.free.obj X :=
    Monad.Algebra.isoMk (Iso.refl (X ⊗ A)) (by
      simp only [Iso.refl_hom, Monad.free_obj_a, freeRightModAdjunction_toMonad_μ_app,
        freeRightModAdjunction_comparison_obj_a, rightModLeftAction_actionObj_smul]
      -- The two carriers agree only by definition, so `Functor.map_id` cannot fire on the
      -- identity. Restate the goal in `C`: the monad is `- ▷ A`
      -- (`freeRightModAdjunction_toMonad_map`) and the regular module acts by multiplication.
      change 𝟙 (X ⊗ A) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] = ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ 𝟙 (X ⊗ A)
      rw [id_whiskerRight, Category.id_comp, Category.comp_id])
  have ha := freeRightModAdjunction_comparison_obj_a A M
  -- The comparison is an equivalence, so it reflects the Beck coequalizer of `M`.
  apply isColimitOfIsColimitCoforkMap (Monad.comparison (freeRightModAdjunction A))
  refine Cofork.isColimitOfIsos _ (Monad.beckAlgebraCoequalizer
    ((Monad.comparison (freeRightModAdjunction A)).obj M)) _ (e _).symm (e _).symm (Iso.refl _)
    ?_ ?_ ?_
  -- The underlying morphisms of `e` are identities, and the carriers on the two sides agree only by
  -- definition, so `Monad.Algebra.comp_f` and `Monad.Algebra.isoMk_hom_f` cannot rewrite these
  -- goals. Each one is restated in `C`: the top and bottom maps of the Beck cofork are the free
  -- monad `- ▷ A` applied to the action of `M` and the multiplication of the monad, and its
  -- projection is the action of `M`.
  all_goals ext
  · change 𝟙 _ ≫ γ[mop A, M.X].unmop ▷ A =
      ((Monad.comparison (freeRightModAdjunction A)).obj M).a ▷ A ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact congrArg (· ▷ A) ha.symm
  · change 𝟙 _ ≫ ((αₗ (unmop M.X) A (regular (mop A))).hom ≫
        unmop M.X ⊴ₗ rightModMulHom A).hom.unmop =
      (freeRightModAdjunction A).toMonad.μ.app (unmop M.X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, freeRightModAdjunction_toMonad_μ_app, Mod.comp_hom',
      unmop_comp, rightModLeftAction_actionAssocIso_hom_hom, rightModLeftAction_actionHomRight_hom,
      rightModMulHom_hom_unmop]
    -- The carrier `(regular (mop A)).X.unmop` is `A` by definition (`Mod.regular_X`).
    rfl
  · change 𝟙 _ ≫ ((Monad.comparison (freeRightModAdjunction A)).obj M).a ≫ 𝟙 _ =
      (rightModSmulHom M).hom.unmop
    rw [Category.id_comp, Category.comp_id, ha, rightModSmulHom_hom_unmop]

end SmulHom

end CategoryTheory.Mod
