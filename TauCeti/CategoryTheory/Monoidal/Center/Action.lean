/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.AlphaInduction
public import TauCeti.CategoryTheory.Monoidal.Center.Basic

/-!
# The action of the Drinfeld centre by module endofunctors

Let a monoidal category `C` act on the left on a category `M`. For an object `X : C` with a
half-braiding `b`, the action functor `X ⊙ₗ -` commutes with the action of `C`: the lineator
`c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m` regroups to `(c ⊗ X) ⊙ₗ m`, moves `c` past `X` with the inverse
half-braiding `(b.β c)⁻¹ : c ⊗ X ⟶ X ⊗ c`, and regroups again
(`CategoryTheory.HalfBraiding.actionLineator`). Its naturality, associativity and unitality come
from those of the half-braiding (`CategoryTheory.HalfBraiding.monoidal_inv`,
`CategoryTheory.HalfBraiding.naturality_inv`, `CategoryTheory.HalfBraiding.β_tensorUnit_hom`),
so `X ⊙ₗ -` is left-linear (`CategoryTheory.HalfBraiding.actionLeftLeftLinear`). A morphism
commuting with half-braidings acts by a left-linear transformation.

For an `R`-linear action this gives a functor `CategoryTheory.Center.actionFunctor R C M` from the
Drinfeld centre to the monoidal category `ModuleFunctor R C M M` of module endofunctors (with
composition as tensor product), and it is monoidal, with tensorator and unit the inverse action
associator and unitor. For a braided category and the lift `Center.ofBraided`, the lineators are
those of the alpha-induction functor `TauCeti.alphaInductionMinus`; for the regular action of `C`
on itself the action functor of `Z` is tensoring on the left by `Z.1`. Nothing here uses a
braiding of `C`.

## Main declarations

* `CategoryTheory.HalfBraiding.actionLeftLeftLinear`: the left-linear structure on `X ⊙ₗ -`
  induced by a half-braiding on `X`, with lineator `CategoryTheory.HalfBraiding.actionLineator`;
* `CategoryTheory.HalfBraiding.actionLineator_comp_actionHomLeft`: morphisms commuting with
  half-braidings act by left-linear transformations;
* `CategoryTheory.Center.actionModuleFunctor` and `CategoryTheory.Center.actionFunctor`: the
  action of the centre on `M` by module endofunctors, and its monoidal structure
  `CategoryTheory.Center.actionFunctorCoreMonoidal`.

## References

* The construction follows main's alpha-induction (`TauCeti.alphaInductionPlus`), with the
  braiding replaced by a half-braiding; A. Davydov, D. Nikshych, *The Picard crossed module of a
  braided tensor category*, Algebra Number Theory 7 (2013), arXiv:1202.0061, §2.9, describe
  alpha-induction (not read for this file).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace CategoryTheory.HalfBraiding

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]
  [MonoidalLeftAction C M]

section Lineator

variable {X : C} (b : HalfBraiding X)

/-- The lineator `c ⊙ₗ Z ⊙ₗ m ⟶ Z ⊙ₗ c ⊙ₗ m` moving `c` past `Z` with the inverse half-braiding. -/
def actionLineator (c : C) (m : M) : c ⊙ₗ X ⊙ₗ m ⟶ X ⊙ₗ c ⊙ₗ m :=
  (αₗ c X m).inv ≫ (b.β c).inv ⊵ₗ m ≫ (αₗ X c m).hom

/-- The inverse of `actionLineator`, moving `c` back with the half-braiding. -/
def actionLineatorInv (c : C) (m : M) : X ⊙ₗ c ⊙ₗ m ⟶ c ⊙ₗ X ⊙ₗ m :=
  (αₗ X c m).inv ≫ (b.β c).hom ⊵ₗ m ≫ (αₗ c X m).hom

/-- A law of `actionLineator`. -/
theorem actionLineator_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    f ⊵ₗ (X ⊙ₗ m) ≫ actionLineator b c' m = actionLineator b c m ≫ X ⊴ₗ f ⊵ₗ m := by
  unfold actionLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    naturality_inv]

/-- A law of `actionLineator`. -/
theorem actionLineator_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ X ⊴ₗ f ≫ actionLineator b c m' = actionLineator b c m ≫ X ⊴ₗ c ⊴ₗ f := by
  unfold actionLineator
  have h₁ := actionAssocIso_inv_naturality (𝟙 c) (𝟙 X) f
  have h₂ := actionAssocIso_hom_naturality (𝟙 X) (𝟙 c) f
  simp only [id_actionHom, id_tensorHom_id] at h₁ h₂
  rw [reassoc_of% h₁, action_exchange_assoc, h₂]
  simp only [Category.assoc]

/-- A law of `actionLineator`. -/
theorem actionLineator_associativity (c c' : C) (m : M) :
    actionLineator b (c ⊗ c') m ≫ X ⊴ₗ (αₗ c c' m).hom =
      (αₗ c c' (X ⊙ₗ m)).hom ≫ c ⊴ₗ actionLineator b c' m ≫
        actionLineator b c (c' ⊙ₗ m) := by
  have hL : (αₗ X (c ⊗ c') m).hom ≫ X ⊴ₗ (αₗ c c' m).hom =
      (α_ X c c').inv ⊵ₗ m ≫ (αₗ (X ⊗ c) c' m).hom ≫ (αₗ X c (c' ⊙ₗ m)).hom := by
    rw [← associator_actionHom, inv_hom_actionHomLeft_assoc]
  simp only [actionLineator, Category.assoc, actionHomRight_comp]
  rw [hL, actionHomLeft_action]
  rw [← associator_actionHom_hom_inv_assoc]
  rw [actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  simp only [Category.assoc]
  rw [← associator_actionHom_inv_hom_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, monoidal_inv, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

/-- A law of `actionLineator`. -/
theorem actionLineator_unitality (m : M) :
    (λₗ (X ⊙ₗ m)).hom = actionLineator b (𝟙_ C) m ≫ X ⊴ₗ (λₗ m).hom := by
  have h : (b.β (𝟙_ C)).inv = (λ_ X).hom ≫ (ρ_ X).inv := by
    rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, b.β_tensorUnit_hom]
    simp
  unfold actionLineator
  simp [h, rightUnitor_inv_actionHom]

/-- A law of `actionLineator`. -/
theorem actionLineator_hom_inv (c : C) (m : M) :
    actionLineator b c m ≫ actionLineatorInv b c m = 𝟙 _ := by
  unfold actionLineator actionLineatorInv
  simp

/-- A law of `actionLineator`. -/
theorem actionLineator_inv_hom (c : C) (m : M) :
    actionLineatorInv b c m ≫ actionLineator b c m = 𝟙 _ := by
  unfold actionLineator actionLineatorInv
  simp

/-- A morphism commuting with half-braidings commutes with the lineators. -/
theorem actionLineator_comp_actionHomLeft {Y : C} (b' : HalfBraiding Y) (f : X ⟶ Y)
    (hf : ∀ U, f ▷ U ≫ (b'.β U).hom = (b.β U).hom ≫ U ◁ f) (c : C) (m : M) :
    actionLineator b c m ≫ f ⊵ₗ (c ⊙ₗ m) = c ⊴ₗ f ⊵ₗ m ≫ actionLineator b' c m := by
  have hf' : c ◁ f ≫ (b'.β c).inv = (b.β c).inv ≫ f ▷ c := by
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
  unfold actionLineator
  rw [actionHomRight_actionHomLeft, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, hf']

/-- Compatibility of the lineators with tensor products, for a half-braiding `γ` on `X ⊗ Y` whose
inverse is computed from those of `b` and `b'` as in the centre. -/
theorem actionLineator_tensor {Y : C} (b' : HalfBraiding Y) (γ : HalfBraiding (X ⊗ Y))
    (hγ : ∀ c, (γ.β c).inv = (α_ c X Y).inv ≫ (b.β c).inv ▷ Y ≫ (α_ X c Y).hom ≫
      X ◁ (b'.β c).inv ≫ (α_ X Y c).inv) (c : C) (m : M) :
    actionLineator b c (Y ⊙ₗ m) ≫ X ⊴ₗ actionLineator b' c m ≫ (αₗ X Y (c ⊙ₗ m)).inv =
      c ⊴ₗ (αₗ X Y m).inv ≫ actionLineator γ c m := by
  unfold actionLineator
  have h : c ⊴ₗ (αₗ X Y m).inv = (αₗ c X (Y ⊙ₗ m)).inv ≫ (αₗ (c ⊗ X) Y m).inv ≫
      (α_ c X Y).hom ⊵ₗ m ≫ (αₗ c (X ⊗ Y) m).hom := by
    rw [associator_actionHom_hom_inv]
    simp
  rw [h]
  simp only [Category.assoc, actionHomRight_comp, actionHomLeft_action]
  rw [← associator_actionHom_hom_inv_assoc X c Y m, Iso.hom_inv_id_assoc,
    actionHomRight_actionHomLeft_assoc, Iso.hom_inv_id_assoc]
  rw [← associator_actionHom_inv_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hγ, comp_actionHomLeft,
    hom_inv_actionHomLeft_assoc]

/-- Compatibility of the lineator of a half-braiding on the unit given by the unitors. -/
theorem actionLineator_tensorUnit (γ : HalfBraiding (𝟙_ C))
    (hγ : ∀ c, (γ.β c).inv = (ρ_ c).hom ≫ (λ_ c).inv) (c : C) (m : M) :
    (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫ actionLineator γ c m := by
  unfold actionLineator
  simp [hγ, leftUnitor_inv_actionHom]

end Lineator

section LeftLinear

variable (M) {X : C} (b : HalfBraiding X)

/-- The lax left-linear structure on `actionLeft M X` from the inverse half-braiding. -/
@[instance_reducible] def actionLeftLaxLeftLinear : (actionLeft M X).LaxLeftLinear C where
  μₗ c m := actionLineator b c m
  μₗ_naturality_left f m := actionLineator_naturality_left b f m
  μₗ_naturality_right c _ _ f := actionLineator_naturality_right b c f
  μₗ_associativity c c' m := actionLineator_associativity b c c' m
  μₗ_unitality m := actionLineator_unitality b m

/-- The action functor of an object with a half-braiding is left-linear. -/
@[instance_reducible] noncomputable def actionLeftLeftLinear : (actionLeft M X).LeftLinear C :=
  letI := actionLeftLaxLeftLinear M b
  haveI : ∀ (c : C) (m : M), IsIso (Functor.LaxLeftLinear.μₗ (actionLeft M X) c m) := fun c m =>
    ⟨⟨actionLineatorInv b c m, actionLineator_hom_inv b c m, actionLineator_inv_hom b c m⟩⟩
  Functor.LeftLinear.ofLaxLeftLinear (C := C) (actionLeft M X)

variable {M} in
/-- The lax lineator of `actionLeftLeftLinear M b` moves `c` past `X` with `(b.β c)⁻¹`. -/
@[simp] theorem actionLeftLeftLinear_μₗ (c : C) (m : M) :
    letI := actionLeftLeftLinear M b
    Functor.LaxLeftLinear.μₗ (actionLeft M X) c m =
      (αₗ c X m).inv ≫ (b.β c).inv ⊵ₗ m ≫ (αₗ X c m).hom :=
  letI := actionLeftLaxLeftLinear M b
  haveI : ∀ (c : C) (m : M), IsIso (Functor.LaxLeftLinear.μₗ (actionLeft M X) c m) := fun c m =>
    ⟨⟨actionLineatorInv b c m, actionLineator_hom_inv b c m, actionLineator_inv_hom b c m⟩⟩
  Functor.LeftLinear.ofLaxLeftLinear_μₗ (C := C) (actionLeft M X) c m

end LeftLinear

end CategoryTheory.HalfBraiding

namespace CategoryTheory.Center

open TauCeti

variable (R : Type*) [Semiring R] (C : Type*) [Category C] [MonoidalCategory C]
  (M : Type*) [Category M] [Preadditive M] [Linear R M]
  [MonoidalLeftAction C M] [∀ X : C, (actionLeft M X).Additive]
  [∀ X : C, (actionLeft M X).Linear R]

variable {C} in
/-- The action functor of an object `Z` of the centre, as a module endofunctor of `M` whose
lineators move the acting object past `Z.1` with the inverse half-braiding. -/
noncomputable def actionModuleFunctor (Z : Center C) : ModuleFunctor R C M M where
  toFunctor := actionLeft M Z.1
  isAdditive := inferInstance
  isLinear := inferInstance
  leftLinear := HalfBraiding.actionLeftLeftLinear M Z.2

variable {C M} in
/-- The underlying functor of `actionModuleFunctor R M Z` is the action of `Z.1`. -/
@[simp] theorem actionModuleFunctor_toFunctor (Z : Center C) :
    (actionModuleFunctor R M Z).toFunctor = actionLeft M Z.1 := (rfl)

variable {C M} in
/-- The lineator of `actionModuleFunctor R M Z` moves the acting object past `Z.1` with the
inverse half-braiding. -/
@[simp] theorem actionModuleFunctor_μₗ (Z : Center C) (c : C) (m : M) :
    Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z).toFunctor c m =
      (αₗ c Z.1 m).inv ≫ (Z.2.β c).inv ⊵ₗ m ≫ (αₗ Z.1 c m).hom :=
  HalfBraiding.actionLeftLeftLinear_μₗ Z.2 c m

/-- The functor from the Drinfeld centre to the module endofunctors of `M`, sending `Z` to the
action of `Z.1` and a morphism of the centre to the induced transformation of action functors. -/
noncomputable def actionFunctor : Center C ⥤ ModuleFunctor R C M M where
  obj Z := actionModuleFunctor R M Z
  map {Z Z'} f := ⟨(curriedAction C M).map f.f, ⟨fun c m => by
    change Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z).toFunctor c m ≫ f.f ⊵ₗ (c ⊙ₗ m) =
      c ⊴ₗ f.f ⊵ₗ m ≫ Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z').toFunctor c m
    rw [actionModuleFunctor_μₗ, actionModuleFunctor_μₗ]
    exact HalfBraiding.actionLineator_comp_actionHomLeft Z.2 Z'.2 f.f f.comm c m⟩⟩
  map_id Z := ModuleFunctor.hom_ext ((curriedAction C M).map_id Z.1)
  map_comp f g := ModuleFunctor.hom_ext ((curriedAction C M).map_comp f.f g.f)

variable {C M} in
/-- The central action sends `Z` to the action functor of `Z.1` with its central lineators. -/
@[simp] theorem actionFunctor_obj (Z : Center C) :
    (actionFunctor R C M).obj Z = actionModuleFunctor R M Z := (rfl)

variable {C M} in
/-- The central action sends a morphism `f` of the centre to `f.f ⊵ₗ -`. -/
@[simp] theorem actionFunctor_map_val {Z Z' : Center C} (f : Z ⟶ Z') :
    ((actionFunctor R C M).map f).val = (curriedAction C M).map f.f := (rfl)

attribute [local instance] endofunctorMonoidalCategory in
/-- The monoidal structure of the central action: its tensorator and unit are the inverse action
associator and unitor. -/
noncomputable def actionFunctorCoreMonoidal : (actionFunctor R C M).CoreMonoidal where
  εIso := ModuleFunctor.isoMk (by exact (actionUnitNatIso C M).symm) ⟨fun c m => by
    rw [ModuleFunctor.tensorUnit_μₗ]
    change 𝟙 (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).inv = c ⊴ₗ (λₗ m).inv ≫
      Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M (𝟙_ (Center C))).toFunctor c m
    rw [Category.id_comp, actionModuleFunctor_μₗ]
    exact HalfBraiding.actionLineator_tensorUnit _ (fun c ↦ by simp) c m⟩
  μIso Z Z' := ModuleFunctor.isoMk
    (NatIso.ofComponents (fun m => (αₗ Z.1 Z'.1 m).symm) fun {m m'} f => by
      change Z.1 ⊴ₗ Z'.1 ⊴ₗ f ≫ (αₗ Z.1 Z'.1 m').inv = (αₗ Z.1 Z'.1 m).inv ≫ (Z.1 ⊗ Z'.1) ⊴ₗ f
      simp) ⟨fun c m => by
    rw [ModuleFunctor.tensorObj_μₗ]
    change (Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z).toFunctor c (Z'.1 ⊙ₗ m) ≫
        Z.1 ⊴ₗ Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M Z').toFunctor c m) ≫
        (αₗ Z.1 Z'.1 (c ⊙ₗ m)).inv = c ⊴ₗ (αₗ Z.1 Z'.1 m).inv ≫
          Functor.LaxLeftLinear.μₗ (actionModuleFunctor R M (Z ⊗ Z')).toFunctor c m
    simp only [actionModuleFunctor_μₗ]
    exact (Category.assoc _ _ _).trans
      (HalfBraiding.actionLineator_tensor Z.2 Z'.2 (Z ⊗ Z').2 (fun c ↦ by simp) c m)⟩
  μIso_hom_natural_left {Z Z'} f Z'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_left (curriedActionMop C M) f.f Z''.1)
  μIso_hom_natural_right {Z Z'} Z'' f := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.μ_natural_right (curriedActionMop C M) Z''.1 f.f)
  associativity Z Z' Z'' := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.associativity (curriedActionMop C M) Z.1 Z'.1 Z''.1)
  left_unitality Z := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.left_unitality (curriedActionMop C M) Z.1)
  right_unitality Z := by
    ext m
    exact congrArg (fun t => t.unmop.app m)
      (Functor.LaxMonoidal.right_unitality (curriedActionMop C M) Z.1)

noncomputable instance : (actionFunctor R C M).Monoidal :=
  (actionFunctorCoreMonoidal R C M).toMonoidal

open Functor.LaxMonoidal in
variable {C M} in
/-- The tensorator of the central action is the inverse action associator. -/
@[simp] theorem actionFunctor_μ_val_app (Z Z' : Center C) (m : M) :
    (μ (actionFunctor R C M) Z Z').val.app m = (αₗ Z.1 Z'.1 m).inv := by
  rfl

open Functor.LaxMonoidal in
variable {C M} in
/-- The unit of the central action is the inverse action unitor. -/
@[simp] theorem actionFunctor_ε_val_app (m : M) :
    (ε (actionFunctor R C M)).val.app m = (λₗ m).inv := by
  rfl

end CategoryTheory.Center

end
