/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Opposite.Linear

/-!
# Module objects in a preadditive category form a preadditive category

Let a monoidal category `C` act on the left on a preadditive category `D`, and let `A` be a monoid
object of `C` whose action functor `A ⊙ₗ -` is additive. Then sums, negatives and the zero of
morphisms of `D` between module objects are morphisms of module objects, so `Mod D A` is
preadditive, and the forgetful functor `Mod D A ⥤ D` is additive. If `D` is `R`-linear and
`A ⊙ₗ -` is `R`-linear, then `Mod D A` is `R`-linear.

For a preadditive (`R`-linear) monoidal category `C` and a monoid object `A`, this applies to the
right `A`-modules `Mod Cᴹᵒᵖ (mop A)` of `TauCeti.CategoryTheory.Monoidal.Mod.OneSided`, and the
left action `X ⊙ₗ M = X ⊗ M` of `C` on them (`Mod.rightModLeftAction`) is by additive
(`R`-linear) functors. Right modules thus form a module category in the sense of
`TauCeti.ModuleFunctor`, whose module endofunctors are the input of the Eilenberg–Watts
comparison with bimodules.
-/

@[expose] public section

namespace CategoryTheory.Mod

open MonoidalCategory MonoidalLeftAction

universe v₁ v₂ u₁ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] {A : C} [MonObj A]

section Preadditive

variable [Preadditive D] [(actionLeft D A).Additive]

omit [MonObj A] in
/-- `A ⊙ₗ -` preserves this operation on morphisms. -/
theorem actionHomRight_add {X Y : D} (f g : X ⟶ Y) : A ⊴ₗ (f + g) = A ⊴ₗ f + A ⊴ₗ g :=
  (actionLeft D A).map_add

omit [MonObj A] in
/-- `A ⊙ₗ -` preserves this operation on morphisms. -/
theorem actionHomRight_neg {X Y : D} (f : X ⟶ Y) : A ⊴ₗ (-f) = -(A ⊴ₗ f) :=
  (actionLeft D A).map_neg

omit [MonObj A] in
/-- `A ⊙ₗ -` preserves this operation on morphisms. -/
theorem actionHomRight_zero (X Y : D) : A ⊴ₗ (0 : X ⟶ Y) = 0 :=
  (actionLeft D A).map_zero X Y

variable {M N : Mod D A}

instance homZero : Zero (M ⟶ N) := ⟨Hom.mk' 0 (by simp [actionHomRight_zero])⟩

instance homAdd : Add (M ⟶ N) := ⟨fun f g ↦ Hom.mk' (f.hom + g.hom) (by
  simp [actionHomRight_add, Preadditive.comp_add, Preadditive.add_comp])⟩

instance homNeg : Neg (M ⟶ N) := ⟨fun f ↦ Hom.mk' (-f.hom) (by simp [actionHomRight_neg])⟩

instance homSub : Sub (M ⟶ N) := ⟨fun f g ↦ Hom.mk' (f.hom - g.hom) (by
  simp [sub_eq_add_neg, actionHomRight_add, actionHomRight_neg, Preadditive.comp_add,
    Preadditive.add_comp])⟩

instance homNSMul : SMul ℕ (M ⟶ N) := ⟨fun n f ↦ Hom.mk' (n • f.hom) (by
  rw [Preadditive.comp_nsmul, show A ⊴ₗ (n • f.hom) = n • (A ⊴ₗ f.hom) from
    (actionLeft D A).map_nsmul, Preadditive.nsmul_comp, IsModHom.smul_hom])⟩

instance homZSMul : SMul ℤ (M ⟶ N) := ⟨fun n f ↦ Hom.mk' (n • f.hom) (by
  rw [Preadditive.comp_zsmul, show A ⊴ₗ (n • f.hom) = n • (A ⊴ₗ f.hom) from
    (actionLeft D A).map_zsmul, Preadditive.zsmul_comp, IsModHom.smul_hom])⟩

/-- The underlying morphism of the zero morphism is zero. -/
@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := (rfl)

/-- Sums of module morphisms are computed in `D`. -/
@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := (rfl)

/-- Negatives of module morphisms are computed in `D`. -/
@[simp] theorem neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := (rfl)

/-- Differences of module morphisms are computed in `D`. -/
@[simp] theorem sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := (rfl)

/-- Natural multiples of module morphisms are computed in `D`. -/
theorem nsmul_hom (n : ℕ) (f : M ⟶ N) : (n • f).hom = n • f.hom := (rfl)

/-- Integer multiples of module morphisms are computed in `D`. -/
theorem zsmul_hom (n : ℤ) (f : M ⟶ N) : (n • f).hom = n • f.hom := (rfl)

instance homAddCommGroup : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup (fun f : M ⟶ N ↦ f.hom) (fun _ _ h ↦ hom_ext _ _ h)
    (rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

variable (D A) in
/-- Module objects over `A` in a preadditive category on which `A` acts additively form a
preadditive category. -/
instance preadditive : Preadditive (Mod D A) where
  add_comp _ _ _ _ _ _ := hom_ext _ _ (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext _ _ (Preadditive.comp_add _ _ _ _ _ _)

instance forget_additive : (forget (A := A) (D := D)).Additive where

end Preadditive

section Linear

variable (R : Type*) [Semiring R] [Preadditive D] [Linear R D] [(actionLeft D A).Additive]
  [(actionLeft D A).Linear R]

variable {M N : Mod D A}

instance homSMul : SMul R (M ⟶ N) := ⟨fun r f ↦ Hom.mk' (r • f.hom) (by
  rw [Linear.comp_smul, show A ⊴ₗ (r • f.hom) = r • (A ⊴ₗ f.hom) from
    (actionLeft D A).map_smul r f.hom, Linear.smul_comp, IsModHom.smul_hom])⟩

omit [(actionLeft D A).Additive] in
/-- Scalar multiples of module morphisms are computed in `D`. -/
@[simp] theorem smul_hom (r : R) (f : M ⟶ N) : (r • f).hom = r • f.hom := (rfl)

instance homModule : Module R (M ⟶ N) :=
  Function.Injective.module R ⟨⟨fun f : M ⟶ N ↦ f.hom, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ hom_ext _ _ h) (fun _ _ ↦ rfl)

variable (D A) in
/-- Module objects over `A` in an `R`-linear category on which `A` acts `R`-linearly form an
`R`-linear category. -/
instance linear : Linear R (Mod D A) where
  smul_comp _ _ _ _ _ _ := hom_ext _ _ (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext _ _ (Linear.comp_smul _ _ _ _ _ _)

instance forget_linear : (forget (A := A) (D := D)).Linear R where

end Linear

end General

section RightModules

open MonoidalOpposite

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] (A : C) [MonObj A]

instance additive_actionLeft_mop : (actionLeft Cᴹᵒᵖ (mop A)).Additive :=
  inferInstanceAs (MonoidalCategory.tensorLeft (mop A)).Additive

/-- The left action of `C` on right `A`-modules is by additive functors. -/
theorem additive_actionLeft_rightModLeftAction (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    (actionLeft (Mod Cᴹᵒᵖ (mop A)) X).Additive :=
  letI := rightModLeftAction (C := C) (A := A)
  { map_add := fun {M N f g} ↦ hom_ext _ _ (Quiver.Hom.unmop_inj (by
      change X ◁ (f.hom + g.hom).unmop = X ◁ f.hom.unmop + X ◁ g.hom.unmop
      rw [unmop_add, MonoidalPreadditive.whiskerLeft_add])) }

variable (R : Type*) [Semiring R] [Linear R C] [MonoidalLinear R C]

instance linear_actionLeft_mop : (actionLeft Cᴹᵒᵖ (mop A)).Linear R :=
  inferInstanceAs ((MonoidalCategory.tensorLeft (mop A)).Linear R)

/-- The left action of `C` on right `A`-modules is by `R`-linear functors. -/
theorem linear_actionLeft_rightModLeftAction (X : C) :
    letI := rightModLeftAction (C := C) (A := A)
    letI := additive_actionLeft_rightModLeftAction A X
    (actionLeft (Mod Cᴹᵒᵖ (mop A)) X).Linear R :=
  letI := rightModLeftAction (C := C) (A := A)
  letI := additive_actionLeft_rightModLeftAction A X
  { map_smul := fun {M N} f r ↦ hom_ext _ _ (Quiver.Hom.unmop_inj (by
      change X ◁ (r • f.hom).unmop = r • X ◁ f.hom.unmop
      rw [unmop_smul, MonoidalLinear.whiskerLeft_smul])) }

end RightModules

end CategoryTheory.Mod
