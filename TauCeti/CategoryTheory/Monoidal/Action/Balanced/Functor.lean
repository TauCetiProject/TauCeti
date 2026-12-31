/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.Balanced.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Bifunctors with a given balance and balanced transformations

The morphisms preserve the three-variable natural balance of DSPS Definition 3.1,
author manuscript p. 15. This category is the coherence part of the target of the
balanced product's representing equivalence; separate additivity, linearity and right
exactness are additional requirements on its objects.

Integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

variable (C M N P : Type*) [Category C] [MonoidalCategory C]
  [Category M] [Category N] [Category P]
  [MonoidalRightAction C M] [MonoidalLeftAction C N]

/-- A bifunctor with its complete natural balance. -/
structure BalancedBifunctor where
  /-- The underlying bifunctor. -/
  toFunctor : M ⥤ N ⥤ P
  /-- Its three-variable natural balance and tensor and unit equations. -/
  balance : BifunctorBalance C toFunctor

namespace BalancedBifunctor

variable {C M N P}

/-- A natural transformation preserving the balance. -/
structure Hom (F G : BalancedBifunctor C M N P) where
  /-- The underlying natural transformation in both variables. -/
  hom : F.toFunctor ⟶ G.toFunctor
  /-- The balance square. -/
  balance (m : M) (c : C) (n : N) :
    (F.balance.iso m c n).hom ≫ (hom.app m).app (c ⊙ₗ n) =
      (hom.app (m ⊙ᵣ c)).app n ≫ (G.balance.iso m c n).hom

@[ext] theorem Hom.ext {F G : BalancedBifunctor C M N P} {f g : Hom F G}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Balanced transformations form a category by ordinary vertical composition. -/
instance : Category (BalancedBifunctor C M N P) where
  Hom := Hom
  id F := ⟨𝟙 F.toFunctor, by intros; simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    intro m c n
    simp only [NatTrans.comp_app, Category.assoc]
    rw [← Category.assoc, f.balance, Category.assoc, g.balance]
    ⟩
  id_comp f := by apply Hom.ext; exact Category.id_comp f.hom
  comp_id f := by apply Hom.ext; exact Category.comp_id f.hom
  assoc f g h := by apply Hom.ext; exact Category.assoc f.hom g.hom h.hom

/-- Forgetting the identity gives the identity natural transformation. -/
@[simp] theorem id_hom (F : BalancedBifunctor C M N P) :
    (𝟙 F : F ⟶ F).hom = 𝟙 F.toFunctor := rfl

/-- Forgetting a composite gives ordinary vertical composition. -/
@[simp] theorem comp_hom {F G H : BalancedBifunctor C M N P} (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Bundle a balanced natural isomorphism in the category of balanced bifunctors. -/
@[expose] def isoMk {F G : BalancedBifunctor C M N P}
    (i : BalancedIso C F.balance G.balance) : F ≅ G where
  hom := ⟨i.iso.hom, i.balance⟩
  inv := ⟨i.iso.inv, by
    intro m c n
    change (G.balance.iso m c n).hom ≫ ((i.iso.app m).app (c ⊙ₗ n)).inv =
      ((i.iso.app (m ⊙ᵣ c)).app n).inv ≫ (F.balance.iso m c n).hom
    rw [Eq.comm, Iso.inv_comp_eq, ← Category.assoc, Eq.comm, Iso.comp_inv_eq]
    exact (i.balance m c n).symm⟩
  hom_inv_id := by apply Hom.ext; exact i.iso.hom_inv_id
  inv_hom_id := by apply Hom.ext; exact i.iso.inv_hom_id

/-- Forget the balance while retaining the same underlying natural transformation. -/
@[expose] def forget : BalancedBifunctor C M N P ⥤ M ⥤ N ⥤ P where
  obj F := F.toFunctor
  map f := f.hom

/-- A native left-linear transformation preserves the induced second-variable balances. -/
@[expose] def precomposeLeftMap (B : BalancedBifunctor C M N P) {L L' : N ⥤ N}
    [L.LeftLinear C] [L'.LeftLinear C] (τ : L ⟶ L') [NatTrans.IsLeftLinear τ C] :
    (⟨B.toFunctor ⋙ (Functor.whiskeringLeft N N P).obj L,
      B.balance.precomposeLeft L⟩ : BalancedBifunctor C M N P) ⟶
    ⟨B.toFunctor ⋙ (Functor.whiskeringLeft N N P).obj L', B.balance.precomposeLeft L'⟩ where
  hom := ((Functor.whiskeringLeft M (N ⥤ P) (N ⥤ P)).obj B.toFunctor).map
    ((Functor.whiskeringLeft N N P).map τ)
  balance m c n := by
    simp only [BifunctorBalance.precomposeLeft, Iso.trans_hom, Category.assoc]
    change (B.balance.iso m c (L.obj n)).hom ≫
      (B.toFunctor.obj m).map (Functor.LaxLeftLinear.μₗ L c n) ≫
        (B.toFunctor.obj m).map (τ.app (c ⊙ₗ n)) =
      (B.toFunctor.obj (m ⊙ᵣ c)).map (τ.app n) ≫
        (B.balance.iso m c (L'.obj n)).hom ≫
          (B.toFunctor.obj m).map (Functor.LaxLeftLinear.μₗ L' c n)
    rw [B.balance.naturality_last_assoc]
    simp only [← Functor.map_comp, NatTrans.IsLeftLinear.μₗ_comp_app]

/-- Postcomposition by functors and natural transformations preserves the complete balance. -/
@[expose] def postcomposeFunctor {Q : Type*} [Category Q] (B : BalancedBifunctor C M N P) :
    (P ⥤ Q) ⥤ BalancedBifunctor C M N Q where
  obj F := ⟨B.toFunctor ⋙ (Functor.whiskeringRight N P Q).obj F, B.balance.postcompose F⟩
  map η := ⟨((Functor.whiskeringLeft M (N ⥤ P) (N ⥤ Q)).obj B.toFunctor).map
    ((Functor.whiskeringRight N P Q).map η), by
      intro m c n
      change _ ≫ η.app ((B.toFunctor.obj m).obj (c ⊙ₗ n)) =
        η.app ((B.toFunctor.obj (m ⊙ᵣ c)).obj n) ≫ _
      exact η.naturality (B.balance.iso m c n).hom⟩
  map_id F := by apply Hom.ext; ext m n; simp
  map_comp η θ := by apply Hom.ext; ext m n; simp

/-- Right middle multiplication, functorial in all balanced bifunctors and actors. -/
@[expose] def middleRightFunctor :
    BalancedBifunctor C M N P ⥤ C ⥤ M ⥤ N ⥤ P :=
  forget ⋙ Functor.whiskeringRight M M (N ⥤ P) ⋙
    (Functor.whiskeringLeft C (M ⥤ M) (M ⥤ N ⥤ P)).obj
      (MonoidalRightAction.curriedAction C M)

/-- Left middle multiplication, functorial in all balanced bifunctors and actors. -/
@[expose] def middleLeftFunctor :
    BalancedBifunctor C M N P ⥤ C ⥤ M ⥤ N ⥤ P :=
  forget ⋙ Functor.whiskeringLeft M (N ⥤ P) (N ⥤ P) ⋙
    (Functor.whiskeringLeft C ((N ⥤ P) ⥤ N ⥤ P) (M ⥤ N ⥤ P)).obj
      (MonoidalLeftAction.curriedAction C N ⋙ Functor.whiskeringLeft N N P)

/-- Middle multiplication is a natural isomorphism in the balanced bifunctor as well as
all three variables. Naturality in a centre morphism follows by its underlying actor map. -/
@[expose] def middleComparison :
    middleRightFunctor (C := C) (M := M) (N := N) (P := P) ≅ middleLeftFunctor :=
  NatIso.ofComponents (fun F => F.balance.middleIso) (fun f => by
    ext c m n
    exact (f.balance m c n).symm)

end BalancedBifunctor

section Linear

variable {M N P}
variable (R : Type*) [Semiring R] [Preadditive M] [Preadditive N] [Preadditive P]
  [Linear R M] [Linear R N] [Linear R P]

/-- The separate additivity, linearity and finite-colimit preservation required by DSPS. -/
class SeparatelyRexLinear (B : M ⥤ N ⥤ P) : Prop where
  /-- Additivity after fixing the first variable. -/
  additive_right (m : M) : (B.obj m).Additive
  /-- Additivity after fixing the second variable. -/
  additive_left (n : N) : (B.flip.obj n).Additive
  /-- Linearity after fixing the first variable. -/
  linear_right (m : M) : (B.obj m).Linear R
  /-- Linearity after fixing the second variable. -/
  linear_left (n : N) : (B.flip.obj n).Linear R
  /-- Right exactness after fixing the first variable. -/
  rex_right (m : M) : Limits.PreservesFiniteColimits (B.obj m)
  /-- Right exactness after fixing the second variable. -/
  rex_left (n : N) : Limits.PreservesFiniteColimits (B.flip.obj n)

attribute [instance] SeparatelyRexLinear.additive_right SeparatelyRexLinear.additive_left
  SeparatelyRexLinear.linear_right SeparatelyRexLinear.linear_left
  SeparatelyRexLinear.rex_right SeparatelyRexLinear.rex_left

variable {C}

/-- Precomposition in the first variable preserves the separate properties. -/
instance (B : M ⥤ N ⥤ P) [SeparatelyRexLinear R B] (L : M ⥤ M)
    [L.Additive] [L.Linear R] [Limits.PreservesFiniteColimits L] :
    SeparatelyRexLinear R (L ⋙ B) where
  additive_right m := inferInstanceAs ((B.obj (L.obj m)).Additive)
  additive_left n := by change (L ⋙ B.flip.obj n).Additive; infer_instance
  linear_right m := inferInstanceAs ((B.obj (L.obj m)).Linear R)
  linear_left n := by change (L ⋙ B.flip.obj n).Linear R; infer_instance
  rex_right m := inferInstanceAs (Limits.PreservesFiniteColimits (B.obj (L.obj m)))
  rex_left n := by
    change Limits.PreservesFiniteColimits (L ⋙ B.flip.obj n)
    infer_instance

/-- Precomposition in the second variable preserves the separate properties. -/
instance (B : M ⥤ N ⥤ P) [SeparatelyRexLinear R B] (L : N ⥤ N)
    [L.Additive] [L.Linear R] [Limits.PreservesFiniteColimits L] :
    SeparatelyRexLinear R (B ⋙ (Functor.whiskeringLeft N N P).obj L) where
  additive_right m := by change (L ⋙ B.obj m).Additive; infer_instance
  additive_left n := inferInstanceAs ((B.flip.obj (L.obj n)).Additive)
  linear_right m := by change (L ⋙ B.obj m).Linear R; infer_instance
  linear_left n := inferInstanceAs ((B.flip.obj (L.obj n)).Linear R)
  rex_right m := by
    change Limits.PreservesFiniteColimits (L ⋙ B.obj m)
    infer_instance
  rex_left n := inferInstanceAs (Limits.PreservesFiniteColimits (B.flip.obj (L.obj n)))

/-- Additive linear right-exact postcomposition preserves the separate properties. -/
instance {Q : Type*} [Category Q] [Preadditive Q] [Linear R Q]
    (B : M ⥤ N ⥤ P) [SeparatelyRexLinear R B] (F : P ⥤ Q)
    [F.Additive] [F.Linear R] [Limits.PreservesFiniteColimits F] :
    SeparatelyRexLinear R (B ⋙ (Functor.whiskeringRight N P Q).obj F) where
  additive_right m := by change (B.obj m ⋙ F).Additive; infer_instance
  additive_left n := by change (B.flip.obj n ⋙ F).Additive; infer_instance
  linear_right m := by change (B.obj m ⋙ F).Linear R; infer_instance
  linear_left n := by change (B.flip.obj n ⋙ F).Linear R; infer_instance
  rex_right m := by
    change Limits.PreservesFiniteColimits (B.obj m ⋙ F)
    infer_instance
  rex_left n := by
    change Limits.PreservesFiniteColimits (B.flip.obj n ⋙ F)
    infer_instance

/-- The DSPS target category consists of separately additive, linear and right-exact balanced
bifunctors. -/
@[expose] def rexLinearBalanced : ObjectProperty (BalancedBifunctor C M N P) :=
  fun F => SeparatelyRexLinear R F.toFunctor

/-- The DSPS source category consists of additive, linear and right-exact functors. -/
@[expose] def rexLinearFunctors : ObjectProperty (M ⥤ P) :=
  fun F => F.Additive ∧ F.Linear R ∧ Limits.PreservesFiniteColimits F

end Linear
end TauCeti
