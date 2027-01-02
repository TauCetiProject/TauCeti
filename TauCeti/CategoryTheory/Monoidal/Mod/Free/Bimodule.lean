/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided

/-!
# The right-free bimodule on a left module

For independent internal monoids `A` and `B`, a left `A`-module `M` generates the
`A`-`B`-bimodule `M ⊗ B`: the left action is the one of `M`, and the right action multiplies
the free factor. This is left adjoint to forgetting the right action. The unit inserts the unit of
`B` after the inverse right unitor, and the counit at a bimodule `X` is its right action.
Neither needs a braiding, commutativity or ambient colimit.

## Main results

* `CategoryTheory.Mod.rightFreeFunctor`: the right-free bimodule on a left module.
* `CategoryTheory.Mod.rightFreeAdjunction`: the adjunction
  `rightFreeFunctor ⊣ Bimod.toLeftMod A B`, with unit `CategoryTheory.Mod.rightFreeUnit` and
  counit `Bimod.rightPresentationProjection`.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Mod

open MonoidalCategory MonoidalOpposite _root_.CategoryTheory.MonObj
open _root_.CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Multiplication on the free right factor, retaining the left action. -/
def rightFreeMultiplicationLeft (M : Mod C A.X) :
    (Mod.tensorLeft ((Mod.tensorLeft M).obj B.X)).obj B.X ⟶
      (Mod.tensorLeft M).obj B.X :=
  (Mod.tensorLeftAssocIso M B.X B.X).inv ≫ (Mod.tensorLeft M).map μ[B.X]

/-- The multiplication acts on the last two factors. -/
@[simp]
theorem rightFreeMultiplicationLeft_hom (M : Mod C A.X) :
    (rightFreeMultiplicationLeft (B := B) M).hom =
      (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X] := by
  simp only [rightFreeMultiplicationLeft, Mod.comp_hom', Mod.tensorLeftAssocIso_inv_hom,
    Mod.Hom.mk'_hom]

/-- A right-free bimodule on a left module, with its left action unchanged. -/
abbrev rightFree (M : Mod C A.X) : Bimod A B where
  X := M.X ⊗ B.X
  actLeft := ((Mod.tensorLeft M).obj B.X).mod.smul
  one_actLeft := by
    let L := (Mod.tensorLeft M).obj B.X
    let := L.mod
    exact ModObj.one_smul_self A.X L.X
  left_assoc := by
    let L := (Mod.tensorLeft M).obj B.X
    let := L.mod
    exact ModObj.mul_smul_self A.X L.X
  actRight := (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X]
  -- The right action is the free right `B`-module action on `M.X`. Both right-module axioms are
  -- the ones `Bimod.ofRightMod` already transports out of the monoidal opposite, so neither is
  -- re-derived here.
  actRight_one := by
    have h := ((_root_.Bimod.ofRightMod B).obj
      ((TauCeti.freeMod (mop B.X)).obj (mop M.X))).actRight_one
    rwa [_root_.Bimod.ofRightMod_obj_actRight, TauCeti.freeMod_mop_smul_unmop] at h
  right_assoc := by
    have h := ((_root_.Bimod.ofRightMod B).obj
      ((TauCeti.freeMod (mop B.X)).obj (mop M.X))).right_assoc
    rwa [_root_.Bimod.ofRightMod_obj_actRight, TauCeti.freeMod_mop_smul_unmop] at h
  middle_assoc := by
    -- The two actions commute because the free multiplication is a map of left modules. The
    -- `change` only spells out `IsModHom.smul_hom` for the two tensor-functor objects: their
    -- `ModObj` instances come from the unexposed `Mod.tensorLeftModObj`, so `Mod.tensorLeft_smul`
    -- does not match until the actions are restated as `.mod.smul`.
    have h := (rightFreeMultiplicationLeft (B := B) M).isModHom.smul_hom
    change ((Mod.tensorLeft ((Mod.tensorLeft M).obj B.X)).obj B.X).mod.smul ≫
        (rightFreeMultiplicationLeft (B := B) M).hom =
      A.X ◁ (rightFreeMultiplicationLeft (B := B) M).hom ≫
        ((Mod.tensorLeft M).obj B.X).mod.smul at h
    rw [Mod.tensorLeft_smul ((Mod.tensorLeft M).obj B.X) B.X] at h
    simp only [Category.assoc] at h
    simpa only [rightFreeMultiplicationLeft_hom] using (Iso.inv_comp_eq _).1 h

/-- Forgetting the right-free action recovers the native right tensor of left modules. Not a
`simp` lemma: `toLeftMod` is reducible, so `simp` reduces its object projection before this
left-hand side could match. -/
theorem toLeftMod_rightFree (M : Mod C A.X) :
    (toLeftMod A B).obj (rightFree (B := B) M) =
      (Mod.tensorLeft M).obj B.X := rfl

/-- Right-free extension of a map of left modules. -/
def rightFreeMap {M N : Mod C A.X} (f : M ⟶ N) :
    rightFree (B := B) M ⟶ rightFree (B := B) N where
  hom := f.hom ▷ B.X
  left_act_hom := IsModHom.smul_hom (f := ((Mod.tensorRight B.X).map f).hom)
  right_act_hom := by
    -- Right linearity is naturality of the multiplication of the free right-module monad.
    have h := (Monad.mu_naturality C (TauCeti.freeRightModAdjunction B.X).toMonad f.hom).symm
    simp only [TauCeti.freeRightModAdjunction_toMonad_μ_app,
      TauCeti.freeRightModAdjunction_toMonad_map, Functor.comp_obj,
      TauCeti.freeRightModAdjunction_toMonad_obj] at h
    -- With every monad map and object normalized, `h` is the goal up to the reducible `rightFree`.
    exact h

/-- Right-free extension tensors the carrier map on the right. -/
@[simp]
theorem rightFreeMap_hom {M N : Mod C A.X} (f : M ⟶ N) :
    (rightFreeMap (B := B) f).hom = f.hom ▷ B.X := (rfl)

/-- Right-free extension preserves identities. -/
@[simp]
theorem rightFreeMap_id (M : Mod C A.X) :
    rightFreeMap (B := B) (𝟙 M) = 𝟙 (rightFree (B := B) M) := by
  apply Bimod.hom_ext
  simp only [rightFreeMap_hom, Mod.id_hom', Bimod.id_hom', id_whiskerRight]

/-- Right-free extension preserves composition. -/
@[simp, reassoc]
theorem rightFreeMap_comp {L M N : Mod C A.X} (f : L ⟶ M) (g : M ⟶ N) :
    rightFreeMap (B := B) (f ≫ g) = rightFreeMap f ≫ rightFreeMap g := by
  apply Bimod.hom_ext
  simp only [rightFreeMap_hom, Mod.comp_hom', Bimod.comp_hom', comp_whiskerRight]

/-- Forgetting the right action of a right-free extension gives the native right tensor of the
map. Not a `simp` lemma, for the same reason as `toLeftMod_rightFree`. -/
theorem toLeftMod_map_rightFreeMap {M N : Mod C A.X} (f : M ⟶ N) :
    (toLeftMod A B).map (rightFreeMap (B := B) f) = (Mod.tensorRight B.X).map f :=
  Mod.hom_ext _ _ (rfl)

/-- The functor adjoining a free right action while retaining the left action. Exposed so that
its objects reduce to `rightFree` in the statements of the presentation. -/
@[expose]
def rightFreeFunctor : Mod C A.X ⥤ Bimod A B where
  obj := rightFree
  map := rightFreeMap
  map_id := rightFreeMap_id
  map_comp := rightFreeMap_comp

/-- The right-free functor adjoins the free right action. -/
@[simp]
theorem rightFreeFunctor_obj (M : Mod C A.X) :
    (rightFreeFunctor (A := A) (B := B)).obj M = rightFree M := rfl

/-- The right-free functor tensors a map of left modules on the right. -/
@[simp]
theorem rightFreeFunctor_map {M N : Mod C A.X} (f : M ⟶ N) :
    (rightFreeFunctor (A := A) (B := B)).map f = rightFreeMap f := rfl

/-- Append the right monoid unit to a left module. No right action is needed, so this is
defined for an arbitrary `M : Mod C A.X`; it is the unit of `rightFreeAdjunction`. -/
def rightFreeUnit (M : Mod C A.X) : M ⟶ (Mod.tensorLeft M).obj B.X :=
  (Mod.tensorLeftUnitIso M).inv ≫ (Mod.tensorLeft M).map η[B.X]

/-- Unit insertion is the inverse right unitor followed by the monoid unit. -/
@[simp]
theorem rightFreeUnit_hom (M : Mod C A.X) :
    (rightFreeUnit (B := B) M).hom = (ρ_ M.X).inv ≫ M.X ◁ η[B.X] := by
  simp only [rightFreeUnit, Mod.comp_hom', Mod.tensorLeftUnitIso_inv_hom, Mod.Hom.mk'_hom]

/-- Unit insertion is natural in maps of left modules; no right action is involved. This is the
naturality input of `rightFreeAdjunction`. -/
@[reassoc]
theorem rightFreeUnit_naturality {M N : Mod C A.X} (f : M ⟶ N) :
    rightFreeUnit (B := B) M ≫ (Mod.tensorRight B.X).map f = f ≫ rightFreeUnit (B := B) N := by
  apply Mod.hom_ext
  -- Unit insertion is the unit of the free right-module monad and this is its naturality.
  have h := (Monad.unit_naturality C (TauCeti.freeRightModAdjunction B.X).toMonad f.hom).symm
  simp only [Adjunction.toMonad_η, Functor.id_obj,
    TauCeti.freeRightModAdjunction_unit_app, TauCeti.freeRightModAdjunction_toMonad_map,
    TauCeti.freeRightModAdjunction_toMonad_obj] at h
  simpa only [Mod.comp_hom', rightFreeUnit_hom, Mod.Hom.mk'_hom] using h

end CategoryTheory.Mod

namespace Bimod

open CategoryTheory CategoryTheory.Bimod CategoryTheory.Mod
open MonoidalCategory CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Append the right monoid unit to a bimodule, as a map of left modules. -/
abbrev rightPresentationSection (X : Bimod A B) :
    (toLeftMod A B).obj X ⟶ (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X :=
  rightFreeUnit (B := B) ((toLeftMod A B).obj X)

/-- The section inserts the unit after the inverse right unitor on the carrier. Not a `simp`
lemma: `rightPresentationSection` is reducible, so `CategoryTheory.Mod.rightFreeUnit_hom`
already rewrites it. -/
theorem rightPresentationSection_hom (X : Bimod A B) :
    (rightPresentationSection X).hom = (ρ_ X.X).inv ≫ X.X ◁ η[B.X] :=
  rightFreeUnit_hom _

/-- The right action is left-linear by the commuting bimodule action law. -/
def rightPresentationProjectionLeft (X : Bimod A B) :
    (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X ⟶ (toLeftMod A B).obj X :=
  Mod.Hom.mk' (M := (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X)
    (N := (toLeftMod A B).obj X) X.actRight (by
    -- `Mod.Hom.mk'` asks for left linearity with the bundled actions, whose `ModObj` instances
    -- come from the unexposed `Mod.tensorLeftModObj`. The `change` restates them as `.mod.smul`
    -- so that `Mod.tensorLeft_smul` and `toLeftMod_smul` apply, and writes the carrier
    -- `((toLeftMod A B).obj X).X` of the reducible `toLeftMod` as `X.X`.
    change ((Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X).mod.smul ≫
        X.actRight = A.X ◁ X.actRight ≫ X.actLeft
    rw [Mod.tensorLeft_smul ((toLeftMod A B).obj X) B.X]
    simp only [toLeftMod_smul, Category.assoc, X.middle_assoc,
      Iso.inv_hom_id_assoc])

/-- The left-module projection has the original right action on its carrier. -/
@[simp]
theorem rightPresentationProjectionLeft_hom (X : Bimod A B) :
    (rightPresentationProjectionLeft X).hom = X.actRight := (rfl)

/-- The unit insertion splits the right-action projection in left modules. This is the right
triangle identity of `CategoryTheory.Mod.rightFreeAdjunction`. -/
@[reassoc (attr := simp)]
theorem rightPresentationSection_projection (X : Bimod A B) :
    rightPresentationSection X ≫ rightPresentationProjectionLeft X =
      𝟙 ((toLeftMod A B).obj X) := by
  apply Mod.hom_ext
  simp only [Mod.comp_hom', Mod.id_hom', rightPresentationSection_hom,
    rightPresentationProjectionLeft_hom, Category.assoc, X.actRight_one, Iso.inv_hom_id]

/-- The action projection, now as a morphism of bimodules: the counit of
`CategoryTheory.Mod.rightFreeAdjunction`. -/
def rightPresentationProjection (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj X) ⟶ X where
  hom := X.actRight
  left_act_hom := (rightPresentationProjectionLeft X).isModHom.smul_hom
  right_act_hom := by
    -- The right action of the `abbrev` `rightFree` is the free one, so the claim is the
    -- right-action associativity of `X`.
    dsimp only
    exact (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).1 X.right_assoc)

/-- The projection retains the original right action. -/
@[simp]
theorem rightPresentationProjection_hom (X : Bimod A B) :
    (rightPresentationProjection X).hom = X.actRight := (rfl)

/-- Forgetting the right action of the bimodule projection gives the left-module projection.
Not a `simp` lemma, for the same reason as `CategoryTheory.Mod.toLeftMod_rightFree`. -/
theorem toLeftMod_map_rightPresentationProjection (X : Bimod A B) :
    (toLeftMod A B).map (rightPresentationProjection X) = rightPresentationProjectionLeft X :=
  Mod.hom_ext _ _ (rfl)

/-- The action projection is natural as a map of bimodules. This is the naturality input of
`CategoryTheory.Mod.rightFreeAdjunction`. -/
@[reassoc]
theorem rightPresentationProjection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((toLeftMod A B).map f) ≫ rightPresentationProjection Y =
      rightPresentationProjection X ≫ f := by
  apply Bimod.hom_ext
  exact f.right_act_hom.symm

end Bimod

namespace CategoryTheory.Mod

open MonoidalCategory _root_.CategoryTheory.MonObj
open _root_.CategoryTheory.Bimod _root_.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- **Unit insertion splits the free right action**: for an arbitrary left module `M`, inserting
the unit and then multiplying the two free factors is the identity of `M ⊗ B`. This is the left
triangle identity of `rightFreeAdjunction`. -/
@[reassoc (attr := simp)]
theorem rightFreeMap_rightFreeUnit_projection (M : Mod C A.X) :
    rightFreeMap (rightFreeUnit (B := B) M) ≫
        rightPresentationProjection (rightFree (B := B) M) =
      𝟙 (rightFree (B := B) M) := by
  apply Bimod.hom_ext
  -- This is the right unit law of the free right-module monad at the carrier of `M`.
  have h := (TauCeti.freeRightModAdjunction B.X).toMonad.right_unit M.X
  simp only [Adjunction.toMonad_η, TauCeti.freeRightModAdjunction_unit_app,
    TauCeti.freeRightModAdjunction_toMonad_map, TauCeti.freeRightModAdjunction_toMonad_μ_app,
    TauCeti.freeRightModAdjunction_toMonad_obj] at h
  simpa only [Bimod.comp_hom', Bimod.id_hom', rightFreeMap_hom, rightFreeUnit_hom,
    rightPresentationProjection_hom] using h

/-- **The right-free bimodule is free on a left module**: adjoining the free right action is left
adjoint to forgetting it. The unit is `rightFreeUnit` and the counit is the right action
`Bimod.rightPresentationProjection`; see `rightFreeAdjunction_unit_app` and
`rightFreeAdjunction_counit_app`. -/
def rightFreeAdjunction : rightFreeFunctor (A := A) (B := B) ⊣ toLeftMod A B where
  unit :=
    { app := fun M ↦ rightFreeUnit M
      naturality := fun _ _ f ↦ (rightFreeUnit_naturality f).symm }
  counit :=
    { app := fun X ↦ rightPresentationProjection X
      naturality := fun _ _ f ↦ rightPresentationProjection_naturality f }
  left_triangle_components M := rightFreeMap_rightFreeUnit_projection M
  right_triangle_components X := rightPresentationSection_projection X

/-- The unit of the right-free adjunction inserts the unit of `B`. -/
@[simp]
theorem rightFreeAdjunction_unit_app (M : Mod C A.X) :
    (rightFreeAdjunction (A := A) (B := B)).unit.app M = rightFreeUnit M := (rfl)

/-- The counit of the right-free adjunction is the right action. -/
@[simp]
theorem rightFreeAdjunction_counit_app (X : Bimod A B) :
    (rightFreeAdjunction (A := A) (B := B)).counit.app X = rightPresentationProjection X := (rfl)

/-- Bimodule maps out of `M ⊗ B` restrict along unit insertion. Not a `simp` lemma: the
left-hand side mentions `(toLeftMod A B).obj X`, whose projection `simp` reduces first. -/
theorem rightFreeAdjunction_homEquiv_apply (M : Mod C A.X) (X : Bimod A B)
    (g : rightFreeFunctor.obj M ⟶ X) :
    (rightFreeAdjunction (A := A) (B := B)).homEquiv M X g =
      rightFreeUnit (B := B) M ≫ (toLeftMod A B).map g := by
  rw [Adjunction.homEquiv_unit, rightFreeAdjunction_unit_app]
  rfl

/-- Left-module maps out of `M` extend along the right action of the target. -/
theorem rightFreeAdjunction_homEquiv_symm_apply (M : Mod C A.X) (X : Bimod A B)
    (f : M ⟶ (toLeftMod A B).obj X) :
    ((rightFreeAdjunction (A := A) (B := B)).homEquiv M X).symm f =
      rightFreeMap f ≫ rightPresentationProjection X := by
  rw [Adjunction.homEquiv_counit, rightFreeAdjunction_counit_app, rightFreeFunctor_map]
  rfl

end CategoryTheory.Mod
