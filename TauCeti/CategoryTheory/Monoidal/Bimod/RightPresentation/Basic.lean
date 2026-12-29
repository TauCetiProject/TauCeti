/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive

/-!
# Right-free presentations of internal bimodules

For independent internal monoids `A` and `B`, an `A`-`B`-bimodule is the coequalizer
of `(X ⊗ B) ⊗ B ⇉ X ⊗ B ⟶ X`. The two arrows extend the original right action and
multiply the free factors. A common bimodule section inserts the unit between `X` and `B`.

The right-free bimodule `M ⊗ B` on a left `A`-module `M` is free: bimodule maps out of it
correspond to left-module maps out of `M` (`CategoryTheory.Mod.rightFreeHomEquiv`). Unit
insertion needs no right action, so it is defined for an arbitrary left module
(`CategoryTheory.Mod.rightFreeUnit`), together with its naturality and its splitting of the free
multiplication, and specialized to a bimodule afterwards.

After forgetting the right action the coequalizer is split in left `A`-modules. The split
sections instead append the unit at the far right. Descent is restriction to generators;
its right linearity follows directly from the cocone map and the middle unit insertion.
No braiding, commutativity or ambient colimit hypothesis is required.

## Main results

* `CategoryTheory.Mod.rightFreeFunctor`: the right-free bimodule on a left module, and
  `CategoryTheory.Mod.rightFreeHomEquiv`: its universal property.
* `Bimod.rightPresentationCofork` and
  `Bimod.rightPresentationIsColimit`: every bimodule is the coequalizer of its
  right-free presentation, a reflexive pair by
  `Bimod.isReflexivePair_rightPresentation`.
* `Bimod.rightPresentationSplit`: that presentation is a split coequalizer of
  left modules, so every functor out of left modules preserves it.

The `@[expose]` attributes below are exactly the ones whose characteristic lemmas
(`..._hom`, `..._obj`, `..._map`, `..._pt`, `..._π`, `..._desc` and the two split sections) are
`rfl` and therefore need the definitional unfolding to be available outside this module.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, arXiv:1406.4204v3, proof of Theorem 3.3, p. 16. That proof uses this presentation
  in a finite tensor category; the construction here isolates the presentation itself.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Mod

open MonoidalCategory MonoidalOpposite _root_.CategoryTheory.MonObj Limits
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
@[expose]
def rightFreeMap {M N : Mod C A.X} (f : M ⟶ N) :
    rightFree (B := B) M ⟶ rightFree (B := B) N where
  hom := f.hom ▷ B.X
  left_act_hom := IsModHom.smul_hom (f := ((Mod.tensorRight B.X).map f).hom)
  right_act_hom := by
    -- Right linearity is naturality of the multiplication of the free right-module monad.
    have h := (Monad.mu_naturality C (TauCeti.freeRightModAdjunction B.X).toMonad f.hom).symm
    rw [TauCeti.freeRightModAdjunction_toMonad_μ_app,
      TauCeti.freeRightModAdjunction_toMonad_μ_app,
      TauCeti.freeRightModAdjunction_toMonad_map] at h
    exact h

/-- The functor adjoining a free right action while retaining the left action. -/
@[expose]
def rightFreeFunctor : Mod C A.X ⥤ Bimod A B where
  obj := rightFree
  map := rightFreeMap
  map_id M := by apply Bimod.hom_ext; simp [rightFreeMap]
  map_comp f g := by apply Bimod.hom_ext; simp [rightFreeMap]

/-- The right-free functor adjoins the free right action. -/
@[simp]
theorem rightFreeFunctor_obj (M : Mod C A.X) :
    (rightFreeFunctor (A := A) (B := B)).obj M = rightFree M := rfl

/-- The right-free functor tensors a map of left modules on the right. -/
@[simp]
theorem rightFreeFunctor_map {M N : Mod C A.X} (f : M ⟶ N) :
    (rightFreeFunctor (A := A) (B := B)).map f = rightFreeMap f := rfl

/-- Right-free extension tensors the carrier map on the right. -/
@[simp]
theorem rightFreeMap_hom {M N : Mod C A.X} (f : M ⟶ N) :
    (rightFreeMap (B := B) f).hom = f.hom ▷ B.X := rfl

/-- Append the right monoid unit to a left module. No right action is needed, so this is
defined for an arbitrary `M : Mod C A.X`; the bimodule case below is its specialization. -/
def rightFreeUnit (M : Mod C A.X) : M ⟶ (Mod.tensorLeft M).obj B.X :=
  (Mod.tensorLeftUnitIso M).inv ≫ (Mod.tensorLeft M).map η[B.X]

/-- Unit insertion is the inverse right unitor followed by the monoid unit. -/
@[simp]
theorem rightFreeUnit_hom (M : Mod C A.X) :
    (rightFreeUnit (B := B) M).hom = (ρ_ M.X).inv ≫ M.X ◁ η[B.X] := by
  simp only [rightFreeUnit, Mod.comp_hom', Mod.tensorLeftUnitIso_inv_hom, Mod.Hom.mk'_hom]

/-- Unit insertion is natural in maps of left modules; no right action is involved. -/
@[reassoc]
theorem rightFreeUnit_naturality {M N : Mod C A.X} (f : M ⟶ N) :
    rightFreeUnit (B := B) M ≫ (Mod.tensorRight B.X).map f = f ≫ rightFreeUnit (B := B) N := by
  apply Mod.hom_ext
  -- Unit insertion is the unit of the free right-module monad and this is its naturality,
  -- `Monad.unit_naturality`, read on carriers. The monad unit is the adjunction unit by
  -- definition of `Adjunction.toMonad`.
  have hη : (TauCeti.freeRightModAdjunction B.X).toMonad.η =
      (TauCeti.freeRightModAdjunction B.X).unit := rfl
  have h := (Monad.unit_naturality C (TauCeti.freeRightModAdjunction B.X).toMonad f.hom).symm
  rw [hη, TauCeti.freeRightModAdjunction_unit_app, TauCeti.freeRightModAdjunction_unit_app,
    TauCeti.freeRightModAdjunction_toMonad_map] at h
  simp only [Mod.comp_hom', rightFreeUnit_hom, Mod.Hom.mk'_hom]
  -- `h` differs from the goal only in writing `N.X ⊗ B.X` as the monad's object `T.obj N.X`.
  exact h

end CategoryTheory.Mod

namespace Bimod

open CategoryTheory CategoryTheory.Bimod CategoryTheory.Mod
open MonoidalCategory MonoidalOpposite CategoryTheory.MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Append the right monoid unit, as a map of left modules. -/
abbrev rightPresentationSection (X : Bimod A B) :
    (toLeftMod A B).obj X ⟶ (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X :=
  rightFreeUnit (B := B) ((toLeftMod A B).obj X)

/-- The section inserts the unit after the inverse right unitor on the carrier. Not a `simp`
lemma: `rightPresentationSection` is reducible, so `CategoryTheory.Mod.rightFreeUnit_hom`
already rewrites it. -/
theorem rightPresentationSection_hom (X : Bimod A B) :
    (rightPresentationSection X).hom = (ρ_ X.X).inv ≫ X.X ◁ η[B.X] :=
  rightFreeUnit_hom _

/-- Unit insertion is natural in bimodule maps: the specialization of
`CategoryTheory.Mod.rightFreeUnit_naturality` to the forgotten map. -/
@[reassoc]
theorem rightPresentationSection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightPresentationSection X ≫ (Mod.tensorRight B.X).map ((toLeftMod A B).map f) =
      (toLeftMod A B).map f ≫ rightPresentationSection Y :=
  rightFreeUnit_naturality ((toLeftMod A B).map f)

/-- The right action is left-linear by the commuting bimodule action law. -/
@[expose]
def rightPresentationProjectionLeft (X : Bimod A B) :
    (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X ⟶ (toLeftMod A B).obj X :=
  Mod.Hom.mk' (M := (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X)
    (N := (toLeftMod A B).obj X) X.actRight (by
    -- `Mod.Hom.mk'` asks for left linearity with the bundled actions, whose `ModObj` instances
    -- come from the unexposed `Mod.tensorLeftModObj`; the first `change` restates them as
    -- `.mod.smul` so that `Mod.tensorLeft_smul` and `toLeftMod_smul` apply.
    change ((Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X).mod.smul ≫
        X.actRight = A.X ◁ X.actRight ≫ X.actLeft
    rw [Mod.tensorLeft_smul ((toLeftMod A B).obj X) B.X]
    simp only [toLeftMod_smul]
    -- After the two action lemmas the left-hand side is already the composite below; the second
    -- `change` re-brackets it so that `middle_assoc` applies.
    change ((α_ A.X X.X B.X).inv ≫ (X.actLeft ▷ B.X)) ≫ X.actRight =
      A.X ◁ X.actRight ≫ X.actLeft
    simp only [Category.assoc, X.middle_assoc, Iso.inv_hom_id_assoc])

/-- The left-module projection has the original right action on its carrier. -/
@[simp]
theorem rightPresentationProjectionLeft_hom (X : Bimod A B) :
    (rightPresentationProjectionLeft X).hom = X.actRight := rfl

/-- The unit insertion splits the right-action projection in left modules. -/
@[reassoc (attr := simp)]
theorem rightPresentationSection_projection (X : Bimod A B) :
    rightPresentationSection X ≫ rightPresentationProjectionLeft X =
      𝟙 ((toLeftMod A B).obj X) := by
  apply Mod.hom_ext
  simp only [Mod.comp_hom', Mod.id_hom', rightPresentationSection_hom,
    rightPresentationProjectionLeft_hom, Category.assoc, X.actRight_one, Iso.inv_hom_id]

/-- The left-module action projection is natural in bimodule maps. -/
@[reassoc]
theorem rightPresentationProjectionLeft_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    (Mod.tensorRight B.X).map ((toLeftMod A B).map f) ≫
        rightPresentationProjectionLeft Y =
      rightPresentationProjectionLeft X ≫ (toLeftMod A B).map f := by
  apply Mod.hom_ext
  -- On carriers this is exactly right linearity of `f`.
  simpa only [Mod.comp_hom', Mod.Hom.mk'_hom, rightPresentationProjectionLeft_hom] using
    f.right_act_hom.symm

/-- The action projection, now as a morphism of bimodules. -/
@[expose]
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
    (rightPresentationProjection X).hom = X.actRight := rfl

/-- The action projection is natural as a map of bimodules. -/
@[reassoc]
theorem rightPresentationProjection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((toLeftMod A B).map f) ≫ rightPresentationProjection Y =
      rightPresentationProjection X ≫ f := by
  apply Bimod.hom_ext
  exact f.right_act_hom.symm

end Bimod

namespace CategoryTheory.Mod

open MonoidalCategory MonoidalOpposite _root_.CategoryTheory.MonObj Limits
open _root_.CategoryTheory.Bimod _root_.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- **Unit insertion splits the free right action**: for an arbitrary left module `M`, inserting
the unit and then multiplying the two free factors is the identity of `M ⊗ B`. -/
@[reassoc (attr := simp)]
theorem rightFreeMap_rightFreeUnit_projection (M : Mod C A.X) :
    rightFreeMap (rightFreeUnit (B := B) M) ≫
        rightPresentationProjection (rightFree (B := B) M) =
      𝟙 (rightFree (B := B) M) := by
  apply Bimod.hom_ext
  -- This is the right unit law of the free right-module monad at the carrier of `M`.
  have hη : (TauCeti.freeRightModAdjunction B.X).toMonad.η =
      (TauCeti.freeRightModAdjunction B.X).unit := rfl
  have h := (TauCeti.freeRightModAdjunction B.X).toMonad.right_unit M.X
  rw [hη, TauCeti.freeRightModAdjunction_unit_app] at h
  simp only [TauCeti.freeRightModAdjunction_toMonad_map,
    TauCeti.freeRightModAdjunction_toMonad_μ_app,
    TauCeti.freeRightModAdjunction_toMonad_obj] at h
  -- Both carriers are `M.X ⊗ B.X`; the characteristic lemmas name the two composites.
  rw [Bimod.comp_hom', Bimod.id_hom', rightFreeMap_hom, rightFreeUnit_hom,
    rightPresentationProjection_hom]
  exact h

/-- Unit insertion followed by right-free extension is natural in maps of left modules. -/
@[reassoc]
theorem rightFreeMap_rightFreeUnit_naturality {M N : Mod C A.X} (f : M ⟶ N) :
    rightFreeMap (rightFreeUnit (B := B) M) ≫
        rightFreeMap (B := B) ((Mod.tensorRight B.X).map f) =
      rightFreeMap (B := B) f ≫ rightFreeMap (rightFreeUnit (B := B) N) := by
  -- Right-free extension whiskers carriers, so this is `rightFreeUnit_naturality` whiskered by `B`.
  apply Bimod.hom_ext
  have h := congrArg Mod.Hom.hom (rightFreeUnit_naturality (B := B) f)
  rw [Mod.comp_hom', Mod.comp_hom'] at h
  rw [Bimod.comp_hom', Bimod.comp_hom', rightFreeMap_hom, rightFreeMap_hom, rightFreeMap_hom,
    rightFreeMap_hom, ← comp_whiskerRight, ← comp_whiskerRight, h]

/-- **The right-free bimodule is free on a left module**: bimodule maps `M ⊗ B ⟶ X` correspond
to left-module maps `M ⟶ X`, by restriction along unit insertion and by extension along the
right action of `X`. Exposed so that the two direction formulas below are definitional. -/
@[expose]
def rightFreeHomEquiv (M : Mod C A.X) (X : Bimod A B) :
    (rightFree (B := B) M ⟶ X) ≃ (M ⟶ (toLeftMod A B).obj X) where
  toFun g := rightFreeUnit (B := B) M ≫ (toLeftMod A B).map g
  invFun f := rightFreeMap f ≫ rightPresentationProjection X
  left_inv g := by
    dsimp only
    have hmap : rightFreeMap (rightFreeUnit (B := B) M ≫ (toLeftMod A B).map g) =
        rightFreeMap (rightFreeUnit (B := B) M) ≫ rightFreeMap ((toLeftMod A B).map g) :=
      (rightFreeFunctor (A := A) (B := B)).map_comp _ _
    rw [hmap, Category.assoc, rightPresentationProjection_naturality, ← Category.assoc,
      rightFreeMap_rightFreeUnit_projection, Category.id_comp]
  right_inv f := by
    apply Mod.hom_ext
    simp only [Mod.comp_hom', rightFreeUnit_hom, Mod.Hom.mk'_hom, Bimod.comp_hom',
      rightFreeMap_hom, rightPresentationProjection_hom]
    rw [Category.assoc, ← Category.assoc (M.X ◁ η[B.X]), whisker_exchange, Category.assoc,
      X.actRight_one]
    simp

/-- Restriction along unit insertion is the forward direction of the correspondence. This and
`rightFreeHomEquiv_symm_apply` are rewriting lemmas rather than `simp` lemmas: the type of the
equivalence mentions `(toLeftMod A B).obj X`, whose projection `simp` reduces first (`toLeftMod`
is reducible), so a `simp` key for them would never match. -/
theorem rightFreeHomEquiv_apply (M : Mod C A.X) (X : Bimod A B)
    (g : rightFree (B := B) M ⟶ X) :
    rightFreeHomEquiv M X g = rightFreeUnit (B := B) M ≫ (toLeftMod A B).map g := rfl

/-- Extension along the right action is the backward direction of the correspondence. -/
theorem rightFreeHomEquiv_symm_apply (M : Mod C A.X) (X : Bimod A B)
    (f : M ⟶ (toLeftMod A B).obj X) :
    (rightFreeHomEquiv M X).symm f = rightFreeMap f ≫ rightPresentationProjection X := rfl

end CategoryTheory.Mod

namespace Bimod

open CategoryTheory CategoryTheory.Bimod CategoryTheory.Mod
open MonoidalCategory MonoidalOpposite CategoryTheory.MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- The first arrow extends the action of the original bimodule. -/
@[expose]
def rightPresentationD₀ (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj (rightFree (B := B) ((toLeftMod A B).obj X))) ⟶
      rightFree (B := B) ((toLeftMod A B).obj X) :=
  rightFreeMap (rightPresentationProjectionLeft X)

/-- The second arrow multiplies the two free right factors. -/
@[expose]
def rightPresentationD₁ (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj (rightFree (B := B) ((toLeftMod A B).obj X))) ⟶
      rightFree (B := B) ((toLeftMod A B).obj X) :=
  rightPresentationProjection (rightFree (B := B) ((toLeftMod A B).obj X))

/-- The first arrow acts on the original bimodule factor. -/
@[simp]
theorem rightPresentationD₀_hom (X : Bimod A B) :
    (rightPresentationD₀ X).hom = X.actRight ▷ B.X := rfl

/-- The second arrow multiplies the last two factors. -/
@[simp]
theorem rightPresentationD₁_hom (X : Bimod A B) :
    (rightPresentationD₁ X).hom = (α_ X.X B.X B.X).hom ≫ X.X ◁ μ[B.X] := rfl

/-- The action coequalizes the right-free presentation. -/
@[reassoc]
theorem rightPresentation_condition (X : Bimod A B) :
    rightPresentationD₀ X ≫ rightPresentationProjection X =
      rightPresentationD₁ X ≫ rightPresentationProjection X := by
  apply Bimod.hom_ext
  exact (rightPresentationProjection X).right_act_hom.symm

/-- The common section inserts the unit between the original and free factors. -/
def rightPresentationCommonSection (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj X) ⟶
      rightFree (B := B) ((toLeftMod A B).obj (rightFree (B := B) ((toLeftMod A B).obj X))) :=
  rightFreeMap (rightPresentationSection X)

/-- The common section's carrier inserts the unit in the middle. -/
@[simp]
theorem rightPresentationCommonSection_hom (X : Bimod A B) :
    (rightPresentationCommonSection X).hom =
      ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ▷ B.X := by
  rw [rightPresentationCommonSection, rightFreeMap_hom, rightPresentationSection_hom]

/-- The common section splits the first arrow. -/
@[reassoc (attr := simp)]
theorem rightPresentationCommonSection_d₀ (X : Bimod A B) :
    rightPresentationCommonSection X ≫ rightPresentationD₀ X =
      𝟙 (rightFree (B := B) ((toLeftMod A B).obj X)) := by
  apply Bimod.hom_ext
  have hs := congrArg Mod.Hom.hom (rightPresentationSection_projection X)
  rw [Mod.comp_hom', Mod.id_hom', rightPresentationSection_hom,
    rightPresentationProjectionLeft_hom] at hs
  rw [Bimod.comp_hom', Bimod.id_hom', rightPresentationCommonSection_hom,
    rightPresentationD₀_hom, ← comp_whiskerRight, hs, id_whiskerRight]

/-- The common section also splits multiplication of the free factors. -/
@[reassoc (attr := simp)]
theorem rightPresentationCommonSection_d₁ (X : Bimod A B) :
    rightPresentationCommonSection X ≫ rightPresentationD₁ X =
      𝟙 (rightFree (B := B) ((toLeftMod A B).obj X)) :=
  rightFreeMap_rightFreeUnit_projection ((toLeftMod A B).obj X)

/-- The presentation arrows form a reflexive pair, split by the common section. -/
instance isReflexivePair_rightPresentation (X : Bimod A B) :
    IsReflexivePair (rightPresentationD₀ X) (rightPresentationD₁ X) :=
  IsReflexivePair.mk' (rightPresentationCommonSection X)
    (rightPresentationCommonSection_d₀ X) (rightPresentationCommonSection_d₁ X)

/-- The common section is natural in the original bimodule. -/
@[reassoc]
theorem rightPresentationCommonSection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightPresentationCommonSection X ≫
        rightFreeMap ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) =
      rightFreeMap ((toLeftMod A B).map f) ≫ rightPresentationCommonSection Y :=
  rightFreeMap_rightFreeUnit_naturality ((toLeftMod A B).map f)

/-- The first presentation arrow is natural in bimodule maps. -/
@[reassoc]
theorem rightPresentationD₀_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) ≫
        rightPresentationD₀ Y =
      rightPresentationD₀ X ≫ rightFreeMap ((toLeftMod A B).map f) := by
  -- Right-free extension whiskers carriers, so this is the naturality of the left-module
  -- projection whiskered by `B`.
  apply Bimod.hom_ext
  have h := congrArg Mod.Hom.hom (rightPresentationProjectionLeft_naturality f)
  rw [Mod.comp_hom', Mod.comp_hom'] at h
  rw [Bimod.comp_hom', Bimod.comp_hom', rightPresentationD₀, rightPresentationD₀,
    rightFreeMap_hom, rightFreeMap_hom, rightFreeMap_hom, rightFreeMap_hom,
    ← comp_whiskerRight, ← comp_whiskerRight, h]

/-- The multiplication arrow is natural in bimodule maps. -/
@[reassoc]
theorem rightPresentationD₁_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) ≫
        rightPresentationD₁ Y =
      rightPresentationD₁ X ≫ rightFreeMap ((toLeftMod A B).map f) :=
  rightPresentationProjection_naturality (rightFreeMap ((toLeftMod A B).map f))

/-- The right-free presentation is split after forgetting the right action. -/
@[expose]
def rightPresentationSplit (X : Bimod A B) :
    IsSplitCoequalizer ((toLeftMod A B).map (rightPresentationD₀ X))
      ((toLeftMod A B).map (rightPresentationD₁ X))
      ((toLeftMod A B).map (rightPresentationProjection X)) where
  rightSection := rightPresentationSection X
  leftSection := rightPresentationSection (rightFree (B := B) ((toLeftMod A B).obj X))
  condition := by
    rw [← Functor.map_comp, ← Functor.map_comp, rightPresentation_condition]
  rightSection_π := rightPresentationSection_projection X
  leftSection_bottom := rightPresentationSection_projection _
  leftSection_top := rightPresentationSection_naturality (rightPresentationProjection X)

/-- The right section of the split presentation is unit insertion. -/
@[simp]
theorem rightPresentationSplit_rightSection (X : Bimod A B) :
    (rightPresentationSplit X).rightSection = rightPresentationSection X := rfl

/-- The left section of the split presentation inserts the unit on the free bimodule. -/
@[simp]
theorem rightPresentationSplit_leftSection (X : Bimod A B) :
    (rightPresentationSplit X).leftSection =
      rightPresentationSection (rightFree (B := B) ((toLeftMod A B).obj X)) := rfl

/-- The canonical cofork of the right-free bimodule presentation. -/
@[expose]
def rightPresentationCofork (X : Bimod A B) :
    Cofork (rightPresentationD₀ X) (rightPresentationD₁ X) :=
  Cofork.ofπ (rightPresentationProjection X) (rightPresentation_condition X)

/-- The cofork of the presentation has the original bimodule as its point. -/
@[simp]
theorem rightPresentationCofork_pt (X : Bimod A B) :
    (rightPresentationCofork X).pt = X := rfl

/-- The cofork of the presentation has the action projection as its map. -/
@[simp]
theorem rightPresentationCofork_π (X : Bimod A B) :
    (rightPresentationCofork X).π = rightPresentationProjection X := rfl

/-- Restriction to generators gives the left-linear descent map. -/
private def rightPresentationDescLeft (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (toLeftMod A B).obj X ⟶ (toLeftMod A B).obj h.pt :=
  rightPresentationSection X ≫ (toLeftMod A B).map h.π

/-- In a split coequalizer the right section factors every coequalizing map through the
projection. This is the one argument behind both descent factorizations below. -/
private theorem π_rightSection_comp {D : Type*} [Category D] {U V W : D} {f g : U ⟶ V}
    {π : V ⟶ W} (q : IsSplitCoequalizer f g π) {T : D} {k : V ⟶ T} (hk : f ≫ k = g ≫ k) :
    π ≫ q.rightSection ≫ k = k := by
  rw [← q.leftSection_top_assoc, hk, ← Category.assoc, q.leftSection_bottom, Category.id_comp]

/-- The left-linear descent factors the cocone map through the action projection. -/
@[reassoc]
private theorem rightPresentationDescLeft_fac (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (toLeftMod A B).map (rightPresentationProjection X) ≫
        rightPresentationDescLeft X h = (toLeftMod A B).map h.π :=
  π_rightSection_comp (rightPresentationSplit X)
    (by rw [← Functor.map_comp, ← Functor.map_comp, h.condition])

/-- Descent on carriers is restriction to the generators. -/
private theorem rightPresentationDescLeft_hom (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (rightPresentationDescLeft X h).hom = ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ h.π.hom := by
  simp only [rightPresentationDescLeft, Mod.comp_hom', rightPresentationSection_hom,
    Mod.Hom.mk'_hom]

/-- The descent is right-linear using the cocone map and the middle unit insertion. -/
private theorem rightPresentationDescLeft_right_act (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    X.actRight ≫ (rightPresentationDescLeft X h).hom =
      (rightPresentationDescLeft X h).hom ▷ B.X ≫ h.pt.actRight := by
  -- Read the two bimodule identities on carriers with the characteristic lemmas.
  have fac := congrArg Mod.Hom.hom (rightPresentationDescLeft_fac X h)
  have unit := congrArg Bimod.Hom.hom (rightPresentationCommonSection_d₁ X)
  simp only [Mod.comp_hom', Mod.Hom.mk'_hom, rightPresentationProjection_hom] at fac
  rw [Bimod.comp_hom', Bimod.id_hom', rightPresentationCommonSection_hom,
    rightPresentationD₁_hom, ← Category.assoc] at unit
  -- The left-hand side is the cocone map, and the right-hand side is the cocone map precomposed
  -- with the splitting of the multiplication arrow by the common section.
  rw [fac, rightPresentationDescLeft_hom, comp_whiskerRight, Category.assoc,
    ← h.π.right_act_hom, ← Category.assoc, ← Category.assoc, unit, Category.id_comp]

/-- The cocone map descends as a morphism of bimodules. -/
def rightPresentationDesc (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) : X ⟶ h.pt where
  hom := (rightPresentationDescLeft X h).hom
  left_act_hom := (rightPresentationDescLeft X h).isModHom.smul_hom
  right_act_hom := rightPresentationDescLeft_right_act X h

/-- Descent on carriers is restriction to the generators. -/
@[simp]
theorem rightPresentationDesc_hom (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (rightPresentationDesc X h).hom =
      ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ h.π.hom :=
  rightPresentationDescLeft_hom X h

/-- The bimodule descent factors the cocone map. -/
@[reassoc (attr := simp)]
theorem rightPresentationDesc_fac (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    rightPresentationProjection X ≫ rightPresentationDesc X h = h.π := by
  apply Bimod.hom_ext
  exact congrArg Mod.Hom.hom (rightPresentationDescLeft_fac X h)

/-- Bimodule descents are uniquely determined by the factorization equation. -/
theorem rightPresentationDesc_unique (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X))
    (m : X ⟶ h.pt) (hm : rightPresentationProjection X ≫ m = h.π) :
    m = rightPresentationDesc X h := by
  apply Bimod.hom_ext
  have hh := congrArg Bimod.Hom.hom hm
  rw [Bimod.comp_hom', rightPresentationProjection_hom] at hh
  have hs := congrArg Mod.Hom.hom (rightPresentationSection_projection X)
  rw [Mod.comp_hom', Mod.id_hom', rightPresentationSection_hom,
    rightPresentationProjectionLeft_hom] at hs
  rw [rightPresentationDesc_hom, ← hh, ← Category.assoc, hs, Category.id_comp]

/-- Every internal bimodule is the coequalizer of its right-free presentation. -/
@[expose]
def rightPresentationIsColimit (X : Bimod A B) :
    IsColimit (rightPresentationCofork X) :=
  Cofork.IsColimit.mk' _ fun h ↦
    ⟨rightPresentationDesc X h, rightPresentationDesc_fac X h,
      fun {m} hm ↦ rightPresentationDesc_unique X h m hm⟩

/-- The colimit witness descends a cocone by restriction to the generators. -/
@[simp]
theorem rightPresentationIsColimit_desc (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (rightPresentationIsColimit X).desc h = rightPresentationDesc X h := rfl

/-- Restriction to mapped generators descends every cocone after applying a functor. The split
presentation itself is absolute: `((rightPresentationSplit X).map F).isCoequalizer` is the
colimit witness for any `F`, with no wrapper needed. The projection is written as
`rightPresentationProjectionLeft X`, which is `(toLeftMod A B).map (rightPresentationProjection X)`
in simp-normal form. -/
@[reassoc (attr := simp)]
theorem rightPresentationMapDesc_fac (X : Bimod A B)
    {D : Type*} [Category D] (F : Mod C A.X ⥤ D)
    (h : Cofork (F.map ((toLeftMod A B).map (rightPresentationD₀ X)))
      (F.map ((toLeftMod A B).map (rightPresentationD₁ X)))) :
    F.map (rightPresentationProjectionLeft X) ≫
        (F.map (rightPresentationSection X) ≫ h.π) = h.π :=
  π_rightSection_comp ((rightPresentationSplit X).map F) h.condition

end Bimod
