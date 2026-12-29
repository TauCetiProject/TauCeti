/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Action
public import TauCeti.CategoryTheory.Monoidal.Mod.Bimodule
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Right
public import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer

/-!
# Right-free presentations of internal bimodules

For independent internal monoids `A` and `B`, an `A`-`B`-bimodule is the coequalizer
of `(X ⊗ B) ⊗ B ⇉ X ⊗ B ⟶ X`. The two arrows extend the original right action and
multiply the free factors. A common bimodule section inserts the unit between `X` and `B`.

After forgetting the right action the coequalizer is split in left `A`-modules. The split
sections instead append the unit at the far right. Descent is restriction to generators;
its right linearity follows directly from the cocone map and the middle unit insertion.
No braiding, commutativity or ambient colimit hypothesis is required.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, arXiv:1406.4204v3, proof of Theorem 3.3, p. 16. That proof uses this presentation
  in a finite tensor category; the construction here isolates the presentation itself.
-/

public section

noncomputable section

universe v u

namespace CategoryTheory.Bimod

open MonoidalCategory MonoidalOpposite _root_.CategoryTheory.MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- Multiplication on the free right factor, retaining the left action. -/
@[expose]
def rightFreeMultiplicationLeft (M : Mod C A.X) :
    (Mod.tensorLeft ((Mod.tensorLeft M).obj B.X)).obj B.X ⟶
      (Mod.tensorLeft M).obj B.X :=
  (Mod.tensorLeftAssocIso M B.X B.X).inv ≫ (Mod.tensorLeft M).map μ[B.X]

/-- The multiplication acts on the last two factors. -/
@[simp]
theorem rightFreeMultiplicationLeft_hom (M : Mod C A.X) :
    (rightFreeMultiplicationLeft (B := B) M).hom =
      (α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X] := by
  simp only [rightFreeMultiplicationLeft, Mod.comp_hom', Mod.tensorLeftAssocIso_inv_hom]
  rfl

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
  actRight_one := by
    let R := (TauCeti.freeMod (mop B.X)).obj (mop M.X)
    let := R.mod
    have h := congrArg Quiver.Hom.unmop (ModObj.one_smul_self (mop B.X) R.X)
    simp only [unmop_comp, unmop_whiskerRight] at h
    change (M.X ⊗ B.X) ◁ η[B.X] ≫
      ((TauCeti.freeMod (mop B.X)).obj (mop M.X)).mod.smul.unmop =
        (ρ_ (M.X ⊗ B.X)).hom at h
    rw [TauCeti.freeMod_mop_smul_unmop] at h
    exact h
  right_assoc := by
    let R := (TauCeti.freeMod (mop B.X)).obj (mop M.X)
    let := R.mod
    have h := congrArg Quiver.Hom.unmop (ModObj.mul_smul_self (mop B.X) R.X)
    simp only [unmop_comp, unmop_whiskerRight, unmop_hom_associator,
      unmop_whiskerLeft] at h
    change (M.X ⊗ B.X) ◁ μ[B.X] ≫
      ((TauCeti.freeMod (mop B.X)).obj (mop M.X)).mod.smul.unmop =
      (α_ (M.X ⊗ B.X) B.X B.X).inv ≫
        (((TauCeti.freeMod (mop B.X)).obj (mop M.X)).mod.smul.unmop ▷ B.X) ≫
          ((TauCeti.freeMod (mop B.X)).obj (mop M.X)).mod.smul.unmop at h
    simp only [TauCeti.freeMod_mop_smul_unmop] at h
    exact h
  middle_assoc := by
    have h := (rightFreeMultiplicationLeft (B := B) M).isModHom.smul_hom
    change ((Mod.tensorLeft ((Mod.tensorLeft M).obj B.X)).obj B.X).mod.smul ≫
        (rightFreeMultiplicationLeft (B := B) M).hom =
      A.X ◁ (rightFreeMultiplicationLeft (B := B) M).hom ≫
        ((Mod.tensorLeft M).obj B.X).mod.smul at h
    rw [Mod.tensorLeft_smul ((Mod.tensorLeft M).obj B.X) B.X] at h
    simp only [Category.assoc] at h
    simpa only [rightFreeMultiplicationLeft_hom] using (Iso.inv_comp_eq _).1 h

/-- Forgetting the right-free action recovers the native right tensor of left modules. -/
@[simp]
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
    change ((α_ M.X B.X B.X).hom ≫ M.X ◁ μ[B.X]) ≫ f.hom ▷ B.X =
      (f.hom ▷ B.X) ▷ B.X ≫ (α_ N.X B.X B.X).hom ≫ N.X ◁ μ[B.X]
    simp only [Category.assoc, associator_naturality_left_assoc, whisker_exchange]

/-- The functor adjoining a free right action while retaining the left action. -/
@[expose]
def rightFreeFunctor : Mod C A.X ⥤ Bimod A B where
  obj := rightFree
  map := rightFreeMap
  map_id M := by apply Bimod.hom_ext; simp [rightFreeMap]
  map_comp f g := by apply Bimod.hom_ext; simp [rightFreeMap]

/-- Right-free extension tensors the carrier map on the right. -/
@[simp]
theorem rightFreeMap_hom {M N : Mod C A.X} (f : M ⟶ N) :
    (rightFreeMap (B := B) f).hom = f.hom ▷ B.X := rfl

/-- Append the right monoid unit, as a map of left modules. -/
@[expose]
def rightPresentationSection (X : Bimod A B) :
    (toLeftMod A B).obj X ⟶ (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X :=
  (Mod.tensorLeftUnitIso ((toLeftMod A B).obj X)).inv ≫
    (Mod.tensorLeft ((toLeftMod A B).obj X)).map η[B.X]

/-- The section inserts the unit after the inverse right unitor on the carrier. -/
@[simp]
theorem rightPresentationSection_hom (X : Bimod A B) :
    (rightPresentationSection X).hom = (ρ_ X.X).inv ≫ X.X ◁ η[B.X] := by
  simp only [rightPresentationSection, Mod.comp_hom', Mod.tensorLeftUnitIso_inv_hom]
  rfl

/-- Unit insertion is natural in bimodule maps and retains left linearity. -/
@[reassoc]
theorem rightPresentationSection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightPresentationSection X ≫ (Mod.tensorRight B.X).map ((toLeftMod A B).map f) =
      (toLeftMod A B).map f ≫ rightPresentationSection Y := by
  apply Mod.hom_ext
  simp only [Mod.comp_hom', rightPresentationSection_hom]
  change ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ f.hom ▷ B.X =
    f.hom ≫ (ρ_ Y.X).inv ≫ Y.X ◁ η[B.X]
  simp only [Category.assoc, rightUnitor_inv_naturality_assoc]
  rw [whisker_exchange]

/-- The right action is left-linear by the commuting bimodule action law. -/
@[expose]
def rightPresentationProjectionLeft (X : Bimod A B) :
    (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X ⟶ (toLeftMod A B).obj X :=
  Mod.Hom.mk' (M := (Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X)
    (N := (toLeftMod A B).obj X) X.actRight (by
    change ((Mod.tensorLeft ((toLeftMod A B).obj X)).obj B.X).mod.smul ≫
        X.actRight = A.X ◁ X.actRight ≫ X.actLeft
    rw [Mod.tensorLeft_smul ((toLeftMod A B).obj X) B.X]
    simp only [toLeftMod_smul]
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
  simp only [Mod.comp_hom', rightPresentationSection_hom,
    rightPresentationProjectionLeft_hom]
  change ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ X.actRight = 𝟙 X.X
  simp only [Category.assoc, X.actRight_one, Iso.inv_hom_id]

/-- The left-module action projection is natural in bimodule maps. -/
@[reassoc]
theorem rightPresentationProjectionLeft_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    (Mod.tensorRight B.X).map ((toLeftMod A B).map f) ≫
        rightPresentationProjectionLeft Y =
      rightPresentationProjectionLeft X ≫ (toLeftMod A B).map f := by
  apply Mod.hom_ext
  change f.hom ▷ B.X ≫ Y.actRight = X.actRight ≫ f.hom
  exact f.right_act_hom.symm

/-- The action projection, now as a morphism of bimodules. -/
@[expose]
def rightPresentationProjection (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj X) ⟶ X where
  hom := X.actRight
  left_act_hom := (rightPresentationProjectionLeft X).isModHom.smul_hom
  right_act_hom := by
    change ((α_ X.X B.X B.X).hom ≫ X.X ◁ μ[B.X]) ≫ X.actRight =
      X.actRight ▷ B.X ≫ X.actRight
    exact (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).1 X.right_assoc)

/-- The projection retains the original right action. -/
@[simp]
theorem rightPresentationProjection_hom (X : Bimod A B) :
    (rightPresentationProjection X).hom = X.actRight := rfl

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
@[expose]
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
  change ((rightPresentationSection X).hom ▷ B.X) ≫ X.actRight ▷ B.X =
    𝟙 (X.X ⊗ B.X)
  have h := congrArg Mod.Hom.hom (rightPresentationSection_projection X)
  change (rightPresentationSection X).hom ≫ X.actRight = 𝟙 X.X at h
  rw [← comp_whiskerRight, h, id_whiskerRight]

/-- The common section also splits multiplication of the free factors. -/
@[reassoc (attr := simp)]
theorem rightPresentationCommonSection_d₁ (X : Bimod A B) :
    rightPresentationCommonSection X ≫ rightPresentationD₁ X =
      𝟙 (rightFree (B := B) ((toLeftMod A B).obj X)) := by
  apply Bimod.hom_ext
  change (rightPresentationCommonSection X).hom ≫ (rightPresentationD₁ X).hom =
    𝟙 (X.X ⊗ B.X)
  rw [rightPresentationCommonSection_hom, rightPresentationD₁_hom]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc]
  simp only [triangle_assoc_comp_right_inv_assoc]
  rw [← whiskerLeft_comp, MonObj.one_mul]
  simp

/-- The action projection is natural as a map of bimodules. -/
@[reassoc]
theorem rightPresentationProjection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((toLeftMod A B).map f) ≫ rightPresentationProjection Y =
      rightPresentationProjection X ≫ f := by
  apply Bimod.hom_ext
  exact f.right_act_hom.symm

/-- The common section is natural in the original bimodule. -/
@[reassoc]
theorem rightPresentationCommonSection_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightPresentationCommonSection X ≫
        rightFreeMap ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) =
      rightFreeMap ((toLeftMod A B).map f) ≫ rightPresentationCommonSection Y := by
  change (rightFreeFunctor (A := A) (B := B)).map (rightPresentationSection X) ≫
      (rightFreeFunctor (A := A) (B := B)).map
        ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) =
    (rightFreeFunctor (A := A) (B := B)).map ((toLeftMod A B).map f) ≫
      (rightFreeFunctor (A := A) (B := B)).map (rightPresentationSection Y)
  rw [← Functor.map_comp, ← Functor.map_comp, rightPresentationSection_naturality]

/-- The first presentation arrow is natural in bimodule maps. -/
@[reassoc]
theorem rightPresentationD₀_naturality {X Y : Bimod A B} (f : X ⟶ Y) :
    rightFreeMap ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) ≫
        rightPresentationD₀ Y =
      rightPresentationD₀ X ≫ rightFreeMap ((toLeftMod A B).map f) := by
  change (rightFreeFunctor (A := A) (B := B)).map
        ((Mod.tensorRight B.X).map ((toLeftMod A B).map f)) ≫
      (rightFreeFunctor (A := A) (B := B)).map (rightPresentationProjectionLeft Y) =
    (rightFreeFunctor (A := A) (B := B)).map (rightPresentationProjectionLeft X) ≫
      (rightFreeFunctor (A := A) (B := B)).map ((toLeftMod A B).map f)
  rw [← Functor.map_comp, ← Functor.map_comp, rightPresentationProjectionLeft_naturality]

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

/-- The canonical cofork of the right-free bimodule presentation. -/
@[expose]
def rightPresentationCofork (X : Bimod A B) :
    Cofork (rightPresentationD₀ X) (rightPresentationD₁ X) :=
  Cofork.ofπ (rightPresentationProjection X) (rightPresentation_condition X)

/-- Restriction to generators gives the left-linear descent map. -/
@[expose]
def rightPresentationDescLeft (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (toLeftMod A B).obj X ⟶ (toLeftMod A B).obj h.pt :=
  rightPresentationSection X ≫ (toLeftMod A B).map h.π

/-- The left-linear descent factors the cocone map through the action projection. -/
@[reassoc]
theorem rightPresentationDescLeft_fac (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (toLeftMod A B).map (rightPresentationProjection X) ≫
        rightPresentationDescLeft X h = (toLeftMod A B).map h.π := by
  let q := rightPresentationSplit X
  change (toLeftMod A B).map (rightPresentationProjection X) ≫
    q.rightSection ≫ (toLeftMod A B).map h.π = _
  rw [← q.leftSection_top_assoc, ← Functor.map_comp, h.condition,
    Functor.map_comp, ← Category.assoc, q.leftSection_bottom, Category.id_comp]

/-- The descent is right-linear using the cocone map and the middle unit insertion. -/
theorem rightPresentationDescLeft_right_act (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    X.actRight ≫ (rightPresentationDescLeft X h).hom =
      (rightPresentationDescLeft X h).hom ▷ B.X ≫ h.pt.actRight := by
  have fac := congrArg Mod.Hom.hom (rightPresentationDescLeft_fac X h)
  have unit := congrArg Bimod.Hom.hom (rightPresentationCommonSection_d₁ X)
  change X.actRight ≫ (rightPresentationDescLeft X h).hom = h.π.hom at fac
  change (rightPresentationCommonSection X).hom ≫
      (rightPresentationD₁ X).hom = 𝟙 (X.X ⊗ B.X) at unit
  rw [fac]
  change h.π.hom = ((rightPresentationSection X).hom ≫ h.π.hom) ▷ B.X ≫ h.pt.actRight
  rw [comp_whiskerRight, Category.assoc, ← h.π.right_act_hom]
  change h.π.hom = (rightPresentationCommonSection X).hom ≫
    (rightPresentationD₁ X).hom ≫ h.π.hom
  rw [← Category.assoc, unit, Category.id_comp]

/-- The cocone map descends as a morphism of bimodules. -/
@[expose]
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
      ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ h.π.hom := by
  change (rightPresentationSection X ≫ (toLeftMod A B).map h.π).hom = _
  rw [Mod.comp_hom', rightPresentationSection_hom]
  rfl

/-- The bimodule descent factors the cocone map. -/
@[reassoc]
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
  have hs := congrArg Mod.Hom.hom (rightPresentationSection_projection X)
  change (rightPresentationSection X).hom ≫ X.actRight = 𝟙 X.X at hs
  change X.actRight ≫ m.hom = h.π.hom at hh
  change m.hom = (rightPresentationSection X).hom ≫ h.π.hom
  rw [← hh, ← Category.assoc, hs, Category.id_comp]

/-- Every internal bimodule is the coequalizer of its right-free presentation. -/
@[expose]
def rightPresentationIsColimit (X : Bimod A B) :
    IsColimit (rightPresentationCofork X) :=
  Cofork.IsColimit.mk' _ fun h ↦
    ⟨rightPresentationDesc X h, rightPresentationDesc_fac X h,
      fun {m} hm ↦ rightPresentationDesc_unique X h m hm⟩

/-- Every functor preserves the split presentation in the category of left modules. -/
@[expose]
def rightPresentationSplitMapIsColimit (X : Bimod A B)
    {D : Type*} [Category D] (F : Mod C A.X ⥤ D) :
    IsColimit ((rightPresentationSplit X).map F).asCofork :=
  ((rightPresentationSplit X).map F).isCoequalizer

/-- Restriction to mapped generators descends every cocone after applying a functor. -/
@[reassoc]
theorem rightPresentationMapDesc_fac (X : Bimod A B)
    {D : Type*} [Category D] (F : Mod C A.X ⥤ D)
    (h : Cofork (F.map ((toLeftMod A B).map (rightPresentationD₀ X)))
      (F.map ((toLeftMod A B).map (rightPresentationD₁ X)))) :
    F.map ((toLeftMod A B).map (rightPresentationProjection X)) ≫
        (F.map (rightPresentationSection X) ≫ h.π) = h.π := by
  let q := (rightPresentationSplit X).map F
  change F.map ((toLeftMod A B).map (rightPresentationProjection X)) ≫
    q.rightSection ≫ h.π = _
  rw [← q.leftSection_top_assoc, h.condition, ← Category.assoc,
    q.leftSection_bottom, Category.id_comp]

end CategoryTheory.Bimod
