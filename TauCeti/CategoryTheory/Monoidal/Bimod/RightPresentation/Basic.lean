/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Bimodule
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Coequalizer

/-!
# Right-free presentations of internal bimodules

For independent internal monoids `A` and `B`, an `A`-`B`-bimodule is the coequalizer
of `(X ⊗ B) ⊗ B ⇉ X ⊗ B ⟶ X`. The two arrows extend the original right action and
multiply the free factors. A common bimodule section inserts the unit between `X` and `B`.

This is the canonical presentation of `X` by the right-free adjunction
`CategoryTheory.Mod.rightFreeAdjunction : rightFreeFunctor ⊣ toLeftMod A B`: the arrows are
`F.map (G.map ε_X)` and `ε_(F G X)`, the reflexive pair and the split coequalizer of left modules
after forgetting the right action come from Mathlib's adjunction and monad API, and the explicit
carrier formulas are the bimodule-specific content. Descent is restriction to generators; its
right linearity follows directly from the cocone map and the middle unit insertion. No braiding,
commutativity or ambient colimit hypothesis is required.

## Main results

* `Bimod.rightPresentationCofork` and
  `Bimod.rightPresentationIsColimit`: every bimodule is the coequalizer of its
  right-free presentation, a reflexive pair by
  `Bimod.isReflexivePair_rightPresentation`.
* `Bimod.rightPresentationSplit`: that presentation is a split coequalizer of
  left modules, so every functor out of left modules preserves it.

## References

* C. L. Douglas, C. Schommer-Pries and N. Snyder, *The balanced tensor product of module
  categories*, arXiv:1406.4204v3, proof of Theorem 3.3, p. 16. That proof uses this presentation
  in a finite tensor category; the construction here isolates the presentation itself.
-/

public section

noncomputable section

universe v u

namespace Bimod

open CategoryTheory CategoryTheory.Bimod CategoryTheory.Mod
open MonoidalCategory CategoryTheory.MonObj Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- The first arrow extends the action of the original bimodule: `F.map (G.map ε_X)` for the
right-free adjunction. -/
def rightPresentationD₀ (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj (rightFree (B := B) ((toLeftMod A B).obj X))) ⟶
      rightFree (B := B) ((toLeftMod A B).obj X) :=
  rightFreeFunctor.map ((toLeftMod A B).map (rightFreeAdjunction.counit.app X))

/-- The second arrow multiplies the two free right factors: `ε_(F G X)` for the right-free
adjunction. -/
def rightPresentationD₁ (X : Bimod A B) :
    rightFree (B := B) ((toLeftMod A B).obj (rightFree (B := B) ((toLeftMod A B).obj X))) ⟶
      rightFree (B := B) ((toLeftMod A B).obj X) :=
  rightFreeAdjunction.counit.app (rightFreeFunctor.obj ((toLeftMod A B).obj X))

/-- The first arrow is the right-free extension of the left-module action projection. -/
theorem rightPresentationD₀_eq (X : Bimod A B) :
    rightPresentationD₀ X = rightFreeMap (rightPresentationProjectionLeft X) := by
  rw [rightPresentationD₀, rightFreeAdjunction_counit_app, rightFreeFunctor_map,
    toLeftMod_map_rightPresentationProjection]

/-- The second arrow is the action projection of the right-free bimodule. -/
theorem rightPresentationD₁_eq (X : Bimod A B) :
    rightPresentationD₁ X =
      rightPresentationProjection (rightFree (B := B) ((toLeftMod A B).obj X)) :=
  rightFreeAdjunction_counit_app _

/-- The first arrow acts on the original bimodule factor. -/
@[simp]
theorem rightPresentationD₀_hom (X : Bimod A B) :
    (rightPresentationD₀ X).hom = X.actRight ▷ B.X := by
  rw [rightPresentationD₀_eq, rightFreeMap_hom, rightPresentationProjectionLeft_hom]

/-- The second arrow multiplies the last two factors. -/
@[simp]
theorem rightPresentationD₁_hom (X : Bimod A B) :
    (rightPresentationD₁ X).hom = (α_ X.X B.X B.X).hom ≫ X.X ◁ μ[B.X] := by
  rw [rightPresentationD₁_eq, rightPresentationProjection_hom]

/-- The action coequalizes the right-free presentation: naturality of the counit. -/
@[reassoc]
theorem rightPresentation_condition (X : Bimod A B) :
    rightPresentationD₀ X ≫ rightPresentationProjection X =
      rightPresentationD₁ X ≫ rightPresentationProjection X := by
  rw [← rightFreeAdjunction_counit_app]
  -- By definition `rightPresentationD₀ X` and `rightPresentationD₁ X` are the two sides of the
  -- counit naturality square at the counit itself.
  exact rightFreeAdjunction.counit_naturality _

/-- The common section inserts the unit between the original and free factors:
`F.map (η_(G X))` for the right-free adjunction. -/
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

/-- The common section splits the first arrow: the image of the right triangle identity. -/
@[reassoc (attr := simp)]
theorem rightPresentationCommonSection_d₀ (X : Bimod A B) :
    rightPresentationCommonSection X ≫ rightPresentationD₀ X =
      𝟙 (rightFree (B := B) ((toLeftMod A B).obj X)) := by
  rw [rightPresentationCommonSection, rightPresentationD₀_eq, ← rightFreeMap_comp,
    rightPresentationSection_projection, rightFreeMap_id]

/-- The common section also splits multiplication of the free factors: the left triangle
identity. -/
@[reassoc (attr := simp)]
theorem rightPresentationCommonSection_d₁ (X : Bimod A B) :
    rightPresentationCommonSection X ≫ rightPresentationD₁ X =
      𝟙 (rightFree (B := B) ((toLeftMod A B).obj X)) := by
  rw [rightPresentationD₁_eq]
  exact rightFreeMap_rightFreeUnit_projection ((toLeftMod A B).obj X)

/-- The presentation arrows form a reflexive pair: Mathlib's instance for the counit of an
adjunction. -/
instance isReflexivePair_rightPresentation (X : Bimod A B) :
    IsReflexivePair (rightPresentationD₀ X) (rightPresentationD₁ X) :=
  instIsReflexivePairMapAppCounitObj rightFreeAdjunction X

/-- The right-free presentation is split after forgetting the right action: the Beck splitting
of the free algebra `(Monad.comparison rightFreeAdjunction).obj X`. -/
def rightPresentationSplit (X : Bimod A B) :
    IsSplitCoequalizer ((toLeftMod A B).map (rightPresentationD₀ X))
      ((toLeftMod A B).map (rightPresentationD₁ X))
      ((toLeftMod A B).map (rightFreeAdjunction.counit.app X)) :=
  Monad.beckSplitCoequalizer ((Monad.comparison rightFreeAdjunction).obj X)

/-- The right section of the split presentation is unit insertion. -/
@[simp]
theorem rightPresentationSplit_rightSection (X : Bimod A B) :
    (rightPresentationSplit X).rightSection = rightPresentationSection X :=
  rightFreeAdjunction_unit_app _

/-- The left section of the split presentation inserts the unit on the free bimodule. -/
@[simp]
theorem rightPresentationSplit_leftSection (X : Bimod A B) :
    (rightPresentationSplit X).leftSection =
      rightPresentationSection (rightFree (B := B) ((toLeftMod A B).obj X)) :=
  rightFreeAdjunction_unit_app _

/-- The canonical cofork of the right-free bimodule presentation. Exposed so that its point
reduces to `X` in the statements below. -/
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
  (rightPresentationSplit X).rightSection ≫ (toLeftMod A B).map h.π

/-- The left-linear descent factors the cocone map through the action projection: the descent
of the split coequalizer. -/
private theorem rightPresentationDescLeft_fac (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (toLeftMod A B).map (rightPresentationProjection X) ≫
        rightPresentationDescLeft X h = (toLeftMod A B).map h.π := by
  rw [← rightFreeAdjunction_counit_app]
  -- The descent of `IsSplitCoequalizer.isCoequalizer` is by definition the right section
  -- followed by the coequalizing map, which is `rightPresentationDescLeft X h`.
  exact Cofork.IsColimit.π_desc' (rightPresentationSplit X).isCoequalizer _
    (by rw [← Functor.map_comp, ← Functor.map_comp, h.condition])

/-- Descent on carriers is restriction to the generators. -/
private theorem rightPresentationDescLeft_hom (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (rightPresentationDescLeft X h).hom = ((ρ_ X.X).inv ≫ X.X ◁ η[B.X]) ≫ h.π.hom := by
  simp only [rightPresentationDescLeft, rightPresentationSplit_rightSection, Mod.comp_hom',
    rightPresentationSection_hom, Mod.Hom.mk'_hom]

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
def rightPresentationIsColimit (X : Bimod A B) :
    IsColimit (rightPresentationCofork X) :=
  Cofork.IsColimit.mk' _ fun h ↦
    ⟨rightPresentationDesc X h, rightPresentationDesc_fac X h,
      fun {m} hm ↦ rightPresentationDesc_unique X h m hm⟩

/-- The colimit witness descends a cocone by restriction to the generators. -/
@[simp]
theorem rightPresentationIsColimit_desc (X : Bimod A B)
    (h : Cofork (rightPresentationD₀ X) (rightPresentationD₁ X)) :
    (rightPresentationIsColimit X).desc h = rightPresentationDesc X h := (rfl)

end Bimod
