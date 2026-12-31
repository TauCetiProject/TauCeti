/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Comma.Over

/-!
# Fibre products in `Over X` computed on underlying objects

For morphisms `v : V ⟶ Y` and `g : Z ⟶ Y` in `Over X` whose underlying morphisms have a pullback
in `C`, the object `CategoryTheory.Over.leftPullback v g` of `Over X` is the pullback
`pullback v.left g.left`, with structure morphism through `V`. Unlike the pullback
`Limits.pullback v g` in `Over X`, its underlying object is `pullback v.left g.left` by
definition, so properties of the underlying morphisms of its projections can be read off from
those of `pullback.fst` and `pullback.snd`.

Lifts of a morphism of `Over X` along another one can be computed on underlying objects as well.

## Main declarations

* `CategoryTheory.Over.leftPullback`, `CategoryTheory.Over.leftPullbackFst`,
  `CategoryTheory.Over.leftPullbackSnd`: the fibre product and its projections.
* `CategoryTheory.Over.leftPullbackLift`: the morphism defined by two morphisms with equal
  composites to `Y`, characterized by `CategoryTheory.Over.leftPullbackLift_fst`,
  `CategoryTheory.Over.leftPullbackLift_snd` and the uniqueness part of
  `CategoryTheory.Over.isPullback_leftPullback`.
* `CategoryTheory.Over.isPullback_leftPullback`: the square is a pullback square in `Over X`.
* `CategoryTheory.MorphismProperty.leftPullbackFst_left`,
  `CategoryTheory.MorphismProperty.leftPullbackSnd_left`: the underlying morphisms of the
  projections inherit a property stable under base change from `g.left` and `v.left`.
* `CategoryTheory.Over.exists_comp_eq_comp`: a morphism to `Y` lifts along `g` after precomposition
  with a morphism that inherits all such properties from `g`.
* `CategoryTheory.Over.Hom.exists_comp_eq_iff`: a morphism of `Over X` lifts along `f` exactly when
  its underlying morphism lifts along that of `f`.
-/

public section

universe v u

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type u} [Category.{v} C] {X : C} {V Y Z : Over X} (v : V ⟶ Y) (g : Z ⟶ Y)
  [HasPullback v.left g.left]

/-- The fibre product `V ×_Y Z` of morphisms of `Over X`, computed on underlying objects: the
pullback `pullback v.left g.left` over `X` through `V`. -/
noncomputable abbrev leftPullback : Over X :=
  Over.mk (pullback.fst v.left g.left ≫ V.hom)

/-- The first projection `V ×_Y Z ⟶ V` of `leftPullback v g`. -/
noncomputable abbrev leftPullbackFst : leftPullback v g ⟶ V :=
  Over.homMk (pullback.fst v.left g.left)

/-- The second projection `V ×_Y Z ⟶ Z` of `leftPullback v g`. -/
noncomputable abbrev leftPullbackSnd : leftPullback v g ⟶ Z :=
  Over.homMk (pullback.snd v.left g.left) (by
    -- The structure morphism of the `Over.mk` above, which `rw [Over.mk_hom]` does not expose
    -- through the abbreviation `leftPullback`.
    change _ = pullback.fst v.left g.left ≫ V.hom
    rw [← Over.w g, ← pullback.condition_assoc, Over.w v])

@[reassoc]
theorem leftPullback_condition : leftPullbackFst v g ≫ v = leftPullbackSnd v g ≫ g :=
  Over.OverMorphism.ext pullback.condition

/-- The morphism to `leftPullback v g` defined by two morphisms with equal composites to `Y`. -/
noncomputable abbrev leftPullbackLift {R : Over X} (a : R ⟶ V) (b : R ⟶ Z)
    (h : a ≫ v = b ≫ g) : R ⟶ leftPullback v g :=
  Over.homMk (pullback.lift a.left b.left (congrArg CommaMorphism.left h)) (by simp)

@[reassoc (attr := simp)]
theorem leftPullbackLift_fst {R : Over X} (a : R ⟶ V) (b : R ⟶ Z) (h : a ≫ v = b ≫ g) :
    leftPullbackLift v g a b h ≫ leftPullbackFst v g = a :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

@[reassoc (attr := simp)]
theorem leftPullbackLift_snd {R : Over X} (a : R ⟶ V) (b : R ⟶ Z) (h : a ≫ v = b ≫ g) :
    leftPullbackLift v g a b h ≫ leftPullbackSnd v g = b :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ _)

/-- `leftPullback v g` is a fibre product of `v` and `g` in `Over X`: its image under
`Over.forget X` is the pullback square of `v.left` and `g.left`, and `Over.forget X` reflects
pullbacks. -/
theorem isPullback_leftPullback :
    IsPullback (leftPullbackFst v g) (leftPullbackSnd v g) v g :=
  IsPullback.of_map_of_faithful (Over.forget X) (IsPullback.of_hasPullback v.left g.left)

end CategoryTheory.Over

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {P : MorphismProperty C} {X : C} {V Y Z : Over X}
  (v : V ⟶ Y) (g : Z ⟶ Y) [HasPullback v.left g.left]

/-- The underlying morphism of the first projection `V ×_Y Z ⟶ V` is a base change of `g.left`,
so it inherits any property of `g.left` stable under base change. -/
theorem leftPullbackFst_left [P.IsStableUnderBaseChange] (H : P g.left) :
    P (Over.leftPullbackFst v g).left :=
  P.pullback_fst v.left g.left H

/-- The underlying morphism of the second projection `V ×_Y Z ⟶ Z` is a base change of `v.left`,
so it inherits any property of `v.left` stable under base change. -/
theorem leftPullbackSnd_left [P.IsStableUnderBaseChange] (H : P v.left) :
    P (Over.leftPullbackSnd v g).left :=
  P.pullback_snd v.left g.left H

end CategoryTheory.MorphismProperty

/-- **Local lifting.** Every morphism `v : V ⟶ Y` of `Over X` lifts along `g : Z ⟶ Y` after
precomposition with a morphism `c : V' ⟶ V` whose underlying morphism has every property stable
under base change that the underlying morphism of `g` has. -/
theorem CategoryTheory.Over.exists_comp_eq_comp {C : Type u} [Category.{v} C] {X : C}
    {V Y Z : Over X} (v : V ⟶ Y) (g : Z ⟶ Y) [HasPullback v.left g.left] :
    ∃ (V' : Over X) (c : V' ⟶ V) (y : V' ⟶ Z), y ≫ g = c ≫ v ∧
      ∀ (P : MorphismProperty C) [P.IsStableUnderBaseChange], P g.left → P c.left :=
  ⟨_, leftPullbackFst v g, leftPullbackSnd v g, (leftPullback_condition v g).symm,
    fun _ _ H ↦ MorphismProperty.leftPullbackFst_left v g H⟩

/-- **Lifting on underlying objects.** A morphism `y : Z ⟶ Y` of `Over S` factors through
`f : X ⟶ Y` in `Over S` exactly when its underlying morphism factors through that of `f`. -/
theorem CategoryTheory.Over.Hom.exists_comp_eq_iff {C : Type u} [Category.{v} C] {S : C}
    {X Y Z : Over S} (f : X ⟶ Y) (y : Z ⟶ Y) :
    (∃ g : Z ⟶ X, g ≫ f = y) ↔ ∃ g : Z.left ⟶ X.left, g ≫ f.left = y.left :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g.left, (Over.comp_left ..).symm.trans (congrArg _ hg)⟩,
    fun ⟨g, hg⟩ ↦ ⟨Over.homMk g ((f.comp_hom_eq_of_comp_left_eq hg).trans (Over.w y)),
      Over.OverMorphism.ext hg⟩⟩
