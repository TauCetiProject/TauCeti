/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Fibre products in `Over X` computed on underlying objects

For morphisms `v : V ⟶ Y` and `g : Z ⟶ Y` in `Over X` whose underlying morphisms have a pullback
in `C`, the object `CategoryTheory.Over.leftPullback v g` of `Over X` is the pullback
`pullback v.left g.left`, with structure morphism through `V`. Unlike the pullback
`Limits.pullback v g` in `Over X`, its underlying object is `pullback v.left g.left` by
definition, so properties of the underlying morphisms of its projections can be read off from
those of `pullback.fst` and `pullback.snd`.

## Main declarations

* `CategoryTheory.Over.leftPullback`, `CategoryTheory.Over.leftPullbackFst`,
  `CategoryTheory.Over.leftPullbackSnd`: the fibre product and its projections.
* `CategoryTheory.Over.leftPullbackLift`: the morphism defined by two morphisms with equal
  composites to `Y`, characterized by `CategoryTheory.Over.leftPullbackLift_fst`,
  `CategoryTheory.Over.leftPullbackLift_snd` and `CategoryTheory.Over.leftPullback_hom_ext`.
* `CategoryTheory.Over.isPullback_leftPullback`: the square is a pullback square in `Over X`.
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

/-- Morphisms to `leftPullback v g` agree once their composites with both projections agree. -/
theorem leftPullback_hom_ext {R : Over X} {a b : R ⟶ leftPullback v g}
    (h₁ : a ≫ leftPullbackFst v g = b ≫ leftPullbackFst v g)
    (h₂ : a ≫ leftPullbackSnd v g = b ≫ leftPullbackSnd v g) : a = b :=
  Over.OverMorphism.ext (pullback.hom_ext (congrArg CommaMorphism.left h₁)
    (congrArg CommaMorphism.left h₂))

/-- `leftPullback v g` is a fibre product of `v` and `g` in `Over X`. -/
theorem isPullback_leftPullback :
    IsPullback (leftPullbackFst v g) (leftPullbackSnd v g) v g :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (leftPullback_condition v g)
    (fun s ↦ leftPullbackLift v g s.fst s.snd s.condition)
    (fun s ↦ leftPullbackLift_fst v g _ _ _) (fun s ↦ leftPullbackLift_snd v g _ _ _)
    fun s m h₁ h₂ ↦ leftPullback_hom_ext v g (by simpa using h₁) (by simpa using h₂))

end CategoryTheory.Over
