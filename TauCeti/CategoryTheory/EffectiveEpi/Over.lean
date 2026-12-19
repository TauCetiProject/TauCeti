/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Effective epimorphisms in a slice category

An effective epimorphism remains effective when regarded as a morphism over a fixed base.
Descent on underlying objects respects the structure morphisms by epimorphism cancellation.
The effective epimorphism instance requires no pullbacks. This lets descent on carriers be used
for group schemes. When the underlying kernel pair exists, `comp_eq_of_kernelPair_comp_eq`
deduces compatibility with descent in the slice from equality on that kernel pair.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {S : C}

/-- Coequalizing the underlying kernel pair implies compatibility with descent in the slice. -/
theorem comp_eq_of_kernelPair_comp_eq {X Y W : Over S} (f : X ⟶ Y) (g : X ⟶ W)
    [HasPullback f.left f.left]
    (h : pullback.fst f.left f.left ≫ g.left = pullback.snd f.left f.left ≫ g.left)
    {Z : Over S} (a b : Z ⟶ X) (hab : a ≫ f = b ≫ f) : a ≫ g = b ≫ g := by
  let l := pullback.lift a.left b.left (congrArg (fun c ↦ c.left) hab)
  apply OverMorphism.ext
  simpa only [Over.comp_left, ← Category.assoc, pullback.lift_fst, pullback.lift_snd, l] using
    congrArg (l ≫ ·) h

/-- A morphism in a slice category is effective epi if its underlying morphism is. -/
instance effectiveEpi_of_effectiveEpi_left {X Y : Over S} (f : X ⟶ Y)
    [EffectiveEpi f.left] : EffectiveEpi f := by
  classical
  let he {W : Over S} (e : X ⟶ W)
      (h : ∀ {Z : Over S} (g₁ g₂ : Z ⟶ X), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) :
      ∀ {Z : C} (g₁ g₂ : Z ⟶ X.left),
        g₁ ≫ f.left = g₂ ≫ f.left → g₁ ≫ e.left = g₂ ≫ e.left := by
    intro Z g₁ g₂ hg
    have hw : g₂ ≫ X.hom = g₁ ≫ X.hom := by
      rw [← Over.w f, ← Category.assoc, ← Category.assoc, hg]
    exact congrArg (fun k ↦ k.left)
      (h (homMk (U := Over.mk (g₁ ≫ X.hom)) g₁ rfl)
        (homMk g₂ hw) (OverMorphism.ext hg))
  refine ⟨⟨{
    desc := fun {W} e h ↦ homMk (EffectiveEpi.desc f.left e.left (he e h)) ?_
    fac := ?_
    uniq := ?_ }⟩⟩
  · apply (cancel_epi f.left).mp
    simp [← Category.assoc]
  · intro W e h
    exact OverMorphism.ext (EffectiveEpi.fac f.left e.left (he e h))
  · intro W e h m hm
    apply OverMorphism.ext
    exact EffectiveEpi.uniq f.left e.left (he e h) m.left (congrArg (fun k ↦ k.left) hm)

end CategoryTheory.Over
