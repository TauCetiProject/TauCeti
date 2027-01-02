/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Pullback squares in a cartesian monoidal category

In a cartesian monoidal category the first projection `G ⊗ H ⟶ G` is stable under base change:
its pullback along a morphism `f : X ⟶ G` is the first projection `X ⊗ H ⟶ X`, with `f ▷ H` as
the comparison map (`TauCeti.isPullback_fst_whiskerRight`). In particular these pullbacks exist
without assuming that the category has pullbacks. The mirrored statement for the second projection
is `TauCeti.isPullback_snd_whiskerLeft`.

The tensor product of two pullback squares is a pullback square
(`CategoryTheory.IsPullback.tensorHom`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The first projection `G ⊗ H ⟶ G` pulls back along `f : X ⟶ G` to the first projection
`X ⊗ H ⟶ X`: a point of `X` and a point of `G ⊗ H` over the same point of `G` are a point of
`X ⊗ H`. -/
theorem isPullback_fst_whiskerRight {X G : C} (f : X ⟶ G) (H : C) :
    IsPullback (fst X H) (f ▷ H) f (fst G H) :=
  IsPullback.of_isLimit' ⟨by simp⟩ <|
    PullbackCone.IsLimit.mk _ (fun c ↦ lift c.fst (c.snd ≫ snd G H)) (fun c ↦ by simp)
      (fun c ↦ by ext <;> simp [← c.condition]) (fun c m h₁ h₂ ↦ by ext <;> simp [← h₁, ← h₂])

/-- The second projection `H ⊗ G ⟶ G` pulls back along `f : X ⟶ G` to the second projection
`H ⊗ X ⟶ X`. -/
theorem isPullback_snd_whiskerLeft {X G : C} (H : C) (f : X ⟶ G) :
    IsPullback (snd H X) (H ◁ f) f (snd H G) :=
  IsPullback.of_isLimit' ⟨by simp⟩ <|
    PullbackCone.IsLimit.mk _ (fun c ↦ lift (c.snd ≫ fst H G) c.fst) (fun c ↦ by simp)
      (fun c ↦ by ext <;> simp [← c.condition]) (fun c m h₁ h₂ ↦ by ext <;> simp [← h₁, ← h₂])

end TauCeti

namespace CategoryTheory.IsPullback

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The tensor product of two pullback squares in a cartesian monoidal category is a pullback
square. For the chosen product `⨯` this is `CategoryTheory.IsPullback.prodMap`. -/
theorem tensorHom {P X Y Z P' X' Y' Z' : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a' : P' ⟶ X'} {b' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (s : IsPullback a b f g) (t : IsPullback a' b' f' g') :
    IsPullback (a ⊗ₘ a') (b ⊗ₘ b') (f ⊗ₘ f') (g ⊗ₘ g') := by
  let e (U V : C) : U ⨯ V ≅ U ⊗ V :=
    (prodIsProd U V).conePointUniqueUpToIso (tensorProductIsBinaryProduct U V)
  have e_fst (U V : C) : (e U V).hom ≫ fst U V = prod.fst :=
    (prodIsProd U V).conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.left⟩
  have e_snd (U V : C) : (e U V).hom ≫ snd U V = prod.snd :=
    (prodIsProd U V).conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.right⟩
  have naturality {U V U' V' : C} (h : U ⟶ V) (h' : U' ⟶ V') :
      prod.map h h' ≫ (e V V').hom = (e U U').hom ≫ (h ⊗ₘ h') := by
    ext <;> simp [e_fst, e_snd, reassoc_of% e_fst, reassoc_of% e_snd]
  exact (s.prodMap t).of_iso (e _ _) (e _ _) (e _ _) (e _ _) (naturality _ _) (naturality _ _)
    (naturality _ _) (naturality _ _)

end CategoryTheory.IsPullback
