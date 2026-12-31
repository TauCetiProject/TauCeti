/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
public import TauCeti.CategoryTheory.Comma.Over
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Lifting properties and base change

A morphism over `S` lifts along a morphism over `S` exactly when the underlying morphism lifts
along the underlying morphism (`CategoryTheory.Over.Hom.exists_comp_eq_iff`): every such lift lies
over `S`.

Let `y : Y ⟶ B` be a morphism such that the functor `P ↦ P ×_B Y` from objects over `B` to objects
has a right adjoint. If every base change along a pullback of `y` of a morphism of `I` has the left
lifting property against `R`, then so does the base change along `y` of every morphism of the
saturation `I.rlp.llp` with target `B`
(`CategoryTheory.MorphismProperty.llp_of_isPullback`). This reduces the stability of a saturated
class under such base changes to its generators.
-/

public section

universe v u

namespace CategoryTheory

/-- **Lifting over a base.** A morphism `y : Z ⟶ Y` over `S` factors through `f : X ⟶ Y` over `S`
exactly when the underlying morphism of `y` factors through that of `f`. -/
theorem Over.Hom.exists_comp_eq_iff {C : Type u} [Category.{v} C] {S : C}
    {X Y Z : Over S} (f : X ⟶ Y) (y : Z ⟶ Y) :
    (∃ g : Z ⟶ X, g ≫ f = y) ↔ ∃ g : Z.left ⟶ X.left, g ≫ f.left = y.left :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g.left, (Over.comp_left ..).symm.trans (congrArg _ hg)⟩,
    fun ⟨g, hg⟩ ↦ ⟨Over.homMk g ((f.comp_hom_eq_of_comp_left_eq hg).trans (Over.w y)),
      Over.OverMorphism.ext hg⟩⟩

namespace MorphismProperty

open Limits

variable {C : Type u} [Category.{v} C] [HasPullbacks C] {A B X Y : C} {I R : MorphismProperty C}

/-- Let `y : Y ⟶ B` be a morphism along which the pullback functor `P ↦ P ×_B Y` is a left
adjoint. If the pullback of every morphism `j : P ⟶ Q` of `I` along every base change `Q' ⟶ Q` of
`y` has the left lifting property against `R`, then so does the pullback along `y` of every
morphism `i : A ⟶ B` of `I.rlp.llp`. -/
theorem llp_of_isPullback {i : A ⟶ B} {i' : X ⟶ Y} {t : X ⟶ A} {y : Y ⟶ B}
    [(Over.pullback y ⋙ Over.forget Y).IsLeftAdjoint]
    (hI : ∀ ⦃P Q P' Q' : C⦄ (j : P ⟶ Q) (j' : P' ⟶ Q') (p : P' ⟶ P) (q : Q' ⟶ Q) (z : Q' ⟶ Y)
      (b : Q ⟶ B), I j → IsPullback p j' j q → IsPullback q z b y → R.llp j')
    (hi : I.rlp.llp i) (sq : IsPullback t i' i y) : R.llp i' := by
  let F := Over.pullback y ⋙ Over.forget Y
  let adj := Adjunction.ofIsLeftAdjoint F
  let i₀ : Over.mk i ⟶ Over.mk (𝟙 B) := Over.homMk i
  -- The base change of `i` along `y` is the image of `i` under the left adjoint `F`.
  suffices h : R.llp (F.map i₀) by
    refine (R.llp.arrow_mk_iso_iff (Arrow.isoMk
      (sq.flip.isoIsPullback _ _ (IsPullback.of_hasPullback i y).flip)
      (asIso (pullback.snd (𝟙 B) y)).symm ?_)).2 h
    rw [← cancel_mono (pullback.snd (𝟙 B) y)]
    simp [F, i₀]
  intro E E' p hp
  -- The right adjoint sends morphisms of `R` to morphisms over `B` which lift against `I`.
  have hG : I.rlp (F.rightAdjoint.map p).left := by
    intro P Q j hj
    refine ⟨fun {a b} sq' ↦ ?_⟩
    let b' : Over.mk (b ≫ (F.rightAdjoint.obj E').hom) ⟶ F.rightAdjoint.obj E' := Over.homMk b
    let j' : Over.mk (j ≫ b ≫ (F.rightAdjoint.obj E').hom) ⟶
      Over.mk (b ≫ (F.rightAdjoint.obj E').hom) := Over.homMk j
    let a' : Over.mk (j ≫ b ≫ (F.rightAdjoint.obj E').hom) ⟶ F.rightAdjoint.obj E :=
      Over.homMk a (by simp only [Over.mk_hom, ← reassoc_of% sq'.w, Over.w])
    have := (adj.hasLiftingProperty_iff j' p).1 (hI j _ _ _ _ _ hj
      (Over.isPullback_pullback_map_left y j').flip (IsPullback.of_hasPullback _ y) _ hp)
    have sq'' : CommSq a' j' (F.rightAdjoint.map p) b' := ⟨Over.OverMorphism.ext sq'.w⟩
    exact ⟨⟨sq''.lift.left, congrArg CommaMorphism.left sq''.fac_left,
      congrArg CommaMorphism.left sq''.fac_right⟩⟩
  refine (adj.hasLiftingProperty_iff i₀ p).2 ⟨fun {a b} sq' ↦ ?_⟩
  have := hi _ hG
  have sq'' : CommSq a.left i (F.rightAdjoint.map p).left b.left :=
    ⟨congrArg CommaMorphism.left sq'.w⟩
  exact ⟨⟨Over.homMk sq''.lift (by rw [← Over.w (F.rightAdjoint.map p), sq''.fac_right_assoc,
    Over.w]), Over.OverMorphism.ext sq''.fac_left, Over.OverMorphism.ext sq''.fac_right⟩⟩

end MorphismProperty

end CategoryTheory
