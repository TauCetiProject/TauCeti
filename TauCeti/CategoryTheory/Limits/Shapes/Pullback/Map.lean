/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Base change of a fibre product

Let `X ⟶ S` and `Y ⟶ S` be two objects over `S`, and let `X' ⟶ S'` and `Y' ⟶ S'` be their base
changes along `f : S' ⟶ S`. Then the fibre product `X' ×_{S'} Y'` is the base change of
`X ×_S Y` along `f`, through the morphism `pullback.map` induced by `X' ⟶ X` and `Y' ⟶ Y`
(`CategoryTheory.IsPullback.pullback_map`). In other words, base change preserves fibre
products over the base. The first step needs only `Y' ⟶ S'` to be a base change: for any
`X' ⟶ X` over `f`, `X' ×_{S'} Y'` is the base change of the first projection `X ×_S Y ⟶ X` along
`X' ⟶ X` (`CategoryTheory.IsPullback.pullback_map_fst`). Symmetrically, if only `X' ⟶ S'` is a base
change, it is that of the second projection `X ×_S Y ⟶ Y` along `Y' ⟶ Y`
(`CategoryTheory.IsPullback.pullback_map_snd`). Likewise a morphism `X' ⟶ Y'` over `S'` lying over a
morphism `X ⟶ Y` over `S` is its base change (`CategoryTheory.IsPullback.of_bot_of_comp_eq`). In
particular, for `X ⟶ Y ⟶ Z` and `F ⟶ Z`, the induced morphism `X ×_Z F ⟶ Y ×_Z F` is the base
change of `X ⟶ Y` (`CategoryTheory.IsPullback.pullback_lift`). The canonical comparison isomorphism
`CategoryTheory.Limits.pullbackBaseChangeIso` has explicit projection formulas and is natural
in both objects over the base.

The map of pullbacks induced by monomorphisms on the two factors is a monomorphism
(`CategoryTheory.Limits.pullback.map_mono`), including a change of just the second factor
(`CategoryTheory.Limits.pullback.mapSnd_mono`).

Fibre products over a common base also commute with each other: if `T` is the fibre product of
`T₁` and `T₂` over `S`, and `X` that of `X₁` and `X₂`, then `T ×_S X` is the fibre product of
`T₁ ×_S X₁` and `T₂ ×_S X₂` over `S`, through the morphisms `pullback.map` induced by the
projections (`CategoryTheory.IsPullback.pullback_map_pullback_map`). This is the
middle-four interchange of fibre products,
`(T₁ ×_S T₂) ×_S (X₁ ×_S X₂) ≅ (T₁ ×_S X₁) ×_S (T₂ ×_S X₂)`.

The canonical identifications of an iterated fibre product with a direct fibre product commute
with maps in the first factor
(`CategoryTheory.Limits.pullbackLeftPullbackSndIso_inv_naturality`) and in the second factor
(`CategoryTheory.Limits.pullbackRightPullbackFstIso_hom_naturality`). For `Y ⟶ S`, `S' ⟶ S` and
`T ⟶ S`, the base change of `Y ×_S S'` along `T ×_S S' ⟶ S'` is canonically the base change of
`Y ×_S T` along `T ×_S S' ⟶ T` (`CategoryTheory.Limits.pullbackSndPullbackSndIso`).

Pullback squares are transported along an equivalence of categories `e : D ≌ D'`: a square in
`D` with a side `F.map snd` is a pullback square exactly when its image under `e.functor` is,
with `F ⋙ e.functor` replaced by an isomorphic functor `F'`
(`CategoryTheory.isPullback_equivalence_map_iff`).
-/

public section

namespace CategoryTheory.Limits

/-- The map of pullbacks induced by monomorphisms on the two factors is a monomorphism. -/
instance pullback.map_mono {C : Type*} [Category* C] {S T X Y X' Y' : C}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : X' ⟶ T} {g' : Y' ⟶ T}
    [HasPullback f g] [HasPullback f' g'] {a : X ⟶ X'} {b : Y ⟶ Y'} (c : S ⟶ T)
    [Mono a] [Mono b] (hf : f ≫ c = a ≫ f') (hg : g ≫ c = b ≫ g') :
    Mono (pullback.map f g f' g' a b c hf hg) := by
  constructor
  intro W l r h
  apply pullback.hom_ext
  · apply (cancel_mono a).mp
    simpa [pullback.map, Category.assoc] using congrArg (· ≫ pullback.fst f' g') h
  · apply (cancel_mono b).mp
    simpa [pullback.map, Category.assoc] using congrArg (· ≫ pullback.snd f' g') h

end CategoryTheory.Limits

namespace CategoryTheory.IsPullback

open Limits

variable {C : Type*} [Category* C] {S S' X Y X' Y' : C} {f : S' ⟶ S} {pX : X ⟶ S} {pY : Y ⟶ S}
  {pX' : X' ⟶ S'} {pY' : Y' ⟶ S'} {iX : X' ⟶ X} {iY : Y' ⟶ Y}

/-- If `Y' ⟶ S'` is the base change of `Y ⟶ S` along `f : S' ⟶ S`, then for any `X' ⟶ X` over
`f`, the morphism `X' ×_{S'} Y' ⟶ X ×_S Y` induced by `X' ⟶ X` and `Y' ⟶ Y` is the base change of
`X' ⟶ X` along the first projection `X ×_S Y ⟶ X`. -/
theorem pullback_map_fst [HasPullback pX pY] [HasPullback pX' pY'] (wX : pX' ≫ f = iX ≫ pX)
    (hY : IsPullback pY' iY f pY) :
    IsPullback (pullback.map pX' pY' pX pY iX iY f wX hY.w)
      (pullback.fst pX' pY') (pullback.fst pX pY) iX := by
  refine .of_right (h₁₂ := pullback.snd pX pY) ?_ (by simp)
    (IsPullback.of_hasPullback pX pY).flip
  simpa [wX] using (IsPullback.of_hasPullback pX' pY').flip.paste_horiz hY.flip

/-- If `X' ⟶ S'` is the base change of `X ⟶ S` along `f : S' ⟶ S`, then for any `Y' ⟶ Y` over
`f`, the morphism `X' ×_{S'} Y' ⟶ X ×_S Y` induced by `X' ⟶ X` and `Y' ⟶ Y` is the base change of
`Y' ⟶ Y` along the second projection `X ×_S Y ⟶ Y`. -/
theorem pullback_map_snd [HasPullback pX pY] [HasPullback pX' pY'] (hX : IsPullback pX' iX f pX)
    (wY : pY' ≫ f = iY ≫ pY) :
    IsPullback (pullback.map pX' pY' pX pY iX iY f hX.w wY)
      (pullback.snd pX' pY') (pullback.snd pX pY) iY := by
  refine .of_right (h₁₂ := pullback.fst pX pY) ?_ (by simp) (IsPullback.of_hasPullback pX pY)
  simpa [wY] using (IsPullback.of_hasPullback pX' pY').paste_horiz hX.flip

/-- **Base change preserves fibre products.** If `X' ⟶ S'` and `Y' ⟶ S'` are the base changes of
`X ⟶ S` and `Y ⟶ S` along `f : S' ⟶ S`, then `X' ×_{S'} Y'`, as an object over `S'`, is the base
change of `X ×_S Y` along `f`. -/
theorem pullback_map [HasPullback pX pY] [HasPullback pX' pY']
    (hX : IsPullback pX' iX f pX) (hY : IsPullback pY' iY f pY) :
    IsPullback (pullback.fst pX' pY' ≫ pX')
      (pullback.map pX' pY' pX pY iX iY f hX.w hY.w) f (pullback.fst pX pY ≫ pX) :=
  ((pullback_map_fst hX.w hY).paste_vert hX.flip).flip

/-- **Base change of a morphism over the base.** Let `X' ⟶ S'` and `Y' ⟶ S'` be the base changes
of `X ⟶ S` and `Y ⟶ S` along `f : S' ⟶ S`. A morphism `φ' : X' ⟶ Y'` over `S'` lying over a
morphism `φ : X ⟶ Y` over `S` is the base change of `φ`. Mathlib's `IsPullback.of_bot'` is the
case where `φ'` is the morphism `IsPullback.lift` induced by `φ`. -/
theorem of_bot_of_comp_eq {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (hX : IsPullback iX pX' pX f)
    (hY : IsPullback iY pY' pY f) (hφ : φ ≫ pY = pX) (h₁ : φ' ≫ iY = iX ≫ φ)
    (h₂ : φ' ≫ pY' = pX') : IsPullback iX φ' φ iY :=
  .of_bot (by rwa [h₂, hφ]) h₁.symm hY

/-- Let `P` be the fibre product of a composite `p ≫ φ : X ⟶ Y ⟶ Z` with `ψ : F ⟶ Z`. Then the
morphism `P ⟶ Y ×_Z F` induced by `p` is the base change of `p` along the first projection
`Y ×_Z F ⟶ Y`. -/
theorem pullback_lift {P Z F : C} {p : X ⟶ Y} {φ : Y ⟶ Z} {ψ : F ⟶ Z} {u : P ⟶ X} {g : P ⟶ F}
    [HasPullback φ ψ] (h : IsPullback u g (p ≫ φ) ψ) :
    IsPullback (pullback.lift (u ≫ p) g ((Category.assoc _ _ _).trans h.w)) u
      (pullback.fst φ ψ) p :=
  (h.of_bot_of_comp_eq (.of_hasPullback φ ψ) rfl (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)).flip

section Interchange

variable {T T₁ T₂ X₁ X₂ : C} {t : T ⟶ S} {t₁ : T₁ ⟶ S} {t₂ : T₂ ⟶ S} {x : X ⟶ S} {x₁ : X₁ ⟶ S}
  {x₂ : X₂ ⟶ S} {p₁ : T ⟶ T₁} {p₂ : T ⟶ T₂} {q₁ : X ⟶ X₁} {q₂ : X ⟶ X₂}

/-- **Fibre products commute with fibre products.** If `T` is the fibre product of `T₁` and `T₂`
over `S`, and `X` is the fibre product of `X₁` and `X₂` over `S`, then `T ×_S X` is the fibre
product of `T₁ ×_S X₁` and `T₂ ×_S X₂` over `S`, with the projections induced by those of `T` and
`X`. -/
theorem pullback_map_pullback_map [HasPullback t x] [HasPullback t₁ x₁] [HasPullback t₂ x₂]
    (hT : IsPullback p₁ p₂ t₁ t₂) (hX : IsPullback q₁ q₂ x₁ x₂)
    (ht₁ : p₁ ≫ t₁ = t) (hx₁ : q₁ ≫ x₁ = x) :
    IsPullback (pullback.map t x t₁ x₁ p₁ q₁ (𝟙 S) (by simp [ht₁]) (by simp [hx₁]))
      (pullback.map t x t₂ x₂ p₂ q₂ (𝟙 S) (by simp [← hT.w, ht₁]) (by simp [← hX.w, hx₁]))
      (pullback.snd t₁ x₁ ≫ x₁) (pullback.snd t₂ x₂ ≫ x₂) := by
  have hx₂ : q₂ ≫ x₂ = x := hX.w.symm.trans hx₁
  -- A cone over the two factor fibre products gives compatible maps to `T` and to `X`.
  let lT (c : PullbackCone (pullback.snd t₁ x₁ ≫ x₁) (pullback.snd t₂ x₂ ≫ x₂)) : c.pt ⟶ T :=
    hT.lift (c.fst ≫ pullback.fst _ _) (c.snd ≫ pullback.fst _ _) <| by
      simpa only [Category.assoc, pullback.condition] using c.condition
  let lX (c : PullbackCone (pullback.snd t₁ x₁ ≫ x₁) (pullback.snd t₂ x₂ ≫ x₂)) : c.pt ⟶ X :=
    hX.lift (c.fst ≫ pullback.snd _ _) (c.snd ≫ pullback.snd _ _) <| by
      simpa only [Category.assoc] using c.condition
  refine ⟨⟨by simp [hx₁, hx₂]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ pullback.lift (lT c) (lX c) ?_) (fun c ↦ ?_) (fun c ↦ ?_) (fun c m h₁ h₂ ↦ ?_)⟩⟩
  · simp [lT, lX, ← ht₁, ← hx₁, pullback.condition]
  · apply pullback.hom_ext <;> simp [lT, lX]
  · apply pullback.hom_ext <;> simp [lT, lX]
  · apply pullback.hom_ext
    · apply hT.hom_ext
      · simpa [lT] using congrArg (· ≫ pullback.fst t₁ x₁) h₁
      · simpa [lT] using congrArg (· ≫ pullback.fst t₂ x₂) h₂
    · apply hX.hom_ext
      · simpa [lX] using congrArg (· ≫ pullback.snd t₁ x₁) h₁
      · simpa [lX] using congrArg (· ≫ pullback.snd t₂ x₂) h₂

end Interchange

end CategoryTheory.IsPullback

namespace CategoryTheory.Limits

section MapSnd

variable {C : Type*} [Category* C] {X Y S : C} (i : X ⟶ Y) (f : Y ⟶ S) {f' : X ⟶ S}
  (hi : i ≫ f = f')

/-- The morphism induced by changing the second factor is the base change of that change
along the second projection. -/
theorem isPullback_mapSnd_snd {T : C} (π : T ⟶ S)
    [HasPullback π f] [HasPullback π f'] :
    IsPullback (pullback.mapSnd π f f' i hi) (pullback.snd π f') (pullback.snd π f) i := by
  rw [pullback.mapSnd_def]
  exact IsPullback.pullback_map_snd .of_id_snd (by simp [hi])

/-- Changing the first factor over the base gives a pullback square between the
morphisms induced by changing the second factor. -/
theorem isPullback_pullbackMap_left_mapSnd [HasPullbacksAlong f] [HasPullbacksAlong f']
    {T W : Over S} (a : W ⟶ T) :
    IsPullback ((Over.pullback f').map a).left (pullback.mapSnd W.hom f f' i hi)
      (pullback.mapSnd T.hom f f' i hi) ((Over.pullback f).map a).left := by
  refine (IsPullback.of_bot ?_ ?_ (isPullback_mapSnd_snd i f hi T.hom)).flip
  · simpa only [Over.pullback_map_left, pullback.lift_snd] using isPullback_mapSnd_snd i f hi W.hom
  · apply pullback.hom_ext <;> simp [Over.pullback_map_left]

end MapSnd

/-- Changing the second factor of a pullback by a monomorphism gives a monomorphism. -/
instance pullback.mapSnd_mono {C : Type*} [Category* C] {S X Y Y' : C}
    (π : X ⟶ S) (a : Y ⟶ S) (a' : Y' ⟶ S) (k : Y' ⟶ Y) (hk : k ≫ a = a')
    [HasPullback π a] [HasPullback π a'] [Mono k] : Mono (pullback.mapSnd π a a' k hk) := by
  rw [pullback.mapSnd_def]
  infer_instance

section BaseChange

variable {C : Type*} [Category* C] {X Y S S' : C}
  (f : X ⟶ S) (g : Y ⟶ S) (φ : S' ⟶ S) [HasPullback f g] [HasPullback f φ] [HasPullback g φ]
  [HasPullback (pullback.fst f g ≫ f) φ] [HasPullback (pullback.snd f φ) (pullback.snd g φ)]

/-- Base change of a fibre product is the fibre product of the base changes, with both
base-changed factors regarded as objects over `S'` through their second projections. -/
noncomputable def pullbackBaseChangeIso :
    pullback (pullback.fst f g ≫ f) φ ≅
      pullback (pullback.snd f φ) (pullback.snd g φ) :=
  (((IsPullback.of_hasPullback f φ).flip.pullback_map
    (IsPullback.of_hasPullback g φ).flip).flip.isoPullback).symm

/-- The first projection of the base-change comparison is the base change of the first
projection. -/
@[reassoc (attr := simp)]
theorem pullbackBaseChangeIso_hom_fst :
    (pullbackBaseChangeIso f g φ).hom ≫ pullback.fst _ _ =
      pullback.map (pullback.fst f g ≫ f) φ f φ (pullback.fst f g) (𝟙 S') (𝟙 S)
        (by simp) (by simp) := by
  apply (cancel_epi (pullbackBaseChangeIso f g φ).inv).mp
  apply pullback.hom_ext <;> simp [pullbackBaseChangeIso]

/-- The second projection of the base-change comparison is the base change of the second
projection. -/
@[reassoc (attr := simp)]
theorem pullbackBaseChangeIso_hom_snd :
    (pullbackBaseChangeIso f g φ).hom ≫ pullback.snd _ _ =
      pullback.map (pullback.fst f g ≫ f) φ g φ (pullback.snd f g) (𝟙 S') (𝟙 S)
        (by simp [pullback.condition]) (by simp) := by
  apply (cancel_epi (pullbackBaseChangeIso f g φ).inv).mp
  apply pullback.hom_ext <;> simp [pullbackBaseChangeIso, pullback.condition]

/-- The inverse base-change comparison projects to the original fibre product by the
projections from both base changes. -/
@[reassoc (attr := simp)]
theorem pullbackBaseChangeIso_inv_fst :
    (pullbackBaseChangeIso f g φ).inv ≫ pullback.fst _ _ =
      pullback.map _ _ f g (pullback.fst f φ) (pullback.fst g φ)
        φ pullback.condition.symm pullback.condition.symm := by
  simp [pullbackBaseChangeIso]

/-- The inverse base-change comparison commutes with the structure morphisms to the new base
`S'`, so the comparison is an isomorphism over `S'`. -/
@[reassoc (attr := simp)]
theorem pullbackBaseChangeIso_inv_snd :
    (pullbackBaseChangeIso f g φ).inv ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ pullback.snd f φ := by
  simp [pullbackBaseChangeIso]

/-- The base-change comparison is natural in both objects over the base. -/
@[reassoc]
theorem pullbackBaseChangeIso_naturality {X' Y' : C}
    (f' : X' ⟶ S) (g' : Y' ⟶ S) [HasPullback f' g'] [HasPullback f' φ] [HasPullback g' φ]
    [HasPullback (pullback.fst f' g' ≫ f') φ] [HasPullback (pullback.snd f' φ) (pullback.snd g' φ)]
    (a : X ⟶ X') (b : Y ⟶ Y')
    (ha : a ≫ f' = f) (hb : b ≫ g' = g) :
    pullback.map (pullback.fst f g ≫ f) φ (pullback.fst f' g' ≫ f') φ
        (pullback.map f g f' g' a b (𝟙 S) (by simp [ha]) (by simp [hb]))
        (𝟙 S') (𝟙 S) (by simp [ha]) (by simp) ≫
        (pullbackBaseChangeIso f' g' φ).hom =
      (pullbackBaseChangeIso f g φ).hom ≫
        pullback.map (pullback.snd f φ) (pullback.snd g φ)
          (pullback.snd f' φ) (pullback.snd g' φ)
          (pullback.map f φ f' φ a (𝟙 S') (𝟙 S) (by simp [ha]) (by simp))
          (pullback.map g φ g' φ b (𝟙 S') (𝟙 S) (by simp [hb]) (by simp))
          (𝟙 S') (by simp) (by simp) := by
  ext <;> simp

end BaseChange

/-- The inverse canonical isomorphism between a direct and an iterated pullback is natural in
morphisms of the first factor over the common base. -/
@[reassoc]
theorem pullbackLeftPullbackSndIso_inv_naturality
    {C : Type*} [Category* C] {S T U X Y : C}
    (a : X ⟶ S) (b : Y ⟶ S) (g : T ⟶ S) (h : U ⟶ T)
    [HasPullback a g] [HasPullback b g]
    [HasPullback (pullback.snd a g) h] [HasPullback (pullback.snd b g) h]
    (φ : X ⟶ Y) (hφ : φ ≫ b = a) :
    pullback.map a (h ≫ g) b (h ≫ g) φ (𝟙 U) (𝟙 S) (by simp [hφ]) (by simp) ≫
        (pullbackLeftPullbackSndIso b g h).inv =
      (pullbackLeftPullbackSndIso a g h).inv ≫
        pullback.map (pullback.snd a g) h (pullback.snd b g) h
          (pullback.map a g b g φ (𝟙 T) (𝟙 S) (by simp [hφ]) (by simp)) (𝟙 U) (𝟙 T)
          (by simp) (by simp) := by
  ext <;> simp

/-- The canonical isomorphism between an iterated and a direct pullback is natural in morphisms
of the second factor over the common base: base change in two stages, along `g` and then along
`h`, agrees with base change along `h ≫ g`. -/
@[reassoc]
theorem pullbackRightPullbackFstIso_hom_naturality
    {C : Type*} [Category* C] {S T U X Y : C}
    (a : X ⟶ S) (b : Y ⟶ S) (g : T ⟶ S) (h : U ⟶ T)
    [HasPullback g a] [HasPullback g b]
    [HasPullback h (pullback.fst g a)] [HasPullback h (pullback.fst g b)]
    (φ : X ⟶ Y) (hφ : φ ≫ b = a) :
    pullback.map h (pullback.fst g a) h (pullback.fst g b) (𝟙 U)
        (pullback.map g a g b (𝟙 T) φ (𝟙 S) (by simp) (by simp [hφ])) (𝟙 T)
        (by simp) (by simp) ≫
        (pullbackRightPullbackFstIso g b h).hom =
      (pullbackRightPullbackFstIso g a h).hom ≫
        pullback.map (h ≫ g) a (h ≫ g) b (𝟙 U) φ (𝟙 S) (by simp) (by simp [hφ]) := by
  ext <;> simp

section PullbackSndPullbackSnd

variable {C : Type*} [Category* C] {S S' T Y : C} (f : Y ⟶ S) (p : S' ⟶ S) (q : T ⟶ S)
  [HasPullback f p] [HasPullback f q] [HasPullback q p]
  [HasPullback (pullback.snd f p) (pullback.snd q p)]
  [HasPullback (pullback.snd f q) (pullback.fst q p)]

/-- The canonical isomorphism `(Y ×_S S') ×_{S'} (T ×_S S') ≅ (Y ×_S T) ×_T (T ×_S S')`: the base
change of `Y ×_S S'` along `T ×_S S' ⟶ S'` is the base change of `Y ×_S T` along
`T ×_S S' ⟶ T`, both being `Y ×_S (T ×_S S')`. On points it sends `((y, s), (t, s))` to
`((y, t), (t, s))`. -/
noncomputable def pullbackSndPullbackSndIso :
    pullback (pullback.snd f p) (pullback.snd q p) ≅
      pullback (pullback.snd f q) (pullback.fst q p) :=
  pullbackLeftPullbackSndIso f p (pullback.snd q p) ≪≫
    pullback.congrHom rfl pullback.condition.symm ≪≫
      (pullbackLeftPullbackSndIso f q (pullback.fst q p)).symm

/-- The comparison `pullbackSndPullbackSndIso`, followed by the projections to `Y ×_S T` and then
to `Y`, is the projection to `Y ×_S S'` followed by the projection to `Y`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_hom_fst_fst :
    (pullbackSndPullbackSndIso f p q).hom ≫ pullback.fst _ _ ≫ pullback.fst f q =
      pullback.fst _ _ ≫ pullback.fst f p := by
  simp [pullbackSndPullbackSndIso]

/-- The comparison `pullbackSndPullbackSndIso`, followed by the projections to `Y ×_S T` and then
to `T`, is the projection to `T ×_S S'` followed by the projection to `T`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_hom_fst_snd :
    (pullbackSndPullbackSndIso f p q).hom ≫ pullback.fst _ _ ≫ pullback.snd f q =
      pullback.snd _ _ ≫ pullback.fst q p := by
  simp [pullbackSndPullbackSndIso]

/-- The comparison `pullbackSndPullbackSndIso` lies over `T ×_S S'`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_hom_snd :
    (pullbackSndPullbackSndIso f p q).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [pullbackSndPullbackSndIso]

/-- The inverse of `pullbackSndPullbackSndIso`, followed by the projections to `Y ×_S S'` and
then to `Y`, is the projection to `Y ×_S T` followed by the projection to `Y`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_inv_fst_fst :
    (pullbackSndPullbackSndIso f p q).inv ≫ pullback.fst _ _ ≫ pullback.fst f p =
      pullback.fst _ _ ≫ pullback.fst f q := by
  simp [pullbackSndPullbackSndIso]

/-- The inverse of `pullbackSndPullbackSndIso`, followed by the projections to `Y ×_S S'` and
then to `S'`, is the projection to `T ×_S S'` followed by the projection to `S'`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_inv_fst_snd :
    (pullbackSndPullbackSndIso f p q).inv ≫ pullback.fst _ _ ≫ pullback.snd f p =
      pullback.snd _ _ ≫ pullback.snd q p := by
  simp [pullbackSndPullbackSndIso]

/-- The inverse of `pullbackSndPullbackSndIso` lies over `T ×_S S'`. -/
@[reassoc (attr := simp)]
theorem pullbackSndPullbackSndIso_inv_snd :
    (pullbackSndPullbackSndIso f p q).inv ≫ pullback.snd _ _ = pullback.snd _ _ := by
  simp [pullbackSndPullbackSndIso]

end PullbackSndPullbackSnd

end CategoryTheory.Limits

namespace CategoryTheory

section Equivalence

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {D' : Type*} [Category* D']
  {F : C ⥤ D} {F' : C ⥤ D'} {e : D ≌ D'}
  (i : F ⋙ e.functor ≅ F')

/-- A square with a side `F.map snd` is a pullback square exactly when its image under the
equivalence `e`, with `F ⋙ e.functor` replaced by `F'` through `i`, is a pullback square. -/
lemma isPullback_equivalence_map_iff {X Y : D} {f : X ⟶ Y} {a b : C} {g : F.obj a ⟶ Y}
    {fst : F.obj b ⟶ X} {snd : b ⟶ a} :
    IsPullback (i.inv.app b ≫ e.functor.map fst) (F'.map snd) (e.functor.map f)
      (i.inv.app a ≫ e.functor.map g) ↔ IsPullback fst (F.map snd) f g := by
  have hsnd : F'.map snd ≫ i.inv.app a = i.inv.app b ≫ e.functor.map (F.map snd) :=
    i.inv.naturality snd
  constructor
  · intro h
    refine IsPullback.of_map e.functor (e.functor.map_injective ?_) ?_
    · have := h.w
      simp only [Category.assoc, reassoc_of% hsnd, cancel_epi] at this
      simpa only [Functor.map_comp] using this
    · exact h.of_iso (i.app b).symm (Iso.refl _) (i.app a).symm (Iso.refl _) (by simp) hsnd
        (by simp) (by simp)
  · intro h
    exact (h.map e.functor).of_iso (i.app b) (Iso.refl _) (i.app a) (Iso.refl _)
      (by simp) (i.hom.naturality snd) (by simp) (by simp)

end Equivalence

end CategoryTheory
