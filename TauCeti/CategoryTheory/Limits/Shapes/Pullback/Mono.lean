/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Pullback squares and postcomposition with a monomorphism

A pullback square `IsPullback fst snd f g` stays a pullback square after postcomposing the cospan
`f`, `g` with a monomorphism `i` (`CategoryTheory.IsPullback.comp_mono`), and conversely a square
that is a pullback after postcomposition with `i` was one before
(`CategoryTheory.IsPullback.of_comp_mono`). These are the `IsPullback` forms of Mathlib's
`CategoryTheory.Limits.PullbackCone.isLimitOfCompMono` and
`CategoryTheory.Limits.PullbackCone.isLimitOfFactors`. In particular any `f` is the base change of
`f ≫ i` along a monomorphism `i`, with the identity as the other projection
(`CategoryTheory.IsPullback.of_id_snd_comp_mono`). If a functor `F` preserves the pullback of `f`
and `g`, and `F.map f` and `F.map g` factor as `f' ≫ i` and `g' ≫ i` for a monomorphism `i`, then
`F` sends pullbacks of `f` and `g` to pullbacks of `f'` and `g'`
(`CategoryTheory.IsPullback.map_of_comp_mono`).
-/

public section

namespace CategoryTheory.IsPullback

open Limits

variable {C : Type*} [Category* C] {P X Y Z W : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
  {g : Y ⟶ Z}

/-- A pullback of `f` and `g` is also a pullback of `f ≫ i` and `g ≫ i` for a monomorphism `i`. -/
theorem comp_mono (h : IsPullback fst snd f g) (i : Z ⟶ W) [Mono i] :
    IsPullback fst snd (f ≫ i) (g ≫ i) :=
  .of_isLimit' ⟨by rw [h.w_assoc]⟩ (PullbackCone.isLimitOfCompMono f g i _ h.isLimit)

/-- A pullback of `f ≫ i` and `g ≫ i` for a monomorphism `i` is also a pullback of `f` and `g`. -/
theorem of_comp_mono (i : Z ⟶ W) [Mono i] (h : IsPullback fst snd (f ≫ i) (g ≫ i)) :
    IsPullback fst snd f g :=
  .of_isLimit (PullbackCone.isLimitOfFactors _ _ i f g rfl rfl _ h.isLimit)

/-- For a monomorphism `i`, any `f` is the base change of `f ≫ i` along `i`, with the identity
as the other projection. -/
theorem of_id_snd_comp_mono (f : X ⟶ Z) (i : Z ⟶ W) [Mono i] : IsPullback f (𝟙 X) i (f ≫ i) :=
  .of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩

/-- Let `F` be a functor that preserves the pullback of `f` and `g`, and let `i : Z' ⟶ F.obj Z` be a
monomorphism through which `F.map f` and `F.map g` factor as `f'` and `g'`. The image under `F` of a
pullback of `f` and `g` is a pullback of `f'` and `g'`. For the Yoneda embedding, this says that the
pullback of `f` and `g` represents the fibre product of `f'` and `g'`. -/
theorem map_of_comp_mono {D : Type*} [Category* D] (F : C ⥤ D) [PreservesLimit (cospan f g) F]
    (h : IsPullback fst snd f g) {Z' : D} (i : Z' ⟶ F.obj Z) [Mono i] {f' : F.obj X ⟶ Z'}
    {g' : F.obj Y ⟶ Z'} (hf : f' ≫ i = F.map f) (hg : g' ≫ i = F.map g) :
    IsPullback (F.map fst) (F.map snd) f' g' :=
  .of_comp_mono i (by rw [hf, hg]; exact h.map F)

end CategoryTheory.IsPullback
