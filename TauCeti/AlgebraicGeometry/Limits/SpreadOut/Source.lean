/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
import TauCeti.CategoryTheory.Filtered.Basic
import TauCeti.CategoryTheory.MorphismProperty.Local
import TauCeti.CategoryTheory.MorphismProperty.Limits.Cofiltered

/-!
# Spreading out from affine source charts

Let `p : X ⟶ Dᵢ` be a family with quasi-compact source over a stage of a cofiltered diagram.
Suppose a property is Zariski local on the source and stable under base change along the
transition maps. If it holds over the limit and spreads out to some stage on each affine
open of `X`, then it holds at a single stage for all of `X`.

`CategoryTheory.MorphismProperty.exists_pullback_snd_of_forall_isAffine` allows any map
to `Dᵢ` in place of the limit projection.

The reduction to a finite affine cover adapts the argument of
`CategoryTheory.Limits.IsLimit.exists_isProper_pullback_snd` in
`TauCeti.AlgebraicGeometry.Limits.Proper` to a cover of the source.
-/

public section

open AlgebraicGeometry CategoryTheory.Limits

namespace CategoryTheory.MorphismProperty

universe u

/-- Suppose `P` is Zariski local on the source and stable under base change along the
transition maps of a cofiltered diagram `D`. For every affine open `U` of `X`, assume that
if `U ⟶ Dᵢ` has `P` after base change along `s`, then it has `P` after base change to some
stage over `i`. If `X` is quasi-compact, the same implication holds for `p : X ⟶ Dᵢ`. -/
theorem exists_pullback_snd_of_forall_isAffine (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P]
    {I : Type*} [Category* I] [IsCofilteredOrEmpty I] {D : I ⥤ Scheme.{u}} {i : I}
    {S X : Scheme.{u}} [CompactSpace X] (p : X ⟶ D.obj i) (s : S ⟶ D.obj i)
    (h : ∀ {U : Scheme.{u}} [IsAffine U] (e : U ⟶ X) [IsOpenImmersion e],
      P (pullback.snd (e ≫ p) s) → ∃ (j : I) (t : j ⟶ i), P (pullback.snd (e ≫ p) (D.map t)))
    (hp : P (pullback.snd p s))
    -- For concrete properties such as smoothness, instance search finds global stability
    -- but can miss the instance for stability along a given morphism.
    (hstable : ∀ {j k : I} (t : j ⟶ k), P.IsStableUnderBaseChangeAlong (D.map t) := by
      first
      | infer_instance
      | exact fun _ ↦ ⟨CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback⟩) :
    ∃ (j : I) (t : j ⟶ i), P (pullback.snd p (D.map t)) := by
  let 𝒰 := X.affineCover.finiteSubcover
  simp_rw [P.pullback_snd_iff_of_zeroHypercover_source 𝒰 p] at hp ⊢
  refine IsCofiltered.exists_forall_of_stable ?_ (fun b ↦ h (𝒰.f b) (hp b))
  intro b j k t g ht
  have := hstable g
  exact pullback_snd_of_comp_eq_of_stableAlong (𝒰.f b ≫ p) (D.map t) (D.map g)
    (D.map_comp g t).symm ht

end CategoryTheory.MorphismProperty
