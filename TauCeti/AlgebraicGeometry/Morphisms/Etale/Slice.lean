/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Gluing étale slices

For two maps `s : R ⟶ U` and `t : R ⟶ V`, the slice associated to `g : W ⟶ U` is the map
`pullback.snd g s ≫ t`. If the slices of a family of maps to `U` are étale, so is
the slice of their coproduct. The argument works for any property local on the source.

Adapted from Claude's [EtaleSliceScheme.lean at f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EtaleSliceScheme.lean) (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u v

variable {R U V : Scheme.{u}} (t : R ⟶ V) (s : R ⟶ U) {σ : Type v} [Small.{u} σ]
  (W : σ → Scheme.{u})
  (g : ∀ i, W i ⟶ U)

/-- A source-local property of slices passes to the slice of the coproduct. -/
theorem IsZariskiLocalAtSource.slice_sigmaDesc (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource P] (h : ∀ i, P (pullback.snd (g i) s ≫ t)) :
    P (pullback.snd (Sigma.desc g) s ≫ t) := by
  refine IsZariskiLocalAtSource.of_openCover
    ((sigmaOpenCover W).pullback₁ (pullback.fst (Sigma.desc g) s)) fun (i : σ) ↦ ?_
  -- The pulled-back cover retains the index type σ by definition. Its component map
  -- is the first projection over Sigma.ι. Rewriting the dependent cover projections
  -- separately fails because their index types agree only after unfolding the cover.
  change P (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
    pullback.snd (Sigma.desc g) s ≫ t)
  have hi : IsPullback (pullback.snd (pullback.fst (Sigma.desc g) s) (Sigma.ι W i))
      (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
        pullback.snd (Sigma.desc g) s) (g i) s := by
    have h := (IsPullback.of_hasPullback (pullback.fst (Sigma.desc g) s)
      (Sigma.ι W i)).flip.paste_vert (IsPullback.of_hasPullback (Sigma.desc g) s)
    rwa [Sigma.ι_comp_desc] at h
  have key := hi.isoPullback_hom_snd
  rw [← Category.assoc, ← key, Category.assoc]
  exact (P.cancel_left_of_respectsIso _ _).2 (h i)

/-- If every slice `s⁻¹(W i) ⟶ V` through `t` is étale, the slice of `∐ W` is étale. -/
theorem etale_slice_sigmaDesc (hEt : ∀ i, Etale (pullback.snd (g i) s ≫ t)) :
    Etale (pullback.snd (Sigma.desc g) s ≫ t) := by
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.slice_sigmaDesc t s W g (@Etale : MorphismProperty Scheme.{u}) hEt

end AlgebraicGeometry
