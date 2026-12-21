/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Gluing étale slices

For two maps `s, t : R ⟶ U`, the slice associated to `g : W ⟶ U` is the map
`pullback.snd g s ≫ t`. If the slices of a family of maps to `U` are étale, so is
the slice of their coproduct.

Adapted from Claude's [EtaleSliceScheme.lean at f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EtaleSliceScheme.lean) (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {R U : Scheme.{u}} (t s : R ⟶ U) {σ : Type u} (W : σ → Scheme.{u})
  (g : ∀ i, W i ⟶ U)

/-- If every slice `s⁻¹(W i) ⟶ U` through `t` is étale, the slice of `∐ W` is étale. -/
theorem etale_slice_sigmaDesc (hEt : ∀ i, Etale (pullback.snd (g i) s ≫ t)) :
    Etale (pullback.snd (Sigma.desc g) s ≫ t) := by
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := @RingHom.Etale)
  have _inst : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := (@Etale : MorphismProperty Scheme.{u}))
    ((sigmaOpenCover W).pullback₁ (pullback.fst (Sigma.desc g) s))]
  intro i
  change σ at i
  change Etale (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
    pullback.snd (Sigma.desc g) s ≫ t)
  have hi : IsPullback (pullback.snd (pullback.fst (Sigma.desc g) s) (Sigma.ι W i))
      (pullback.fst (pullback.fst (Sigma.desc g) s) (Sigma.ι W i) ≫
        pullback.snd (Sigma.desc g) s) (g i) s := by
    have h := (IsPullback.of_hasPullback (pullback.fst (Sigma.desc g) s)
      (Sigma.ι W i)).flip.paste_vert (IsPullback.of_hasPullback (Sigma.desc g) s)
    rwa [Sigma.ι_comp_desc] at h
  have key := hi.isoPullback_hom_snd
  rw [← Category.assoc, ← key, Category.assoc]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@Etale : MorphismProperty Scheme.{u}) _ _).2 (hEt i)

end AlgebraicGeometry
