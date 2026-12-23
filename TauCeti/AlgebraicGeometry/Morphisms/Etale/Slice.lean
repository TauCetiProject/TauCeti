/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Restrict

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

/-- If every slice `s⁻¹(W i) ⟶ V` through `t` is étale, the slice of `∐ W` is étale. -/
theorem etale_slice_sigmaDesc (hEt : ∀ i, Etale (pullback.snd (g i) s ≫ t)) :
    Etale (pullback.snd (Sigma.desc g) s ≫ t) := by
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.slice_sigmaDesc t s W g (@Etale : MorphismProperty Scheme.{u}) hEt

end AlgebraicGeometry
