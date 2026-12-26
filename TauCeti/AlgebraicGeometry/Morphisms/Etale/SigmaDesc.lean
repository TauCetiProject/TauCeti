/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Étaleness after pulling back a coproduct

For `s : R ⟶ U` and `t : R ⟶ V`, pull back a family of maps `g i : W i ⟶ U` along `s` and
compose the projections to `R` with `t`. If all the resulting maps are étale, so is the
corresponding map for the coproduct.

Adapted from Claude's [EtaleSliceScheme.lean at f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EtaleSliceScheme.lean) (Apache 2.0).
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u v

variable {R U V : Scheme.{u}} (t : R ⟶ V) (s : R ⟶ U) {σ : Type v} [Small.{u} σ]
  (W : σ → Scheme.{u})
  (g : ∀ i, W i ⟶ U)

/-- If every `pullback.snd (g i) s ≫ t` is étale, so is `pullback.snd (Sigma.desc g) s ≫ t`. -/
theorem etale_pullback_snd_sigmaDesc_comp (hEt : ∀ i, Etale (pullback.snd (g i) s ≫ t)) :
    Etale (pullback.snd (Sigma.desc g) s ≫ t) := by
  let _ := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := (@Etale : MorphismProperty Scheme.{u})) (Q := @RingHom.Etale)
  exact IsZariskiLocalAtSource.pullback_snd_sigmaDesc_comp t s W g
    (@Etale : MorphismProperty Scheme.{u}) hEt

end AlgebraicGeometry
