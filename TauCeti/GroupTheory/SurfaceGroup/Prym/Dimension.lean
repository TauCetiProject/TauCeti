/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Character

/-!
# Dimension of compact Prym cohomology

Let `f : Orientable g 2 →* G` be surjective and kill the handle generators `aᵢ, bᵢ`. The
regular-module computation of `Prym/Regular.lean` identifies `compactPrymCohomology f R` with the
`R`-module of functions `(Fin g ⊕ Fin g) → G → R`. For a finite group `G` and a field `R`, this
gives the dimension
`finrank R (compactPrymCohomology f R) = 2 * g * Fintype.card G`.

This is the dimension count for the `R`-module of compact Prym characters in the setting of
`MappingClassGroupsAndCanonicalRepresentations` §6.1: the compact cohomology of the finite cover
has `2g` handle generators on each of the `|G|` sheets.

The `Nat.card` form `TauCeti.SurfaceGroup.Orientable.finrank_compactPrymCohomology` is proved in
`Prym/Character.lean`; this file records the equivalent `Fintype.card` form.

## Main result

* `TauCeti.SurfaceGroup.Orientable.finrank_compactPrymCohomology_fintype`
-/

public section

noncomputable section

open scoped Nat

namespace TauCeti.SurfaceGroup.Orientable

variable {g : ℕ} {G : Type*} [Group G] {f : Orientable g 2 →* G}

/-- **Dimension of compact Prym cohomology.** For a surjective `f : Orientable g 2 →* G` killing
the handle generators, a finite group `G` and a field `R`,
`dim_R compactPrymCohomology f R = 2 * g * |G|`. This is the `Fintype.card` form of
`TauCeti.SurfaceGroup.Orientable.finrank_compactPrymCohomology`. -/
theorem finrank_compactPrymCohomology_fintype (hf : Function.Surjective f)
    (ha : ∀ i, f (a g 2 i) = 1) (hb : ∀ i, f (b g 2 i) = 1)
    (R : Type*) [Field R] [Fintype G] :
    Module.finrank R (compactPrymCohomology f R) = 2 * g * Fintype.card G := by
  rw [← Nat.card_eq_fintype_card]
  exact finrank_compactPrymCohomology R hf ha hb

end TauCeti.SurfaceGroup.Orientable
