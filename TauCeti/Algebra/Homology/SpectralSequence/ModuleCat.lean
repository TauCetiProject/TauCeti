/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Homology.ModuleCat.Noetherian

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.SpectralSequence.SerreClass

/-!
# Spectral sequences of modules

This file records lightweight persistence results for spectral sequences in `ModuleCat R`,
independent of Euler characteristics:

* `CategoryTheory.SpectralSequence.finite_page_X_of_le`: over a Noetherian ring `R`, finite
  generation of an object on page `r` persists to every later page `r' ≥ r`.
* `CategoryTheory.SpectralSequence.isNoetherian_page_X_of_le`: over any ring `R`, Noetherianity of
  an object on page `r` persists to every later page `r' ≥ r`.
* `CategoryTheory.SpectralSequence.rank_page_X_lt_aleph0_of_le`: over any ring `R`, finite rank
  (`Module.rank R _ < Cardinal.aleph0`) persists to every later page `r' ≥ r`.

## References

* Jean-Pierre Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54
  (1951), 425--505, Chapter II, Section 4.
* John McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Section 1.2.
-/

public section

open CategoryTheory

namespace CategoryTheory.SpectralSequence

universe u v

section NoetherianRing

variable {R : Type u} [Ring R] [IsNoetherianRing R] {κ : Type*} {c : ℤ → ComplexShape κ}
  {r₀ : ℤ}

/-- Over a Noetherian ring, finite generation of an object on page `r` persists to every later
page `r' ≥ r`. -/
lemma finite_page_X_of_le (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    {r : ℤ} (hr : r₀ ≤ r) {pq : κ} (h : Module.Finite R ((E.page r hr).X pq))
    (r' : ℤ) (hrr' : r ≤ r') :
    Module.Finite R ((E.page r' (hr.trans hrr')).X pq) :=
  (ModuleCat.isFG_iff _).1
    (E.prop_page_X_of_le (ModuleCat.isFG R) hr ((ModuleCat.isFG_iff _).2 h) r' hrr')

end NoetherianRing

section Ring

variable {R : Type u} [Ring R] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (E : SpectralSequence (ModuleCat.{v} R) c r₀)

/-- **Noetherianity propagates to later pages.** Over any ring `R`, if `(E.page r).X pq` is a
Noetherian `R`-module, then `(E.page r').X pq` is a Noetherian `R`-module for every `r' ≥ r`. -/
theorem isNoetherian_page_X_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    [h : IsNoetherian R ((E.page r).X pq)] (r' : ℤ) (hrr' : r ≤ r') :
    IsNoetherian R ((E.page r' (hr.trans hrr')).X pq) := by
  induction r', hrr' using Int.leInduction with
  | base => exact h
  | succ s hrs ih =>
    have : IsNoetherian R ((E.page s (hr.trans hrs)).X pq) := ih
    exact isNoetherian_of_linearEquiv (E.iso s (s + 1) pq rfl (hr.trans hrs)).toLinearEquiv

/-- **Finite rank propagates to later pages.** Over any ring `R`, if `(E.page r).X pq` has finite
rank (`Module.rank R ((E.page r).X pq) < Cardinal.aleph0`), then `(E.page r').X pq` has finite rank
for every `r' ≥ r`. -/
theorem rank_page_X_lt_aleph0_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ}
    (hrank : Module.rank R ((E.page r).X pq) < Cardinal.aleph0)
    (r' : ℤ) (hrr' : r ≤ r') :
    Module.rank R ((E.page r' (hr.trans hrr')).X pq) < Cardinal.aleph0 := by
  induction r', hrr' using Int.leInduction with
  | base => exact hrank
  | succ s hrs ih =>
    rw [(E.iso s (s + 1) pq rfl (hr.trans hrs)).symm.toLinearEquiv.rank_eq]
    exact (((E.page s (hr.trans hrs)).sc pq).rank_homology_le_rank_X₂).trans_lt ih

end Ring

end CategoryTheory.SpectralSequence
