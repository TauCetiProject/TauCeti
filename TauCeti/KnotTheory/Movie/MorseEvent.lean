/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Morse events of a movie and the Morse Euler count

A surface `Σ` in a product `M × [0, 1]` on which the time coordinate is a Morse function is read
as a *movie*: between critical values its slices move by isotopy, and at each critical point one
of three elementary *Morse events* happens to the slice, according to the index of the critical
point.

* a **birth** (index `0`): a small unknotted circle appears;
* a **saddle** (index `1`): the slice is changed by surgery along a band;
* a **death** (index `2`): a small unknotted circle disappears.

This file records the events (`TauCeti.MorseEvent`), their Morse indices
(`TauCeti.MorseEvent.index`) and the *Morse Euler count*
`#births − #saddles + #deaths = ∑ (−1) ^ index` of the word of events of a movie, read in
increasing time (`TauCeti.KnotTheory.morseEulerCount`). Since `Σ` is built from a collar of its
incoming boundary by one handle per critical point, of the event's index, the count of a movie
presenting `Σ` is the Euler characteristic of `Σ` relative to its incoming boundary: `χ(Σ)` for a
link cobordism, since a link has Euler characteristic `0`, and `χ(Σ) − |E| / 2` for a tangle
cobordism whose incoming tangle has `|E| / 2` arcs. That identification needs the realization of
movies as surfaces and is not proved in this file, which proves the combinatorial behaviour of
the count that the identification refines:

* it is additive under concatenation of movies (`TauCeti.KnotTheory.morseEulerCount_append`);
* it is `#births − #saddles + #deaths` (`TauCeti.KnotTheory.morseEulerCount_eq_count`);
* it is unchanged by reordering the events (`List.Perm.morseEulerCount_eq`), in particular by
  interchanging two consecutive events with disjoint supports;
* it is unchanged by deleting two consecutive events of adjacent indices
  (`TauCeti.KnotTheory.morseEulerCount_append_cons_cons`), as in the cancellation of a birth
  against a saddle or of a saddle against a death;
* it has the parity of the number of events (`TauCeti.KnotTheory.morseEulerCount_emod_two`).

The examples at the end compute the count of the standard movies of the sphere, the torus, the
projective plane and the pair of pants.

## References

* J. S. Carter, M. Saito, *Knotted surfaces and their diagrams*, Math. Surveys Monogr. 55, Amer.
  Math. Soc. (1998), Chapter 1 (movies and their critical events).
* D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005),
  1443–1499, Definition 6.2 (the degree `χ(C) − |B| / 2` of a tangle cobordism).
-/

public section

namespace TauCeti

/-- The elementary Morse events of a movie: what happens to a slice as time passes an index-`0`,
index-`1` or index-`2` critical point of the time function on the surface. -/
inductive MorseEvent
  /-- A birth: a small unknotted circle appears, at an index-`0` critical point. -/
  | birth
  /-- A saddle: the slice changes by surgery along a band, at an index-`1` critical point. -/
  | saddle
  /-- A death: a small unknotted circle disappears, at an index-`2` critical point. -/
  | death
  deriving DecidableEq, Repr

namespace MorseEvent

/-- The Morse index of the critical point of the time function at an event: `0` for a birth,
`1` for a saddle and `2` for a death. -/
def index : MorseEvent → ℕ
  | birth => 0
  | saddle => 1
  | death => 2

@[simp] theorem index_birth : birth.index = 0 := (rfl)

@[simp] theorem index_saddle : saddle.index = 1 := (rfl)

@[simp] theorem index_death : death.index = 2 := (rfl)

/-- Morse indices of events on a surface are at most `2`. -/
theorem index_le_two (e : MorseEvent) : e.index ≤ 2 := by
  cases e <;> simp

/-- An event is determined by its Morse index. -/
theorem index_injective : Function.Injective index := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> simp_all

@[simp] theorem index_inj {e₁ e₂ : MorseEvent} : e₁.index = e₂.index ↔ e₁ = e₂ :=
  index_injective.eq_iff

end MorseEvent

namespace KnotTheory

open MorseEvent

/-- The **Morse Euler count** `#births − #saddles + #deaths` of the word of Morse events of a
movie, read in increasing time: the sum of `(−1) ^ index` over the events. -/
def morseEulerCount (w : List MorseEvent) : ℤ :=
  (w.map fun e ↦ (-1 : ℤ) ^ e.index).sum

@[simp] theorem morseEulerCount_nil : morseEulerCount [] = 0 := (rfl)

@[simp] theorem morseEulerCount_cons (e : MorseEvent) (w : List MorseEvent) :
    morseEulerCount (e :: w) = (-1) ^ e.index + morseEulerCount w := by
  simp [morseEulerCount]

/-- The Morse Euler count is additive under concatenation of movies. -/
@[simp] theorem morseEulerCount_append (w₁ w₂ : List MorseEvent) :
    morseEulerCount (w₁ ++ w₂) = morseEulerCount w₁ + morseEulerCount w₂ := by
  simp [morseEulerCount]

/-- The Morse Euler count is the number of births, minus the number of saddles, plus the number
of deaths. -/
theorem morseEulerCount_eq_count (w : List MorseEvent) :
    morseEulerCount w = w.count birth - w.count saddle + w.count death := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [morseEulerCount_cons, ih]
    cases e <;> simp <;> omega

/-- Two consecutive events of adjacent Morse indices, such as a birth followed by a saddle or a
saddle followed by a death, contribute nothing to the Morse Euler count. -/
theorem morseEulerCount_pair_eq_zero {e₁ e₂ : MorseEvent}
    (h : e₂.index = e₁.index + 1 ∨ e₁.index = e₂.index + 1) :
    morseEulerCount [e₁, e₂] = 0 := by
  cases e₁ <;> cases e₂ <;> simp_all

/-- Deleting two consecutive events of adjacent Morse indices, as in the cancellation of a birth
against a saddle or of a saddle against a death, does not change the Morse Euler count. -/
theorem morseEulerCount_append_cons_cons (w₁ w₂ : List MorseEvent) {e₁ e₂ : MorseEvent}
    (h : e₂.index = e₁.index + 1 ∨ e₁.index = e₂.index + 1) :
    morseEulerCount (w₁ ++ e₁ :: e₂ :: w₂) = morseEulerCount (w₁ ++ w₂) := by
  have h₀ := morseEulerCount_pair_eq_zero h
  simp only [morseEulerCount_append, morseEulerCount_cons, morseEulerCount_nil] at h₀ ⊢
  omega

/-- The Morse Euler count has the parity of the number of events. -/
theorem morseEulerCount_emod_two (w : List MorseEvent) :
    morseEulerCount w % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [morseEulerCount_cons, List.length_cons]
    rcases neg_one_pow_eq_or ℤ e.index with h | h <;> omega

end KnotTheory

end TauCeti

/-- Reordering the events of a movie, for instance by interchanging consecutive events with
disjoint supports, does not change its Morse Euler count. -/
theorem List.Perm.morseEulerCount_eq {w₁ w₂ : List TauCeti.MorseEvent} (h : w₁.Perm w₂) :
    TauCeti.KnotTheory.morseEulerCount w₁ = TauCeti.KnotTheory.morseEulerCount w₂ :=
  (h.map _).sum_eq

namespace TauCeti.KnotTheory

open MorseEvent

/-! ### The standard movies

The sphere is a birth followed by a death; the torus a birth, a saddle splitting the circle, a
saddle merging the two circles and a death; the projective plane a birth, a saddle along a
half-twisted band and a death; the pair of pants, from one circle to two, a single saddle. -/

example : morseEulerCount [birth, death] = 2 := by simp

example : morseEulerCount [birth, saddle, saddle, death] = 0 := by simp

example : morseEulerCount [birth, saddle, death] = 1 := by simp

example : morseEulerCount [saddle] = -1 := by simp

end TauCeti.KnotTheory
