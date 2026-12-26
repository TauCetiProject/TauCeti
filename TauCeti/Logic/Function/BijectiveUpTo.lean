/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

/-!
# Bounded bijectivity of graded families of maps

For a graded family of maps `f n : A n → B n`, `TauCeti.BijectiveUpTo f r` records the first `r`
conditions in the sequence `f 0` injective, `f 0` surjective, `f 1` injective, `f 1` surjective,
…. This is the induction hypothesis of the bounded-degree four lemma for long exact sequences.

## Main definitions

* `TauCeti.BijectiveUpTo`: the first `r` injectivity/surjectivity conditions on `f`.

## Main results

* `TauCeti.forall_bijective_iff_forall_bijectiveUpTo`: `∀ n, Bijective (f n)` is equivalent to
  `∀ r, BijectiveUpTo f r`.
* `TauCeti.bijectiveUpTo_iff_of_comm`: `BijectiveUpTo` is invariant under bijections of the
  sources and targets commuting with the maps.

## Provenance

Adapted from `New.Variety.BijectiveUpTo` and `New.Variety.allBijective_iff_forall_bijectiveUpTo`
(and `TauCeti.bijectiveUpTo_iff_of_comm` from `New.Variety.BijectiveUpTo.congr`)
in `grh/src/Lib/General/Algebra/LongExactSequences.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from bundled `AddCommGrpCat` morphisms to
arbitrary graded families of functions.
-/

public section

open Function

namespace TauCeti

variable {A B : ℕ → Type*}

/-- For a graded family of maps `f n : A n → B n`, the first `r` of the conditions:
`f 0` injective, `f 0` surjective, `f 1` injective, `f 1` surjective, and so on. -/
def BijectiveUpTo (f : ∀ n : ℕ, A n → B n) (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

/-- Unfolding lemma for `BijectiveUpTo`, usable both to construct and to eliminate it. -/
theorem bijectiveUpTo_def {f : ∀ n : ℕ, A n → B n} {r : ℕ} :
    BijectiveUpTo f r ↔
      ∀ n : ℕ, (2 * n < r → Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n)) :=
  Iff.rfl

/-- `BijectiveUpTo f 0` holds vacuously for every graded family `f`. -/
@[simp]
theorem bijectiveUpTo_zero (f : ∀ n : ℕ, A n → B n) : BijectiveUpTo f 0 :=
  fun _ ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- If `BijectiveUpTo f r` holds and `2 * n < r`, then `f n` is injective. -/
theorem BijectiveUpTo.injective {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n < r) : Injective (f n) :=
  (h n).1 hn

/-- If `BijectiveUpTo f r` holds and `2 * n + 1 < r`, then `f n` is surjective. -/
theorem BijectiveUpTo.surjective {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) :=
  (h n).2 hn

/-- If `BijectiveUpTo f r` holds and `2 * n + 1 < r`, then `f n` is bijective. -/
theorem BijectiveUpTo.bijective {f : ∀ n : ℕ, A n → B n} {r n : ℕ}
    (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Bijective (f n) :=
  ⟨h.injective (Nat.lt_of_succ_lt hn), h.surjective hn⟩

/-- `BijectiveUpTo f` is antitone in the bound `r`. -/
theorem BijectiveUpTo.mono {f : ∀ n : ℕ, A n → B n} {r s : ℕ}
    (h : BijectiveUpTo f r) (hsr : s ≤ r) : BijectiveUpTo f s :=
  fun _ ↦ ⟨fun hn ↦ h.injective (Nat.lt_of_lt_of_le hn hsr),
    fun hn ↦ h.surjective (Nat.lt_of_lt_of_le hn hsr)⟩

/-- Every map `f n` is bijective if and only if `BijectiveUpTo f r` holds for all `r : ℕ`. -/
theorem forall_bijective_iff_forall_bijectiveUpTo {f : ∀ n : ℕ, A n → B n} :
    (∀ n, Bijective (f n)) ↔ ∀ r : ℕ, BijectiveUpTo f r :=
  ⟨fun h _ n ↦ ⟨fun _ ↦ (h n).injective, fun _ ↦ (h n).surjective⟩,
    fun h n ↦ ⟨(h (2 * n + 2)).injective (by omega), (h (2 * n + 2)).surjective (by omega)⟩⟩

/-- `BijectiveUpTo` is invariant under bijections `u` of the sources and `v` of the targets that
commute with the maps: if `v n ∘ f n = f' n ∘ u n` for all `n`, then `f` and `f'` satisfy the same
conditions. -/
theorem bijectiveUpTo_iff_of_comm {A' B' : ℕ → Type*} {f : ∀ n : ℕ, A n → B n}
    {f' : ∀ n : ℕ, A' n → B' n} (u : ∀ n, A n → A' n) (v : ∀ n, B n → B' n)
    (hu : ∀ n, Bijective (u n)) (hv : ∀ n, Bijective (v n))
    (h : ∀ n x, v n (f n x) = f' n (u n x)) {r : ℕ} :
    BijectiveUpTo f r ↔ BijectiveUpTo f' r := by
  have key (n : ℕ) : v n ∘ f n = f' n ∘ u n := funext (h n)
  have hi (n : ℕ) : Injective (f n) ↔ Injective (f' n) := by
    rw [← (hv n).injective.of_comp_iff, key, Injective.of_comp_iff' _ (hu n)]
  have hs (n : ℕ) : Surjective (f n) ↔ Surjective (f' n) := by
    rw [← Surjective.of_comp_iff' (hv n), key, Surjective.of_comp_iff _ (hu n).surjective]
  simp only [bijectiveUpTo_def, hi, hs]

end TauCeti
