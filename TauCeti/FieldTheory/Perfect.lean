/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect

/-!
# Imperfect fields

A field `k` of exponential characteristic `p` that is not perfect has prime characteristic `p`
and an element that is not a `p`-th power: otherwise its Frobenius map would be surjective, making
`k` perfect by Mathlib's `PerfectRing.toPerfectField`.

* `TauCeti.prime_and_exists_forall_pow_ne_of_not_perfectField`: `p` is prime and some `t : k` is
  not a `p`-th power.
-/

public section

namespace TauCeti

/-- An imperfect field `k` of exponential characteristic `p` has prime characteristic `p` and an
element `t` that is not a `p`-th power. -/
theorem prime_and_exists_forall_pow_ne_of_not_perfectField {k : Type*} [Field k] (p : ℕ)
    [ExpChar k p] (hk : ¬PerfectField k) : p.Prime ∧ ∃ t : k, ∀ b : k, b ^ p ≠ t := by
  -- Since `k` is not perfect, its Frobenius map is not surjective.
  obtain ⟨t, ht⟩ : ∃ t : k, ∀ b : k, b ^ p ≠ t := by
    by_contra! h
    have : PerfectRing k p := .ofSurjective k p fun t ↦ by simpa [frobenius_def] using h t
    exact hk (PerfectRing.toPerfectField k p)
  -- The exponential characteristic is then not `1`, so it is prime.
  exact ⟨(expChar_is_prime_or_one k p).resolve_right fun h ↦ ht t (by simp [h]), t, ht⟩

end TauCeti
