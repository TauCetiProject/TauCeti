/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Idempotent elements of linearly ordered monoids

In a linearly ordered monoid with monotone left multiplication, each element `a` satisfies
`1 ≤ a` or `a ≤ 1`, so the powers of `a` form a monotone or an antitone sequence. Hence for
`1 < n` the equation `a ^ n = a` already forces `a * a = a`.

## Main statements

* `TauCeti.isIdempotentElem_iff_pow_eq`: for `1 < n`, `a` is idempotent if and only if
  `a ^ n = a`.

## References

* F.-V. Kuhlmann, *A classification of Artin-Schreier defect extensions and a characterization
  of defectless fields*, Illinois J. Math. 54 (2010), 397-448; arXiv:1003.5639v1, Lemma 2.14
  (the first statement, for the cuts of an ordered abelian group).
-/

public section

namespace TauCeti

variable {M : Type*} [Monoid M] [LinearOrder M] [MulLeftMono M] {a : M} {n : ℕ}

/-- In a linearly ordered monoid with monotone left multiplication, an element `a` is idempotent
if and only if `a ^ n = a`, for each `n` with `1 < n`. -/
theorem isIdempotentElem_iff_pow_eq (hn : 1 < n) : IsIdempotentElem a ↔ a ^ n = a := by
  refine ⟨fun h ↦ h.pow_eq (by omega), fun h ↦ ?_⟩
  have h2 : 2 ≤ n := by omega
  rw [isIdempotentElem_iff, ← pow_two]
  rcases le_total 1 a with ha | ha
  · exact le_antisymm ((pow_le_pow_right ha h2).trans_eq h) (le_self_pow ha (by omega))
  · refine le_antisymm ?_ (h.symm.le.trans (pow_le_pow_right_of_le_one ha h2))
    simpa only [pow_one] using pow_le_pow_right_of_le_one ha (by omega : 1 ≤ 2)

end TauCeti
