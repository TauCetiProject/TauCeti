/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Words.Lyndon.CFLFactorization

/-!
# Counting Lyndon multisets containing prescribed factors

Fix a multiset of Lyndon words of total length `m` over a linearly ordered alphabet.
For `m ≤ n`, `TauCeti.LyndonMultiset.card_subtype_val_le_eq_pow` counts the multisets of total
length `n` containing all the prescribed factors with their multiplicities. Removing
them leaves an arbitrary Lyndon multiset of total length `n - m`. By
`TauCeti.LyndonMultiset.concatenate_bijective`, there are as many such remainders as
words of length `n - m`.

For `m ≤ n`, `TauCeti.LyndonMultiset.card_replicate_letterFactor_le_eq_pow` counts the multisets
of total length `n` containing at least `m` copies of the one-letter factor `[a]`.
The Gessel–Reutenauer correspondence of `TauCeti.exists_equiv_lyndonMultiset` in
`TauCeti.Combinatorics.Words.Lyndon.GesselReutenauer` matches factor lengths with
cycle lengths of the standardization, so one-letter factors represent fixed points.
For a finite nonempty alphabet, each count with `1 ≤ m ≤ n` contributes one term to
the sum over letters and multiplicities used to compute the expected number of fixed
points of a riffle shuffle.

## References

* I. M. Gessel and C. Reutenauer, *Counting permutations with given cycle structure and
  descent set*, J. Combin. Theory Ser. A 64 (1993), 189–215, for the original correspondence.
* J. Fulman, *The combinatorics of biased riffle shuffles*, §3, arXiv:math/9712240v1,
  for the correspondence in terms of words and the fixed-point expectation (Corollary 2
  and Remark 1).
-/

public section

namespace TauCeti.LyndonMultiset

variable {α : Type*} [LinearOrder α]

/-- For `m ≤ n`, the number of Lyndon multisets of total length `n` containing a given
submultiset `r` of total length `m` is `|α| ^ (n - m)`. For an infinite alphabet,
`Nat.card` gives zero when `m < n` and one when `m = n`. -/
theorem card_subtype_val_le_eq_pow {n m : ℕ} (r : LyndonMultiset α m) (hm : m ≤ n) :
    Nat.card {s : LyndonMultiset α n // r.val ≤ s.val} = Nat.card α ^ (n - m) := by
  have hlen (t : Multiset _) :
      ((r.val + t).map Sigma.fst).sum = m + (t.map Sigma.fst).sum := by
    rw [Multiset.map_add, Multiset.sum_add, r.property]
  calc
    _ = Nat.card (LyndonMultiset α (n - m)) := by
      symm
      refine Nat.card_eq_of_bijective (fun s ↦
        ⟨⟨r.val + s.val, by rw [hlen, s.property, Nat.add_sub_of_le hm]⟩,
          Multiset.le_add_right _ _⟩) ⟨?_, ?_⟩
      · intro s t h
        apply Subtype.ext
        simpa only [Subtype.mk.injEq, Multiset.add_right_inj] using h
      · rintro ⟨s, hs⟩
        obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hs
        refine ⟨⟨t, Nat.eq_sub_of_add_eq' ?_⟩, Subtype.ext (Subtype.ext ht.symm)⟩
        rw [← hlen, ← ht, s.property]
    _ = Nat.card (Fin (n - m) → α) := Nat.card_eq_of_bijective _ concatenate_bijective
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

/-- For `m ≤ n`, the number of Lyndon multisets of total length `n` with at least `m` copies
of the one-letter factor `[a]` is `|α| ^ (n - m)`. For an infinite alphabet, `Nat.card` gives
zero when `m < n` and one when `m = n`. -/
theorem card_replicate_letterFactor_le_eq_pow {n m : ℕ} (a : α) (hm : m ≤ n) :
    Nat.card {s : LyndonMultiset α n // Multiset.replicate m (letterFactor a) ≤ s.val} =
      Nat.card α ^ (n - m) :=
  card_subtype_val_le_eq_pow ⟨Multiset.replicate m (letterFactor a), by simp⟩ hm

end TauCeti.LyndonMultiset
