/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Enumerative.Records
import TauCeti.Combinatorics.Enumerative.FundamentalBijection
import TauCeti.Combinatorics.Enumerative.LehmerCode
import TauCeti.Combinatorics.Enumerative.Stirling.Cycles

/-!
# Permutations counted by their number of records

The unsigned Stirling number of the first kind `Nat.stirlingFirst n k` counts the permutations of
`Fin n` with `k` cycles. The fundamental bijection turns cycles into left-to-right maxima, so it
also counts the permutations with `k` left-to-right maxima, and, by reversing the order of the
letters, those with `k` left-to-right minima. The left-to-right maxima of a permutation correspond
to the zeros of its inversion table, and every sequence `a` of natural numbers with `a i < n - i` is
the inversion table of exactly one permutation, so the number of these sequences with `k` zeros is
again `Nat.stirlingFirst n k`.

## Main results

* `Nat.card_filter_card_ltrMaxima_eq_stirlingFirst`,
  `Nat.card_filter_card_ltrMinima_eq_stirlingFirst`: the number of permutations of `Fin n` with `k`
  left-to-right maxima, and with `k` left-to-right minima.
* `Nat.card_filter_card_eq_zero_eq_stirlingFirst`: the number of sequences `a` with `a i < n - i`
  for every `i : Fin n` and exactly `k` zeros.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Proposition 1.3.10 and
  Corollary 1.3.11.
* The statements follow `EnumerativeCombinatorics.card_ltrMaxima_eq_stirlingFirst`, whose proof is
  also adapted here, and `EnumerativeCombinatorics.card_filter_card_eq_zero_eq_stirlingFirst` in
  `EnumerativeCombinatorics/Permutation/StirlingFirst.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant, Apache-2.0.
-/

public section

open Equiv Finset TauCeti

namespace Nat

/-- **Permutations by number of left-to-right maxima** (Stanley, EC1, Corollary 1.3.11): the
permutations of `Fin n` with exactly `k` left-to-right maxima number `Nat.stirlingFirst n k`. -/
@[simp]
theorem card_filter_card_ltrMaxima_eq_stirlingFirst (n k : ℕ) :
    #{σ : Perm (Fin n) | #(ltrMaxima σ) = k} = stirlingFirst n k := by
  have h := card_orbitCount_eq_stirlingFirst (α := Fin n) k
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin] at h
  rw [← h]
  exact (card_equiv (Perm.fundamentalBijection n) fun σ ↦ by simp).symm

/-- **Permutations by number of left-to-right minima**: the permutations of `Fin n` with exactly
`k` left-to-right minima number `Nat.stirlingFirst n k`. -/
@[simp]
theorem card_filter_card_ltrMinima_eq_stirlingFirst (n k : ℕ) :
    #{σ : Perm (Fin n) | #(ltrMinima σ) = k} = stirlingFirst n k := by
  rw [← card_filter_card_ltrMaxima_eq_stirlingFirst]
  refine card_equiv (Equiv.mulLeft Fin.revPerm) fun σ ↦ ?_
  have hrev : ⇑(Fin.revPerm : Perm (Fin n)) = Fin.rev := funext Fin.revPerm_apply
  simp [hrev, Fin.rev_strictAnti.ltrMaxima_comp]

/-- **Sequences by number of zeros** (Stanley, EC1, Proposition 1.3.10): the sequences `a` of
natural numbers with `a i < n - i` for every `i : Fin n`, exactly `k` of whose entries are `0`,
number `Nat.stirlingFirst n k`. -/
@[simp]
theorem card_filter_card_eq_zero_eq_stirlingFirst (n k : ℕ) :
    #{a : (i : Fin n) → Fin (n - i) | #{i | (a i : ℕ) = 0} = k} = stirlingFirst n k := by
  rw [← card_filter_card_ltrMaxima_eq_stirlingFirst]
  exact (card_equiv Perm.inversionTableEquiv fun σ ↦ by
    simp only [mem_filter_univ, Perm.val_inversionTableEquiv_apply,
      Perm.card_filter_inversionTable_eq_zero]).symm

end Nat
