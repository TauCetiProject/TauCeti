/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Data.Fintype.Fin

/-!
# Coordinate derivatives depend only on the multi-index of the word

A word `r : Fin k → Fin n` of indices has a multi-index `TauCeti.wordMultiIndex r : Fin n → ℕ`,
counting the occurrences of each index; it has order `k`
(`TauCeti.wordMultiIndex_mem_piAntidiag`). The word is a permutation of the ordered word
`TauCeti.multiIndexWord (TauCeti.wordMultiIndex r)` (`TauCeti.ofFn_perm_ofFn_multiIndexWord`), so
at a point where a function is `C^k`, its coordinate derivative along `r` is the partial
derivative `∂^γ` for the multi-index `γ` of `r`
(`TauCeti.coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord`).
-/

public section

open scoped Finset

namespace TauCeti

variable {n k : ℕ}

/-- The multi-index of a word `r` of indices: the number of occurrences of each index in `r`. -/
def wordMultiIndex (r : Fin k → Fin n) (i : Fin n) : ℕ := #{j | r j = i}

/-- The multi-index of a word of length `k` has order `k`. -/
theorem wordMultiIndex_mem_piAntidiag (r : Fin k → Fin n) :
    wordMultiIndex r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k := by
  have h := Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
  have hsum : ∑ i, wordMultiIndex r i = k := by
    simpa only [wordMultiIndex, Finset.card_univ, Fintype.card_fin] using h.symm
  exact Finset.mem_piAntidiag.2 ⟨hsum, by simp⟩

/-- A word is a permutation of the ordered word `TauCeti.multiIndexWord` of its multi-index. -/
theorem ofFn_perm_ofFn_multiIndexWord (r : Fin k → Fin n) :
    (List.ofFn r).Perm (List.ofFn (multiIndexWord (wordMultiIndex r))) := by
  refine List.perm_iff_count.2 fun i ↦ ?_
  rw [List.count_ofFn, List.count_ofFn, card_filter_multiIndexWord_eq, wordMultiIndex]

/-- At a point where `f` is `C^k`, a coordinate derivative along a word of length `k` depends only
on the multi-index of the word. -/
theorem coordinateDeriv_ofFn_eq_coordinateDeriv_multiIndexWord {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {f : CoordinateSpace n → A} {x : CoordinateSpace n}
    (hf : ContDiffAt ℝ k f x) (r : Fin k → Fin n) :
    coordinateDeriv (List.ofFn r) f x =
      coordinateDeriv (List.ofFn (multiIndexWord (wordMultiIndex r))) f x := by
  rw [coordinateDeriv_eq_iteratedFDerivAlong, coordinateDeriv_eq_iteratedFDerivAlong]
  exact ((ofFn_perm_ofFn_multiIndexWord r).map _).iteratedFDerivAlong_eq_of_contDiffAt hf (by simp)

end TauCeti
