/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Descent sets of words and the comajor index

A *descent* of a word `u : Fin n → L` is a position `i`, counted from `0`, at which the next letter
is smaller, `u (i + 1) < u i`. The descents form the **descent set** `TauCeti.descentSet u`, a
subset of `{0, …, n - 2}`.

For a set `D` of positions in a word of length `n`, the **comajor index** is
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)` (`TauCeti.comaj`); the comajor index of a word is that of its
descent set. With positions counted from `1`, it is the sum of `n - s` over the positions `s`.

## Main definitions

* `TauCeti.descentSet u`: the positions `i` of a word `u : Fin n → L` with `u (i + 1) < u i`.
* `TauCeti.comaj D n`: the comajor index `∑_(i ∈ D) (n - 1 - i)` of a set `D` of positions in a
  word of length `n`.

## Main results

* `TauCeti.mem_descentSet`, `TauCeti.mem_descentSet_iff_lt`: membership in the descent set.
* `TauCeti.lt_of_mem_descentSet`: a descent `i` satisfies `i + 1 < n`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.4.
-/

public section

namespace TauCeti

variable {L : Type*} [LT L] [DecidableLT L]

/-- The **descent set** of a word `u : Fin n → L`: the positions `i`, counted from `0`, at which
the next letter is smaller, `u (i + 1) < u i`. -/
def descentSet {n : ℕ} (u : Fin n → L) : Finset ℕ :=
  {i ∈ Finset.range n | ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩}

/-- A position `i` is a descent of `u` exactly when `i + 1 < n` and `u (i + 1) < u i`. -/
@[simp]
theorem mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} :
    i ∈ descentSet u ↔ ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩ := by
  rw [descentSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun ⟨h, _⟩ => by omega

/-- A descent `i` of a word of length `n` satisfies `i + 1 < n`. -/
theorem lt_of_mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} (hi : i ∈ descentSet u) :
    i + 1 < n :=
  (mem_descentSet.mp hi).1

/-- A position `i` of a word `u` is a descent exactly when `u j < u i` for the next position
`j = i + 1`. -/
theorem mem_descentSet_iff_lt {n : ℕ} {u : Fin n → L} {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ descentSet u ↔ u j < u i := by
  have hj : (⟨i + 1, hij ▸ j.isLt⟩ : Fin n) = j := Fin.ext hij.symm
  rw [mem_descentSet]
  exact ⟨fun ⟨_, h⟩ => by rwa [hj, Fin.eta] at h, fun h => ⟨hij ▸ j.isLt, by rwa [hj, Fin.eta]⟩⟩

/-- The **comajor index** of a set `D` of positions, counted from `0`, in a word of length `n`:
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)`. The comajor index of a word `u` is `comaj (descentSet u) n`. -/
def comaj (D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ D, (n - 1 - i)

/-- The comajor index of `D` in a word of length `n` is `∑_(i ∈ D) (n - 1 - i)`. -/
theorem comaj_def (D : Finset ℕ) (n : ℕ) : comaj D n = ∑ i ∈ D, (n - 1 - i) := by
  rfl

end TauCeti
