/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.OrderDual
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Descent sets of words, the major index and the comajor index

A *descent* of a word `u : Fin n → L` is a position `i`, counted from `0`, at which the next letter
is smaller, `u (i + 1) < u i`. The descents form the **descent set** `TauCeti.descentSet u`, a
subset of `{0, …, n - 2}`.

For a set `D` of positions, the **major index** is `maj(D) = ∑_(i ∈ D) (i + 1)` (`TauCeti.maj`),
and for positions in a word of length `n` the **comajor index** is
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)` (`TauCeti.comaj`); the major and comajor indices of a word are
those of its descent set. With positions counted from `1`, they are the sums of `s` and of `n - s`
over the positions `s`. Reading a word backwards, with the order of the letters reversed, exchanges
the two (`TauCeti.comaj_descentSet_toDual_comp_rev`).

## Main definitions

* `TauCeti.descentSet u`: the positions `i` of a word `u : Fin n → L` with `u (i + 1) < u i`.
* `TauCeti.maj D`: the major index `∑_(i ∈ D) (i + 1)` of a set `D` of positions.
* `TauCeti.comaj D n`: the comajor index `∑_(i ∈ D) (n - 1 - i)` of a set `D` of positions in a
  word of length `n`.

## Main results

* `TauCeti.mem_descentSet`, `TauCeti.mem_descentSet_iff_lt`,
  `TauCeti.mem_descentSet_iff_succ_lt`: membership in the descent set.
* `TauCeti.descentSet_comp_cast`: reindexing along an equality of lengths preserves the descent set.
* `StrictMono.descentSet_comp`: relabelling the letters along a strictly monotone map preserves the
  descent set.
* `TauCeti.lt_of_mem_descentSet`: a descent `i` satisfies `i + 1 < n`.
* `TauCeti.maj_add_comaj`: `maj(D) + comaj(D) = n |D|` for positions below `n`.
* `TauCeti.maj_add_maj_sdiff`, `Finset.comaj_add_comaj_sdiff`: the major indices, and the comajor
  indices, of complementary subsets of `{0, …, n - 2}` add up to `n (n - 1) / 2`. The statement for
  the comajor indices allows further positions, since they contribute `0`.
* `TauCeti.mem_descentSet_toDual_comp_rev`: reading a word backwards, with the order of the
  letters reversed, sends the descent `j` to the descent `n - 2 - j`.
* `TauCeti.comaj_descentSet_toDual_comp_rev`: the comajor index of the word read backwards, with
  the order of the letters reversed, is the major index of the word.
* `TauCeti.descentSet_toDual_comp`: reversing the order of the letters of an injective word
  replaces its descent set by the complementary set of positions.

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

/-- The descents of a word `u` of length `k + 1` are the steps from `i.castSucc` to `i.succ` at
which `u` decreases. -/
theorem mem_descentSet_iff_succ_lt {k : ℕ} {u : Fin (k + 1) → L} {i : Fin k} :
    (i : ℕ) ∈ descentSet u ↔ u i.succ < u i.castSucc :=
  mem_descentSet_iff_lt (i := i.castSucc) (j := i.succ) (by simp)

/-- Reindexing a word along an equality of lengths does not change its descent set. -/
@[simp]
theorem descentSet_comp_cast {m n : ℕ} (h : m = n) (u : Fin n → L) :
    descentSet (u ∘ Fin.cast h) = descentSet u := by
  subst h
  rfl

/-- Relabelling the letters along a strictly monotone map `f` preserves the descent set of a
word. -/
theorem _root_.StrictMono.descentSet_comp {L L' : Type*} [LinearOrder L] [Preorder L']
    [DecidableLT L'] {n : ℕ} {f : L → L'} (hf : StrictMono f) (u : Fin n → L) :
    descentSet (f ∘ u) = descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, hf.lt_iff_lt]

/-- The **major index** of a set `D` of positions, counted from `0`: `maj(D) = ∑_(i ∈ D) (i + 1)`.
The major index of a word `u` is `maj (descentSet u)`. -/
def maj (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, (i + 1)

/-- The major index of `D` is `∑_(i ∈ D) (i + 1)`. -/
theorem maj_def (D : Finset ℕ) : maj D = ∑ i ∈ D, (i + 1) := by
  rfl

/-- The **comajor index** of a set `D` of positions, counted from `0`, in a word of length `n`:
`comaj(D) = ∑_(i ∈ D) (n - 1 - i)`. The comajor index of a word `u` is `comaj (descentSet u) n`. -/
def comaj (D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ D, (n - 1 - i)

/-- The comajor index of `D` in a word of length `n` is `∑_(i ∈ D) (n - 1 - i)`. -/
theorem comaj_def (D : Finset ℕ) (n : ℕ) : comaj D n = ∑ i ∈ D, (n - 1 - i) := by
  rfl

/-- The major and comajor indices of a set `D` of positions in a word of length `n` add up to
`n |D|`. -/
theorem maj_add_comaj {D : Finset ℕ} {n : ℕ} (hD : ∀ i ∈ D, i < n) :
    maj D + comaj D n = n * D.card := by
  rw [maj_def, comaj_def, ← Finset.sum_add_distrib, mul_comm]
  exact Finset.sum_const_nat fun i hi => by have := hD i hi; omega

/-- **The major indices of complementary sets of positions** in `{0, …, n - 2}` add up to
`n (n - 1) / 2`. -/
theorem maj_add_maj_sdiff {D : Finset ℕ} {n : ℕ} (hD : D ⊆ Finset.range (n - 1)) :
    maj D + maj (Finset.range (n - 1) \ D) = n * (n - 1) / 2 := by
  rw [maj_def, maj_def, add_comm, Finset.sum_sdiff hD, ← Finset.sum_range_id]
  cases n with
  | zero => rfl
  | succ n => rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel]

/-- **The comajor indices of complementary sets of positions**, in a word of length `n`, add up to
`n (n - 1) / 2`: for every finite set `D`, the comajor indices of `D` and of its complement in
`{0, …, n - 2}` do. The elements `i ≥ n - 1` of `D` contribute `n - 1 - i = 0`. -/
theorem _root_.Finset.comaj_add_comaj_sdiff (D : Finset ℕ) (n : ℕ) :
    comaj D n + comaj (Finset.range (n - 1) \ D) n = n * (n - 1) / 2 := by
  rw [comaj_def, comaj_def, ← Finset.sum_union Finset.disjoint_sdiff,
    Finset.union_sdiff_self_eq_union, ← Finset.sum_range_id,
    ← Finset.sum_range_reflect (fun i => i)]
  -- The two sets of positions differ only where the summand `n - 1 - i` vanishes.
  exact Finset.sum_congr_of_eq_on_inter (by grind) (by grind) fun _ _ _ => rfl

/-- **Reading a word backwards, with the order of the letters reversed, mirrors its descents**:
for `i + j + 2 = n`, the position `i` is a descent of the word `u (n - 1), …, u 0`, compared in the
reversed order of the letters, exactly when the position `j` is a descent of `u`. -/
theorem mem_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) {i j : ℕ} (hij : i + j + 2 = n) :
    i ∈ descentSet (OrderDual.toDual ∘ u ∘ Fin.rev) ↔ j ∈ descentSet u := by
  have hi : Fin.rev (⟨i + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨j + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, hi, hj]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

/-- **Reading a word backwards exchanges the major and comajor indices**: the comajor index of the
word `u (n - 1), …, u 0`, compared in the reversed order of the letters, is the major index of
`u`. -/
theorem comaj_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) :
    comaj (descentSet (OrderDual.toDual ∘ u ∘ Fin.rev)) n = maj (descentSet u) := by
  rw [comaj_def, maj_def]
  refine Finset.sum_nbij' (n - 2 - ·) (n - 2 - ·)
    (fun i hi => (mem_descentSet_toDual_comp_rev u ?_).mp hi)
    (fun i hi => (mem_descentSet_toDual_comp_rev u ?_).mpr hi) (fun i hi => ?_) (fun i hi => ?_)
    fun i hi => ?_
  all_goals
    have := lt_of_mem_descentSet hi
    omega

/-- **Reversing the order of the letters of an injective word exchanges its descents and its
ascents**: the descent set of `u`, compared in the reversed order of the letters, is the
complement of the descent set of `u` in the positions `{0, …, n - 2}`. -/
theorem descentSet_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSet (OrderDual.toDual ∘ u) = Finset.range (n - 1) \ descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, Finset.mem_sdiff,
    Finset.mem_range, not_exists, not_lt]
  refine ⟨fun ⟨_, hlt⟩ => ⟨by omega, fun _ => hlt.le⟩, fun ⟨_, hle⟩ => ⟨by omega, ?_⟩⟩
  exact (hle (by omega)).lt_of_ne (hu.ne (Fin.ne_of_val_ne (by simp)))

end TauCeti
