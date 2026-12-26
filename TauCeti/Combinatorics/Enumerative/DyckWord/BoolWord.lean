/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
import TauCeti.Combinatorics.Enumerative.DyckWord
import TauCeti.Data.List.AppendCons

/-!
# Dyck words as words in `true` and `false`, and their peaks

Writing `true` for an up step and `false` for a down step, a Dyck word is a list of booleans
(`DyckWord.boolWord`). It has as many `true` as `false`
(`DyckWord.count_true_boolWord_eq_count_false`), and each of its prefixes has at least as many
`true` as `false` (`DyckWord.count_false_le_count_true_of_prefix`). Conversely, every list with
these two properties comes from a Dyck word (`DyckWord.exists_boolWord_eq`).

Every nonempty Dyck word has a peak, an up step followed immediately by a down step, and removing a
peak leaves a Dyck word (`DyckWord.exists_boolWord_eq_append_true_false`). This allows induction
on the semilength, removing one innermost pair of parentheses at a time.

## Main definitions

* `DyckWord.boolWord`: the list of booleans of a Dyck word.

## Main results

* `DyckWord.boolWord_injective`: a Dyck word is determined by its list of booleans.
* `DyckWord.count_true_boolWord_eq_count_false` and
  `DyckWord.count_false_le_count_true_of_prefix`: the list of a Dyck word has as many `true` as
  `false`, and each of its prefixes has at least as many `true` as `false`.
* `DyckWord.exists_boolWord_eq`: every list with these two properties comes from a Dyck word.
* `DyckWord.exists_boolWord_eq_append_true_false`: a nonempty Dyck word is obtained from a shorter
  one by inserting a peak.
-/

public section

namespace DyckWord

/-- The list of booleans of a Dyck word, with `true` for each up step and `false` for each down
step. -/
def boolWord (p : DyckWord) : List Bool := p.toList.map fun s ↦ decide (s = DyckStep.U)

/-- The definition of `DyckWord.boolWord`. -/
theorem boolWord_def (p : DyckWord) :
    p.boolWord = p.toList.map fun s ↦ decide (s = DyckStep.U) := (rfl)

@[simp]
theorem boolWord_zero : boolWord 0 = [] := by
  rw [boolWord_def, toList_eq_nil.2 rfl, List.map_nil]

@[simp]
theorem boolWord_add (p q : DyckWord) : (p + q).boolWord = p.boolWord ++ q.boolWord := by
  simp only [boolWord_def, toList_add, List.map_append]

@[simp]
theorem boolWord_nest (p : DyckWord) : p.nest.boolWord = true :: (p.boolWord ++ [false]) := by
  simp [boolWord_def, toList_nest]

private theorem decide_eq_U_injective :
    Function.Injective fun s : DyckStep ↦ decide (s = DyckStep.U) := fun s t h ↦ by
  cases s <;> cases t <;> simp_all

/-- A Dyck word is determined by its list of booleans. -/
theorem boolWord_injective : Function.Injective boolWord := fun p p' h ↦ by
  rw [boolWord_def, boolWord_def] at h
  exact DyckWord.ext (List.map_injective_iff.2 decide_eq_U_injective h)

/-- The list of booleans of a Dyck word has twice its semilength as length. -/
@[simp]
theorem length_boolWord (p : DyckWord) : p.boolWord.length = 2 * p.semilength := by
  rw [boolWord_def, List.length_map, p.two_mul_semilength_eq_length]

private theorem count_map_eq_U (l : List DyckStep) :
    (l.map (fun s ↦ decide (s = DyckStep.U))).count true = l.count .U ∧
      (l.map (fun s ↦ decide (s = DyckStep.U))).count false = l.count .D :=
  ⟨by simpa using List.count_map_of_injective l _ decide_eq_U_injective .U,
    by simpa using List.count_map_of_injective l _ decide_eq_U_injective .D⟩

/-- A Dyck word has as many letters `true` as letters `false`. -/
theorem count_true_boolWord_eq_count_false (p : DyckWord) :
    p.boolWord.count true = p.boolWord.count false := by
  rw [boolWord_def, (count_map_eq_U _).1, (count_map_eq_U _).2, p.count_U_eq_count_D]

/-- Each prefix of a Dyck word has at least as many letters `true` as letters `false`. -/
theorem count_false_le_count_true_of_prefix (p : DyckWord) {l : List Bool}
    (h : l <+: p.boolWord) : l.count false ≤ l.count true := by
  rw [List.prefix_iff_eq_take.1 h, boolWord_def, ← List.map_take, (count_map_eq_U _).1,
    (count_map_eq_U _).2]
  exact p.count_D_le_count_U _

/-- A list with as many `true` as `false`, each of whose prefixes has at least as many `true` as
`false`, comes from a Dyck word. -/
theorem exists_boolWord_eq {l : List Bool} (h : l.count true = l.count false)
    (hl : ∀ r, r <+: l → r.count false ≤ r.count true) : ∃ p : DyckWord, p.boolWord = l := by
  let f : Bool → DyckStep := fun b ↦ if b then .U else .D
  have hf : Function.LeftInverse (fun s ↦ decide (s = DyckStep.U)) f := fun b ↦ by
    cases b <;> rfl
  have hc (l : List Bool) : (l.map f).count .U = l.count true ∧
      (l.map f).count .D = l.count false :=
    ⟨List.count_map_of_injective l f hf.injective true,
      List.count_map_of_injective l f hf.injective false⟩
  refine ⟨⟨l.map f, by rw [(hc l).1, (hc l).2, h], fun i ↦ ?_⟩,
    (boolWord_def _).trans (hf.list_map l)⟩
  rw [← List.map_take, (hc _).1, (hc _).2]
  exact hl _ (List.take_prefix i l)

/-- **A nonempty Dyck word has a peak**, and removing it leaves a Dyck word. -/
theorem exists_boolWord_eq_append_true_false {p : DyckWord} (hp : p ≠ 0) :
    ∃ (q : DyckWord) (a c : List Bool),
      p.boolWord = a ++ true :: false :: c ∧ q.boolWord = a ++ c := by
  obtain ⟨a, c, h⟩ : ∃ a c, p.boolWord = a ++ true :: false :: c := by
    rw [boolWord_def, ← p.cons_tail_dropLast_concat hp, List.map_append, List.map_cons,
      List.cons_append]
    simp only [decide_true]
    exact List.exists_cons_eq_append_cons_cons_of_mem (fun x _ ↦ by cases x <;> simp) (by simp)
  have hc := p.count_true_boolWord_eq_count_false
  have hpre {l : List Bool} := p.count_false_le_count_true_of_prefix (l := l)
  rw [h] at hc hpre
  obtain ⟨q, hq⟩ := exists_boolWord_eq (l := a ++ c) (by simp at hc ⊢; omega) fun r hr ↦ by
    rcases List.prefix_or_prefix_of_prefix hr (List.prefix_append a c) with hr' | ⟨r, rfl⟩
    · exact hpre (hr'.trans (List.prefix_append _ _))
    · have := hpre (l := a ++ true :: false :: r) (by simpa using hr)
      simp at this ⊢
      omega
  exact ⟨q, a, c, h, hq⟩

end DyckWord
