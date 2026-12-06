/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Factorization
import Mathlib.Data.List.TakeDrop

/-!
# Extending Lyndon words by increasing a letter

Take a proper prefix of a Lyndon word and append a letter strictly larger than the
next letter of the word. The resulting word is Lyndon, even when preceded by any
number of copies of the original word. This extension property is used to compare
successive necklaces in concatenation constructions of de Bruijn sequences.

## References

* Joe Sawada, Aaron Williams and Dennis Wong, *Generalizing the classic greedy and
  necklace constructions of de Bruijn sequences and universal cycles*, Electronic
  Journal of Combinatorics 23(1) (2016), #P1.24, Section 4, pp. 12–15.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w : List α} {i : ℕ} {a : α}

/-- Increasing the next letter after a proper prefix of a Lyndon word gives a Lyndon word. -/
theorem IsLyndon.take_append_singleton (hw : w.IsLyndon) (hi : i < w.length)
    (ha : w[i] < a) : (w.take i ++ [a]).IsLyndon := by
  have hlen : (w.take i ++ [a]).length = i + 1 := by simp [Nat.min_eq_left hi.le]
  refine isLyndon_iff.mpr ⟨by simp, fun j hj hjlen ↦ ?_⟩
  have hji : j ≤ i := by omega
  have hjw : j < w.length := hji.trans_lt hi
  have hij : i - j < (w.drop j).length := by simp only [length_drop]; omega
  have ha' : (w.drop j)[i - j] < a := by
    simpa [getElem_drop, Nat.add_sub_of_le hji] using ha
  have hcmp := lt_take_append_singleton_of_le (hw.lt_drop hj hjw).le hij ha'
  have hlen' : ((w.drop j).take (i - j) ++ [a]).length ≤ i := by
    simp only [length_append, length_take, length_singleton]
    omega
  have hlt := take_append_lt_of_lt_of_length_le hcmp hlen' (hlen'.trans hi.le) [a]
  rw [drop_append_of_le_length (by simp only [length_take]; omega), drop_take]
  exact hlt

/-- Any number of copies of a Lyndon word, followed by a proper prefix and a letter
larger than the next letter of the word, form a Lyndon word. -/
theorem IsLyndon.flatten_replicate_append_take_append_singleton (hw : w.IsLyndon)
    (m : ℕ) (hi : i < w.length) (ha : w[i] < a) :
    ((replicate m w).flatten ++ (w.take i ++ [a])).IsLyndon := by
  have hbase := hw.take_append_singleton hi ha
  have hlt := lt_take_append_singleton_of_le (u := w) le_rfl hi ha
  suffices ∀ m : ℕ, ((replicate m w).flatten ++ (w.take i ++ [a])).IsLyndon ∧
      w < (replicate m w).flatten ++ (w.take i ++ [a]) from (this m).1
  intro m
  induction m with
  | zero => simpa using And.intro hbase hlt
  | succ m ih =>
    simpa only [replicate_succ, flatten_cons, append_assoc] using
      And.intro (hw.append ih.1 ih.2) (lt_append_of_ne_nil w ih.1.ne_nil)

/-- Appending a letter larger than the first letter of a Lyndon word gives a Lyndon word. -/
theorem IsLyndon.append_singleton_of_lt (hw : w.IsLyndon)
    (ha : w[0]'(length_pos_iff.mpr hw.ne_nil) < a) : (w ++ [a]).IsLyndon := by
  simpa using hw.flatten_replicate_append_take_append_singleton 1
    (length_pos_iff.mpr hw.ne_nil) ha

/-- Appending any number of copies of a letter larger than the first letter of a Lyndon word
gives a Lyndon word. -/
theorem IsLyndon.append_replicate_of_lt (hw : w.IsLyndon)
    (ha : w[0]'(length_pos_iff.mpr hw.ne_nil) < a) (j : ℕ) : (w ++ replicate j a).IsLyndon := by
  induction j with
  | zero => simpa using hw
  | succ j ih =>
    rw [replicate_succ', ← append_assoc]
    exact ih.append_singleton_of_lt (by
      simpa [getElem_append_left (length_pos_iff.mpr hw.ne_nil)] using ha)

section OrderTop

variable [OrderTop α]

/-- A Lyndon word other than `[⊤]` begins with a letter smaller than `⊤`. -/
theorem IsLyndon.getElem_zero_lt_top {w : List α} (hw : w.IsLyndon) (hne : w ≠ [⊤]) :
    w[0]'(length_pos_iff.mpr hw.ne_nil) < ⊤ := by
  obtain _ | ⟨a, t⟩ := w
  · exact absurd rfl hw.ne_nil
  refine (le_top : a ≤ ⊤).lt_of_ne fun ha ↦ ?_
  subst ha
  obtain _ | ⟨b, t'⟩ := t
  · exact hne rfl
  have h := hw.lt_drop (i := (⊤ :: b :: t').length - 1) (by simp) (by simp)
  obtain ⟨c, hc⟩ : ∃ c, (⊤ :: b :: t').drop ((⊤ :: b :: t').length - 1) = [c] :=
    ⟨_, drop_length_sub_one (by simp)⟩
  rw [hc, cons_lt_cons_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact not_lt_of_ge le_top h
  · exact not_lt_nil _ h

end OrderTop

end List
