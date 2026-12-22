/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Combinatorics.Words.Lyndon.Basic
import Mathlib.Data.Fintype.Fin
import TauCeti.Data.Multiset.Sort

/-!
# Chen–Fox–Lyndon factorization

Every finite word over a linearly ordered alphabet has a unique factorization into
Lyndon words in nonincreasing lexicographic order. The last factor is the least
nonempty suffix of the word. This identifies the factors intrinsically and allows
the factorization to be recovered by successively removing least suffixes.
Conversely, sorting a multiset of Lyndon words in nonincreasing order gives the
factorization of its concatenation. For total length `n`, this gives a bijection
`TauCeti.LyndonMultiset.concatenate` with words indexed by `Fin n`.
Each factor of length one has the form `TauCeti.LyndonMultiset.letterFactor a` for a
unique letter `a`.

## References

* Darij Grinberg and Victor Reiner, *Hopf Algebras in Combinatorics*,
  arXiv:1409.8356v7, Definition 6.1.25, Theorem 6.1.27 and Lemma 6.1.28.
-/

public section

namespace List

variable {α : Type*} [LinearOrder α] {w u v x : List α} {l m : List (List α)}

/-- A Chen–Fox–Lyndon factorization consists of Lyndon words in nonincreasing
lexicographic order whose concatenation is the given word. -/
structure IsCFLFactorization (w : List α) (l : List (List α)) : Prop where
  /-- Each factor is a Lyndon word. -/
  isLyndon : ∀ x ∈ l, x.IsLyndon
  /-- The factors are nonincreasing. -/
  pairwise : l.Pairwise (· ≥ ·)
  /-- Concatenating the factors recovers the word. -/
  flatten_eq : l.flatten = w

/-- Only the empty word has an empty Chen–Fox–Lyndon factorization. -/
@[simp] theorem isCFLFactorization_nil_iff : IsCFLFactorization w [] ↔ w = [] := by
  constructor
  · exact fun h ↦ h.flatten_eq.symm
  · rintro rfl
    exact ⟨by simp, by simp, rfl⟩

/-- The empty word has only the empty Chen–Fox–Lyndon factorization. -/
@[simp] theorem isCFLFactorization_nil_left_iff : IsCFLFactorization [] l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons a l =>
      have ha := h.isLyndon a (by simp)
      have heq := h.flatten_eq
      simp only [flatten_cons, append_eq_nil_iff] at heq
      exact (ha.ne_nil heq.1).elim
  · rintro rfl
    simp

/-- Removing the last factor leaves a factorization of the preceding factors' concatenation. -/
theorem IsCFLFactorization.of_append_singleton (h : IsCFLFactorization w (l ++ [v])) :
    IsCFLFactorization l.flatten l :=
  ⟨fun x hx ↦ h.isLyndon x (mem_append_left _ hx),
    (pairwise_append.mp h.pairwise).1, rfl⟩

/-- Appending a last factor is valid exactly when it is Lyndon and no larger
than any of the preceding factors. -/
@[simp] theorem isCFLFactorization_append_singleton_iff :
    IsCFLFactorization (u ++ v) (l ++ [v]) ↔
      IsCFLFactorization u l ∧ v.IsLyndon ∧ ∀ x ∈ l, v ≤ x := by
  constructor
  · intro h
    have hp := pairwise_append.mp h.pairwise
    have heq : l.flatten = u := by simpa using h.flatten_eq
    exact ⟨heq ▸ h.of_append_singleton,
      h.isLyndon v (by simp), fun x hx ↦ hp.2.2 x hx v (by simp)⟩
  · rintro ⟨h, hv, hle⟩
    refine ⟨?_, ?_, by simp [h.flatten_eq]⟩
    · intro x hx
      rcases mem_append.mp hx with hx | hx
      · exact h.isLyndon x hx
      · simpa using (mem_singleton.mp hx ▸ hv)
    · exact pairwise_append.mpr ⟨h.pairwise, by simp, by simpa using hle⟩

/-- A one-factor Chen–Fox–Lyndon factorization is exactly a Lyndon word itself. -/
@[simp] theorem isCFLFactorization_singleton_iff :
    IsCFLFactorization w [v] ↔ w = v ∧ v.IsLyndon := by
  constructor
  · intro h
    exact ⟨by simpa using h.flatten_eq.symm, h.isLyndon v (by simp)⟩
  · rintro ⟨rfl, hv⟩
    exact ⟨by simpa, by simp, by simp⟩

/-- The last factor of a Chen–Fox–Lyndon factorization is at most every nonempty
suffix of the word. -/
theorem IsCFLFactorization.le_of_suffix (h : IsCFLFactorization w (l ++ [v]))
    (hs : x <:+ w) (hx : x ≠ []) : v ≤ x := by
  induction l generalizing w x with
  | nil =>
    obtain ⟨heq, hv⟩ := isCFLFactorization_singleton_iff.mp h
    rw [heq] at hs
    exact hv.le_of_suffix hs hx
  | cons a l ih =>
    have ha := h.isLyndon a (by simp)
    have htail : IsCFLFactorization (l.flatten ++ v) (l ++ [v]) := by
      refine ⟨fun x hx ↦ h.isLyndon x (by simp [hx]), h.pairwise.tail, by simp⟩
    have hva : v ≤ a := (pairwise_cons.mp h.pairwise).1 v (by simp)
    have hw : w = a ++ (l.flatten ++ v) := by simpa using h.flatten_eq.symm
    rw [hw] at hs
    rcases suffix_or_suffix_of_suffix hs (suffix_append a (l.flatten ++ v)) with hxTail | hTailx
    · exact ih htail hxTail hx
    · obtain ⟨t, rfl⟩ := hTailx
      rcases eq_or_ne t [] with rfl | ht
      · exact ih htail suffix_rfl hx
      have htpre : t <:+ a := suffix_append_self_iff.mp hs
      have hat : a ≤ t := ha.le_of_suffix htpre ht
      exact hva.trans (hat.trans (prefix_append t _).le')

/-- Two Chen–Fox–Lyndon factorizations of the same word have identical factors. -/
theorem IsCFLFactorization.unique (h : IsCFLFactorization w l)
    (h' : IsCFLFactorization w m) : l = m := by
  induction l using reverseRecOn generalizing w m with
  | nil =>
    have hw := isCFLFactorization_nil_iff.mp h
    subst w
    exact (isCFLFactorization_nil_left_iff.mp h').symm
  | append_singleton l v ih =>
    rcases eq_nil_or_concat m with rfl | ⟨k, z, rfl⟩
    · have hw := isCFLFactorization_nil_iff.mp h'
      subst w
      have := isCFLFactorization_nil_left_iff.mp h
      simp at this
    simp only [concat_eq_append] at h' ⊢
    have hv := h.isLyndon v (by simp)
    have hz := h'.isLyndon z (by simp)
    have hvs : v <:+ w := by
      rw [← h.flatten_eq]
      simp
    have hzs : z <:+ w := by
      rw [← h'.flatten_eq]
      simp
    have hvz : v = z := le_antisymm (h.le_of_suffix hzs hz.ne_nil)
      (h'.le_of_suffix hvs hv.ne_nil)
    subst z
    have heq : l.flatten = k.flatten := by
      simpa using h.flatten_eq.trans h'.flatten_eq.symm
    exact congrArg (· ++ [v])
      (ih h.of_append_singleton (heq.symm ▸ h'.of_append_singleton))

/-- Every word has a unique factorization into Lyndon words in nonincreasing
lexicographic order (the Chen–Fox–Lyndon theorem). -/
theorem existsUnique_isCFLFactorization (w : List α) :
    ∃! l, IsCFLFactorization w l := by
  suffices hex : ∃ l, IsCFLFactorization w l from
    let ⟨l, hl⟩ := hex
    ⟨l, hl, fun m hm ↦ hm.unique hl⟩
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    subst n
    rcases eq_or_ne w [] with rfl | hw
    · exact ⟨[], by simp⟩
    obtain ⟨v, ⟨u, rfl⟩, hv, hmin⟩ := exists_isLyndon_suffix_le hw
    have hu : u.length < (u ++ v).length := by
      simpa [length_pos_iff] using hv.ne_nil
    obtain ⟨l, hl⟩ := ih u.length hu u rfl
    refine ⟨l ++ [v], isCFLFactorization_append_singleton_iff.mpr ⟨hl, hv, ?_⟩⟩
    rcases eq_nil_or_concat l with rfl | ⟨k, z, rfl⟩
    · simp
    simp only [concat_eq_append] at hl ⊢
    have hz := hl.isLyndon z (by simp)
    have hzs : z ++ v <:+ u ++ v := by
      rw [← hl.flatten_eq]
      simp only [flatten_append, flatten_singleton, suffix_append_self_iff]
      exact suffix_append _ _
    have hvz : v ≤ z := by
      apply le_of_not_gt
      intro hlt
      exact not_lt_of_ge (hmin _ hzs (by simp [hv.ne_nil]))
        ((hv.append_lt_iff hz.ne_nil).mpr hlt)
    intro x hx
    rcases mem_append.mp hx with hx | hx
    · exact hvz.trans ((pairwise_append.mp hl.pairwise).2.2 x hx z (by simp))
    · obtain rfl := mem_singleton.mp hx
      exact hvz

end List

namespace Multiset

variable {α : Type*} [LinearOrder α]

/-- Sorting Lyndon words in nonincreasing order gives the Chen–Fox–Lyndon factorization
of their concatenation. -/
theorem isCFLFactorization_sort {s : Multiset (List α)} (hs : ∀ w ∈ s, List.IsLyndon w) :
    List.IsCFLFactorization (s.sort (· ≥ ·)).flatten (s.sort (· ≥ ·)) :=
  ⟨fun w hw ↦ hs w ((mem_sort _).mp hw), pairwise_sort _ _, rfl⟩

/-- Concatenation in nonincreasing order determines a multiset of Lyndon words. -/
theorem injOn_flatten_sort :
    Set.InjOn (fun s : Multiset (List α) ↦ (s.sort (· ≥ ·)).flatten)
      {s | ∀ w ∈ s, List.IsLyndon w} := by
  intro s hs t ht h
  dsimp only at h
  have hf := isCFLFactorization_sort (s := t) ht
  rw [← h] at hf
  have he := (isCFLFactorization_sort (s := s) hs).unique hf
  rw [← sort_eq s (· ≥ ·), he, sort_eq]

end Multiset

namespace TauCeti

/-- Multisets of Lyndon words over `α` whose lengths sum to `n`. -/
abbrev LyndonMultiset (α : Type*) [LinearOrder α] (n : ℕ) :=
  {s : Multiset (Σ d, {w : Fin d → α // (List.ofFn w).IsLyndon}) // (s.map Sigma.fst).sum = n}

namespace LyndonMultiset

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- The length-one Lyndon factor consisting of the letter `a`. -/
def letterFactor (a : α) : Σ d, {w : Fin d → α // (List.ofFn w).IsLyndon} :=
  ⟨1, fun _ ↦ a, by simp⟩

/-- As an indexed word, the one-letter factor is the constant word on `Fin 1`. -/
theorem letterFactor_def (a : α) :
    letterFactor a = ⟨1, fun _ ↦ a, by simp⟩ := (rfl)

/-- The length of a one-letter factor is one. -/
@[simp]
theorem letterFactor_fst (a : α) : (letterFactor a).fst = 1 := (rfl)

/-- The only entry of the factor for `a` is `a`. -/
@[simp]
theorem letterFactor_snd_apply (a : α) (i : Fin (letterFactor a).fst) :
    (letterFactor a).snd.val i = a := (rfl)

-- Rewrite before `letterFactor_fst` simplifies the length argument of `List.ofFn`.
/-- As a list, the factor for `a` is the singleton `[a]`. -/
@[simp↓]
theorem ofFn_letterFactor (a : α) : List.ofFn (letterFactor a).snd.val = [a] := by
  simp only [letterFactor_fst, List.ofFn_succ, letterFactor_snd_apply, List.ofFn_zero]

/-- The Lyndon factors of length one are precisely the factors of single letters,
each arising from a unique letter. -/
theorem fst_eq_one_iff_existsUnique_letterFactor
    (w : Σ d, {v : Fin d → α // (List.ofFn v).IsLyndon}) :
    w.fst = 1 ↔ ∃! a, letterFactor a = w := by
  constructor
  · obtain ⟨d, f, hf⟩ := w
    rintro rfl
    simp [letterFactor_def, heq_eq_eq, Subtype.ext_iff, funext_iff]
  · rintro ⟨a, rfl, _⟩
    exact letterFactor_fst a

/-- Two one-letter factors agree exactly when their letters agree. -/
@[simp]
theorem letterFactor_inj {a b : α} : letterFactor a = letterFactor b ↔ a = b :=
  ⟨fun h ↦ ((fst_eq_one_iff_existsUnique_letterFactor (letterFactor b)).mp
      (letterFactor_fst b)).unique h rfl,
    congrArg letterFactor⟩

/-- The lengths of the sorted factors are the original length indices, with multiplicity. -/
@[simp]
theorem coe_map_length_sort (s : LyndonMultiset α n) :
    (((s.val.map fun w ↦ List.ofFn w.snd.val).sort (· ≥ ·)).map List.length : Multiset ℕ) =
      s.val.map Sigma.fst := by
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  simp only [Function.comp_def, List.length_ofFn]

/-- Flattening the sorted factors recovers the prescribed total length. -/
theorem length_flatten_sort (s : LyndonMultiset α n) :
    ((s.val.map fun w ↦ List.ofFn w.snd.val).sort (· ≥ ·)).flatten.length = n := by
  rw [List.length_flatten, ← Multiset.sum_coe, coe_map_length_sort, s.property]

/-- Concatenate the Lyndon words in nonincreasing lexicographic order. -/
def concatenate (s : LyndonMultiset α n) (j : Fin n) : α :=
  ((s.val.map fun w ↦ List.ofFn w.snd.val).sort (· ≥ ·)).flatten.get
    (j.cast s.length_flatten_sort.symm)

/-- The list of letters of the concatenation is the flattened list of sorted factors. -/
@[simp]
theorem ofFn_concatenate (s : LyndonMultiset α n) :
    List.ofFn s.concatenate = ((s.val.map fun w ↦ List.ofFn w.snd.val).sort (· ≥ ·)).flatten := by
  unfold concatenate
  rw [← List.ofFn_congr s.length_flatten_sort, List.ofFn_get]

/-- Every word in the multiset of factors written as lists is Lyndon. -/
theorem isLyndon_of_mem_map (s : LyndonMultiset α n) :
    ∀ w ∈ s.val.map (fun v ↦ List.ofFn v.snd.val), List.IsLyndon w := by
  intro w hw
  obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hw
  exact v.snd.property

open Finset in
/-- Each letter occurs in the concatenation as often as in all the factors together. -/
theorem card_filter_concatenate (s : LyndonMultiset α n) (a : α) :
    #{j | s.concatenate j = a} = (s.val.map fun w ↦ #{j | w.snd.val j = a}).sum := by
  rw [← List.count_ofFn, ofFn_concatenate, List.count_flatten, Multiset.sum_map_sort]
  simp only [Multiset.map_map, Function.comp_def, List.count_ofFn]

/-- A word obtained by concatenation determines its multiset of Lyndon factors. -/
theorem concatenate_injective : Function.Injective (concatenate (α := α) (n := n)) := by
  intro s t h
  have hi : Function.Injective
      (fun w : Σ d, {w : Fin d → α // (List.ofFn w).IsLyndon} ↦ List.ofFn w.snd.val) := by
    rintro ⟨d, f, hf⟩ ⟨e, g, hg⟩ hfg
    cases List.ofFn_inj'.mp hfg
    rfl
  apply Subtype.ext
  apply Multiset.map_injective hi
  apply Multiset.injOn_flatten_sort s.isLyndon_of_mem_map t.isLyndon_of_mem_map
  simpa only [ofFn_concatenate] using congrArg List.ofFn h

/-- Concatenating in nonincreasing order gives a bijection between multisets of Lyndon
words of total length `n` and words of length `n`. -/
theorem concatenate_bijective : Function.Bijective (concatenate (α := α) (n := n)) := by
  refine ⟨concatenate_injective, fun i ↦ ?_⟩
  obtain ⟨l, hl, _⟩ := List.existsUnique_isCFLFactorization (List.ofFn i)
  let pack (w : {w // w ∈ l}) : Σ d, {v : Fin d → α // (List.ofFn v).IsLyndon} :=
    ⟨w.val.length, w.val.get, by rw [List.ofFn_get]; exact hl.isLyndon _ w.property⟩
  let s : Multiset (Σ d, {v : Fin d → α // (List.ofFn v).IsLyndon}) := l.attach.map pack
  have hlen : (s.map Sigma.fst).sum = n := by
    rw [← List.length_ofFn (f := i), ← hl.flatten_eq, List.length_flatten]
    simp [s, pack]
  refine ⟨⟨s, hlen⟩, List.ofFn_injective ?_⟩
  rw [ofFn_concatenate, ← hl.flatten_eq]
  apply congrArg List.flatten
  symm
  apply (Multiset.eq_sort_iff _).mpr
  exact ⟨hl.pairwise, by simp [s, pack]⟩

end LyndonMultiset

end TauCeti
