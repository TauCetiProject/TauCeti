/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Cycle
public import Mathlib.Logic.Relator
import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Data.List.Zip
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.OfFn
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# Chains on extended lists

A list extended by one entry is a chain exactly when the list is a chain whose last entry is related
to the new one. In particular a list followed by its first entry is a chain exactly when the list is
a chain whose last entry is related to its first.

A list followed by itself is a chain for a relation exactly when the list is a chain as a cycle:
consecutive entries are related, and so is the last entry to the first. This cyclic condition is
invariant under rotating the list, and it can be assembled from two chains, one leading from a
nonempty block to another and one leading back. A power `lⁿ` with `n ≠ 0` is a chain as a cycle
exactly when `l` is, and the word of a tuple `w : Fin n → α` is a chain as a cycle exactly when
`w i` is related to `w (finRotate n i)` for every `i`.

The chain relation also holds on every member of the list of consecutive pairs. No member of an
increasing list, possibly with repetitions, lies strictly between two consecutive ones.

A maximal chain is a nonempty chain with no extension at either end. Bounded chain lengths
give a maximal chain `l ++ a :: r` through each element `a`. Unique predecessors determine
`l` and unique successors determine `r`. This applies to the arrows of maximal gentle paths.

A list of labels and multiplicities `(a, k)` spells the list in which every label `a` is repeated
`k` times. Merging neighbouring entries with the same label gives a list which is not longer, spells
the same list, and in which consecutive labels are different.
-/

public section

namespace List

variable {α : Type*} {R : α → α → Prop}

/-- Terminal chains with the same first element have equal tails if successors are unique. -/
theorem tail_eq_of_isChain_of_no_successor (succ : Relator.RightUnique R)
    {a : α} {l r : List α} (hl : (a :: l).IsChain R) (hr : (a :: r).IsChain R)
    (el : ∀ b, ¬ (a :: l ++ [b]).IsChain R) (er : ∀ b, ¬ (a :: r ++ [b]).IsChain R) :
    l = r := by
  induction l generalizing a r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact (el b (List.isChain_pair.mpr hr.rel)).elim
  | cons b l ih =>
    cases r with
    | nil => exact (er b (List.isChain_pair.mpr hl.rel)).elim
    | cons c r =>
      obtain rfl := succ hl.rel hr.rel
      exact congrArg (b :: ·) (ih hl.tail hr.tail
        (fun d hd => el d (.cons_cons hl.rel hd)) (fun d hd => er d (.cons_cons hr.rel hd)))

/-- A nonempty chain that admits no one-step extension at either end. -/
def IsMaximalChain (R : α → α → Prop) (l : List α) : Prop :=
  l ≠ [] ∧ l.IsChain R ∧ (∀ a, ¬ (a :: l).IsChain R) ∧ (∀ a, ¬ (l ++ [a]).IsChain R)

theorem isMaximalChain_iff {l : List α} : IsMaximalChain R l ↔
    l ≠ [] ∧ l.IsChain R ∧ (∀ a, ¬ (a :: l).IsChain R) ∧ (∀ a, ¬ (l ++ [a]).IsChain R) :=
  Iff.rfl

theorem IsMaximalChain.isChain {l : List α} (h : IsMaximalChain R l) : l.IsChain R := h.2.1

theorem IsMaximalChain.ne_nil {l : List α} (h : IsMaximalChain R l) : l ≠ [] := h.1

theorem IsMaximalChain.not_isChain_cons {l : List α} (h : IsMaximalChain R l) (a : α) :
    ¬ (a :: l).IsChain R := h.2.2.1 a

theorem IsMaximalChain.not_isChain_append {l : List α} (h : IsMaximalChain R l) (a : α) :
    ¬ (l ++ [a]).IsChain R := h.2.2.2 a

theorem IsChain.isMaximalChain {l : List α} (h : l.IsChain R) (hne : l ≠ [])
    (hl : ∀ a, ¬ (a :: l).IsChain R) (hr : ∀ a, ¬ (l ++ [a]).IsChain R) :
    IsMaximalChain R l := ⟨hne, h, hl, hr⟩

/-- The last element of a maximal chain has no successor. -/
theorem IsMaximalChain.not_rel_of_append_singleton {l : List α} {a : α}
    (h : IsMaximalChain R (l ++ [a])) :
    ∀ b, ¬ R a b := by
  intro b hab
  apply h.not_isChain_append b
  rw [List.append_assoc]
  exact List.isChain_split.mpr ⟨h.isChain, List.isChain_pair.mpr hab⟩

/-- Bounded chain length guarantees a maximal chain through any chosen element. -/
theorem exists_isMaximalChain_append_cons
    (bound : ∃ n : ℕ, ∀ l : List α, l.IsChain R → l.length ≤ n)
    (a : α) : ∃ p : List α × List α, IsMaximalChain R (p.1 ++ a :: p.2) := by
  classical
  obtain ⟨n, hn⟩ := bound
  let P (m : ℕ) := ∃ l r : List α, (l ++ a :: r).IsChain R ∧ (l ++ a :: r).length = m
  have one : P [a].length := ⟨[], [], .singleton a, rfl⟩
  obtain ⟨l, r, h, he⟩ := Nat.findGreatest_spec (hn [a] (.singleton a)) one
  have maxLength (s t : List α) (hs : (s ++ a :: t).IsChain R) :
      (s ++ a :: t).length ≤ (l ++ a :: r).length := by
    rw [he]
    exact Nat.le_findGreatest (hn _ hs) (show P _ from ⟨s, t, hs, rfl⟩)
  refine ⟨(l, r), by simp, h, ?_, ?_⟩
  · intro b hb
    exact Nat.not_succ_le_self _ (maxLength (b :: l) r hb)
  · intro b hb
    rw [List.append_assoc, List.cons_append] at hb
    have hm := maxLength l (r ++ [b]) hb
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    omega

/-- Under a length bound, an element without a successor ends some maximal chain. -/
theorem exists_isMaximalChain_append_singleton
    (bound : ∃ n : ℕ, ∀ l : List α, l.IsChain R → l.length ≤ n)
    {a : α} (ha : ∀ b, ¬ R a b) : ∃ l, IsMaximalChain R (l ++ [a]) := by
  obtain ⟨⟨l, r⟩, h⟩ := exists_isMaximalChain_append_cons bound a
  cases r with
  | nil => exact ⟨l, h⟩
  | cons b r => exact (ha b (List.isChain_split.mp h.isChain).2.rel).elim

/-- A nonempty suffix of a maximal chain cannot be extended on the right. -/
theorem IsMaximalChain.not_isChain_cons_append {a : α} {l r : List α}
    (h : IsMaximalChain R (l ++ a :: r)) :
    ∀ b, ¬ (a :: r ++ [b]).IsChain R := by
  intro b hb
  apply h.not_isChain_append b
  rw [List.append_assoc, List.cons_append, List.isChain_split]
  exact ⟨(List.isChain_split.mp h.isChain).1, hb⟩

/-- Reversing a maximal chain gives a maximal chain for the converse relation. -/
theorem IsMaximalChain.reverse {l : List α} (h : IsMaximalChain R l) :
    IsMaximalChain (fun x y => R y x) l.reverse := by
  refine ⟨by simpa using h.ne_nil, List.isChain_reverse.mpr h.isChain, ?_, ?_⟩
  · intro b hb
    apply h.not_isChain_append b
    simpa using List.isChain_reverse.mpr hb
  · intro b hb
    apply h.not_isChain_cons b
    simpa using List.isChain_reverse.mpr hb

@[simp]
theorem isMaximalChain_reverse {l : List α} :
    IsMaximalChain R l.reverse ↔ IsMaximalChain (fun x y => R y x) l :=
  ⟨fun h => by simpa only [reverse_reverse] using h.reverse, IsMaximalChain.reverse⟩

/-- Reversing a split at a given element swaps the two sides. -/
theorem IsMaximalChain.reverse_split {a : α} {l r : List α}
    (h : IsMaximalChain R (l ++ a :: r)) :
    IsMaximalChain (fun x y => R y x) (r.reverse ++ a :: l.reverse) := by
  simpa only [reverse_append, reverse_cons, append_assoc, singleton_append] using h.reverse

/-- Unique successors determine the part of a maximal chain after a given element. -/
theorem IsMaximalChain.right_eq {a : α} {l₁ r₁ l₂ r₂ : List α}
    (h₁ : IsMaximalChain R (l₁ ++ a :: r₁)) (h₂ : IsMaximalChain R (l₂ ++ a :: r₂))
    (succ : Relator.RightUnique R) : r₁ = r₂ :=
  tail_eq_of_isChain_of_no_successor succ
    (List.isChain_split.mp h₁.isChain).2 (List.isChain_split.mp h₂.isChain).2
    h₁.not_isChain_cons_append h₂.not_isChain_cons_append

/-- Unique predecessors determine the part of a maximal chain before a given element. -/
theorem IsMaximalChain.left_eq {a : α} {l₁ r₁ l₂ r₂ : List α}
    (h₁ : IsMaximalChain R (l₁ ++ a :: r₁)) (h₂ : IsMaximalChain R (l₂ ++ a :: r₂))
    (pred : Relator.LeftUnique R) : l₁ = l₂ :=
  List.reverse_injective (h₁.reverse_split.right_eq h₂.reverse_split pred.flip)

/-- For a relation with bounded chain lengths and unique continuation in both directions,
each element occurs exactly once among all maximal chains. -/
theorem existsUnique_isMaximalChain_append_cons
    (bound : ∃ n : ℕ, ∀ l : List α, l.IsChain R → l.length ≤ n)
    (succ : Relator.RightUnique R) (pred : Relator.LeftUnique R)
    (a : α) : ∃! p : List α × List α, IsMaximalChain R (p.1 ++ a :: p.2) := by
  obtain ⟨p, hp⟩ := exists_isMaximalChain_append_cons bound a
  exact ⟨p, hp, fun _ hq => Prod.ext (hq.left_eq hp pred) (hq.right_eq hp succ)⟩

/-- The chain relation holds on every pair occurring consecutively in the list. -/
theorem IsChain.rel_of_mem_consecutivePairs {l : List α} {a b : α}
    (hl : l.IsChain R) (he : (a, b) ∈ l.consecutivePairs) : R a b := by
  induction l with
  | nil => simp [consecutivePairs] at he
  | cons c t ih =>
    cases t with
    | nil => simp [consecutivePairs] at he
    | cons d t =>
      rw [consecutivePairs_cons_cons, mem_cons] at he
      rcases he with he | he
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he.symm
        exact (isChain_cons_cons.mp hl).1
      · exact ih (isChain_cons_cons.mp hl).2 he

/-- No member of an increasing list, possibly with repetitions, lies strictly between two
consecutive ones. -/
theorem IsChain.not_lt_and_lt_of_mem_consecutivePairs {α : Type*} [Preorder α] {l : List α}
    (hl : l.IsChain (· ≤ ·)) {p : α × α} (hp : p ∈ l.consecutivePairs) {v : α} (hv : v ∈ l) :
    ¬(p.1 < v ∧ v < p.2) := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    cases l with
    | nil => simp [consecutivePairs] at hp
    | cons b l =>
      have hc := List.isChain_cons_cons.1 hl
      have hpw := hl.pairwise
      rw [consecutivePairs_cons_cons, mem_cons] at hp
      simp only [pairwise_cons, mem_cons, forall_eq_or_imp] at hpw
      rcases hp with rfl | hp
      · rcases mem_cons.1 hv with rfl | hv
        · exact fun h ↦ lt_irrefl _ h.1
        · rcases mem_cons.1 hv with rfl | hv
          · exact fun h ↦ lt_irrefl _ h.2
          · exact fun h ↦ h.2.not_ge (hpw.2.1 v hv)
      · rcases mem_cons.1 hv with rfl | hv
        · have h1 : p.1 ∈ b :: l := (List.of_mem_zip hp).1
          intro h
          rcases mem_cons.1 h1 with h' | h'
          · exact h.1.not_ge (h' ▸ hpw.1.1)
          · exact h.1.not_ge (hpw.1.2 _ h')
        · exact ih hc.2 hp hv

/-- A list extended by one entry is a chain exactly when the list is a chain whose last entry, if
any, is related to the new entry. -/
theorem isChain_append_singleton_iff {l : List α} {a : α} :
    (l ++ [a]).IsChain R ↔ l.IsChain R ∧ ∀ x ∈ l.getLast?, R x a := by
  simp [isChain_append]

/-- A list followed by its first entry is a chain exactly when the list is a chain whose last entry,
if the list is nonempty, is related to its first entry. -/
theorem isChain_append_take_one_iff {l : List α} :
    (l ++ l.take 1).IsChain R ↔ l.IsChain R ∧ ∀ h : l ≠ [], R (l.getLast h) (l.head h) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [take_one, head?_cons, Option.toList_some, isChain_append_singleton_iff,
      getLast?_eq_some_getLast (cons_ne_nil a l)]
    simp

/-- A list followed by itself is a chain exactly when the list is a chain as a cycle. -/
theorem isChain_append_self_iff {l : List α} :
    (l ++ l).IsChain R ↔ Cycle.Chain R (l : Cycle α) := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [Cycle.chain_coe_cons]
    refine ⟨fun h => h.prefix ⟨l, by simp⟩, fun h => ?_⟩
    simpa using h.append_overlap (l₁ := a :: l) (l₂ := [a]) (l₃ := l)
      (by simpa using h.left_of_append) (by simp)

/-- The chain condition on a list followed by itself is invariant under rotating the list. -/
theorem IsRotated.isChain_append_self_iff {l l' : List α} (h : l ~r l') :
    (l ++ l).IsChain R ↔ (l' ++ l').IsChain R := by
  rw [List.isChain_append_self_iff, List.isChain_append_self_iff, Cycle.coe_eq_coe.2 h]

/-- A cyclic version of `List.IsChain.append_overlap`: chains running from a nonempty block `l₁`
to a nonempty block `l₃` and from `l₃` back to `l₁` close up to a chain on the cycle
`l₁ ++ l₂ ++ l₃ ++ l₄`. -/
theorem IsChain.append_self_of_overlap {l₁ l₂ l₃ l₄ : List α} (h : (l₁ ++ l₂ ++ l₃).IsChain R)
    (h' : (l₃ ++ l₄ ++ l₁).IsChain R) (h₁ : l₁ ≠ []) (h₃ : l₃ ≠ []) :
    (l₁ ++ l₂ ++ l₃ ++ l₄ ++ (l₁ ++ l₂ ++ l₃ ++ l₄)).IsChain R := by
  have g : (l₁ ++ l₂ ++ l₃ ++ l₄ ++ l₁).IsChain R := by
    simpa using h.append_overlap (by simpa using h') h₃
  simpa using g.append_overlap (l₃ := l₂ ++ l₃ ++ l₄) (g.prefix ⟨l₁, by simp⟩) h₁

/-- Every list of labels and multiplicities spells the same list of labels as one which is not
longer and in which consecutive labels are different: adjacent blocks with the same label merge. -/
theorem exists_isChain_ne_flatMap_replicate_eq (w : List (α × ℕ)) : ∃ w' : List (α × ℕ),
    w'.length ≤ w.length ∧ (w'.map Prod.fst).IsChain (· ≠ ·) ∧
      (w.flatMap fun x ↦ replicate x.2 x.1) = w'.flatMap fun x ↦ replicate x.2 x.1 := by
  induction w with
  | nil => exact ⟨[], le_rfl, by simp, rfl⟩
  | cons x w ih =>
    obtain ⟨w', hlen, hchain, heq⟩ := ih
    rcases w' with _ | ⟨y, v⟩
    · exact ⟨[x], by simp, by simp, by simp [heq]⟩
    by_cases hxy : x.1 = y.1
    · exact ⟨(y.1, x.2 + y.2) :: v, by simpa using hlen.trans (Nat.le_succ _),
        by simpa using hchain, by simp [heq, hxy, ← append_assoc]⟩
    · exact ⟨x :: y :: v, by simpa using hlen, by simpa [hxy] using hchain, by simp [heq]⟩

/-- A power `lⁿ⁺²` is a chain exactly when the square `l ++ l` is: consecutive entries of `l` are
related, and so is the last entry of `l` to its first. -/
theorem isChain_flatten_replicate_add_two_iff {l : List α} (n : ℕ) :
    (replicate (n + 2) l).flatten.IsChain R ↔ (l ++ l).IsChain R := by
  induction n with
  | zero => simp [replicate_succ]
  | succ n ih =>
    rcases l with _ | ⟨a, l⟩
    · simp
    rw [replicate_succ, flatten_cons, isChain_append, ih, isChain_append]
    simp only [replicate_succ, flatten_cons, cons_append, head?_cons]
    tauto

end List

namespace Cycle

variable {α : Type*} {R : α → α → Prop}

/-- A nonzero power `lⁿ` of a list is a chain as a cycle exactly when `l` is. -/
theorem chain_coe_flatten_replicate {l : List α} {n : ℕ} (hn : n ≠ 0) :
    Chain R ((List.replicate n l).flatten : Cycle α) ↔ Chain R (l : Cycle α) := by
  rw [← List.isChain_append_self_iff, ← List.isChain_append_self_iff, ← List.flatten_append,
    ← List.replicate_add]
  obtain ⟨k, hk⟩ : ∃ k, n + n = k + 2 := ⟨n + n - 2, by omega⟩
  rw [hk]
  exact List.isChain_flatten_replicate_add_two_iff k

/-- The word of a tuple `w : Fin n → α` is a chain as a cycle exactly when every entry `w i` is
related to the next one `w (finRotate n i)`, the last entry being followed by the first. -/
theorem chain_coe_ofFn {n : ℕ} (w : Fin n → α) :
    Chain R (List.ofFn w : Cycle α) ↔ ∀ i, R (w i) (w (finRotate n i)) := by
  rcases n with _ | n
  · simp
  have h : Chain R (List.ofFn w : Cycle α) ↔ (List.ofFn w ++ [w 0]).IsChain R := by
    simp [List.ofFn_succ]
  rw [h, List.isChain_append_singleton_iff, List.getLast?_eq_some_getLast (by simp),
    List.getLast_ofFn, List.isChain_ofFn, Fin.forall_fin_succ']
  simp only [Fin.finRotate_castSucc, finRotate_last, Option.mem_some_iff, forall_eq']
  exact and_congr_left' ⟨fun h i ↦ h i (Nat.succ_lt_succ i.isLt),
    fun h i hi ↦ h ⟨i, Nat.lt_of_succ_lt_succ hi⟩⟩

end Cycle
