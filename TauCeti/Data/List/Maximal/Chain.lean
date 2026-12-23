/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find

/-!
# Maximal lists of consecutive arrows

In a gentle presentation, the relation on arrows given by a surviving composite
determines a successor and a predecessor whenever they exist. A bound on chain
lengths ensures that extension terminates. The two lists in `existsUnique_split`
record the position of an arrow in a maximal path, so uniqueness also rules out
a second occurrence in the same path.
-/

public section

namespace List

variable {α : Type*} {R : α → α → Prop}

/-- A nonempty chain that admits no one-step extension at either end. -/
@[expose] def IsMaximalChain (R : α → α → Prop) (l : List α) : Prop :=
  l ≠ [] ∧ l.IsChain R ∧ (∀ a, ¬ (a :: l).IsChain R) ∧ (∀ a, ¬ (l ++ [a]).IsChain R)

/-- The last element of a maximal chain has no successor. -/
theorem maximal_end {l : List α} {a : α} (h : IsMaximalChain R (l ++ [a])) :
    ∀ b, ¬ R a b := by
  intro b hab
  apply h.2.2.2 b
  rw [List.append_assoc]
  exact List.isChain_split.mpr ⟨h.2.1, List.isChain_pair.mpr hab⟩

private theorem exists_split (bound : ∃ n : ℕ, ∀ l : List α, l.IsChain R → l.length ≤ n)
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

private theorem suffix_eq (succ : ∀ a b c, R a b → R a c → b = c)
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
      obtain rfl := succ a b c hl.rel hr.rel
      exact congrArg (b :: ·) (ih hl.tail hr.tail
        (fun d hd => el d (.cons_cons hl.rel hd)) (fun d hd => er d (.cons_cons hr.rel hd)))

private theorem split_right {a : α} {l r : List α} (h : IsMaximalChain R (l ++ a :: r)) :
    ∀ b, ¬ (a :: r ++ [b]).IsChain R := by
  intro b hb
  apply h.2.2.2 b
  rw [List.append_assoc, List.cons_append, List.isChain_split]
  exact ⟨(List.isChain_split.mp h.2.1).1, hb⟩

private theorem reverse_split {a : α} {l r : List α} (h : IsMaximalChain R (l ++ a :: r)) :
    IsMaximalChain (fun x y => R y x) (r.reverse ++ a :: l.reverse) := by
  rw [← List.singleton_append, ← List.append_assoc, ← List.reverse_cons,
    ← List.reverse_append]
  refine ⟨by simp, List.isChain_reverse.mpr h.2.1, ?_, ?_⟩
  · intro b hb
    apply h.2.2.2 b
    simpa using List.isChain_reverse.mpr hb
  · intro b hb
    apply h.2.2.1 b
    simpa using List.isChain_reverse.mpr hb

/-- For a relation with bounded chain lengths and unique continuation in both directions,
each element occurs exactly once among all maximal chains. -/
theorem existsUnique_split (bound : ∃ n : ℕ, ∀ l : List α, l.IsChain R → l.length ≤ n)
    (succ : ∀ a b c, R a b → R a c → b = c) (pred : ∀ a b c, R b a → R c a → b = c)
    (a : α) : ∃! p : List α × List α, IsMaximalChain R (p.1 ++ a :: p.2) := by
  obtain ⟨p, hp⟩ := exists_split bound a
  refine ⟨p, hp, fun q hq => Prod.ext ?_ ?_⟩
  · apply List.reverse_injective
    exact suffix_eq (R := fun x y => R y x) pred
      (List.isChain_split.mp (reverse_split hq).2.1).2
      (List.isChain_split.mp (reverse_split hp).2.1).2
      (split_right (reverse_split hq)) (split_right (reverse_split hp))
  · exact suffix_eq succ (List.isChain_split.mp hq.2.1).2 (List.isChain_split.mp hp.2.1).2
      (split_right hq) (split_right hp)

end List
