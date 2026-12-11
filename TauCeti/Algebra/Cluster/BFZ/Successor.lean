/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Word
public import Mathlib.Order.WithBot

/-!
# Successors and exchangeable vertices of BFZ double words

The successor increases the level by one at the same colour. A vertex is exchangeable
when it has positive level and a successor. Thus the initial and final vertices of
each colour are frozen. Positive-level vertices have distinct prefix lengths, so there
are only finitely many exchangeable vertices even for an infinite simple index type.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §2.2.
-/

public section

namespace List

variable {I : Type*} [DecidableEq I]

namespace BfzVertex

variable {w : List (I ⊕ I)}

/-- The next vertex of the same colour, when there is another letter of that colour. -/
def successor (v : w.BfzVertex) : Option w.BfzVertex :=
  if h : v.level < w.bfzColorCount v.color then some ⟨v.color, v.level + 1, h⟩ else none

/-- A genuine successor has the same colour and the next level. -/
@[simp]
theorem successor_eq_some_iff {u v : w.BfzVertex} :
    u.successor = some v ↔ u.color = v.color ∧ u.level + 1 = v.level := by
  by_cases h : u.level < w.bfzColorCount u.color
  · simp [successor, h, BfzVertex.ext_iff]
  · suffices ¬(u.color = v.color ∧ u.level + 1 = v.level) by simp [successor, h, this]
    rintro ⟨hc, hn⟩
    have hv := v.level_le
    rw [← hn, ← hc] at hv
    exact h hv

/-- A successor is at a positive level. -/
theorem level_pos_of_successor_eq_some {u v : w.BfzVertex} (h : u.successor = some v) :
    0 < v.level :=
  (successor_eq_some_iff.mp h).2 ▸ Nat.succ_pos u.level

@[simp]
theorem successor_eq_none_iff (v : w.BfzVertex) :
    v.successor = none ↔ v.level = w.bfzColorCount v.color := by
  unfold successor
  split_ifs with h
  · simp [h.ne]
  · simp [le_antisymm v.level_le (Nat.le_of_not_gt h)]

/-- A genuine successor has a strictly longer word prefix. -/
theorem wordPrefix_length_lt_of_successor_eq_some {u v : w.BfzVertex}
    (h : u.successor = some v) : u.wordPrefix.length < v.wordPrefix.length := by
  obtain ⟨hc, hn⟩ := successor_eq_some_iff.mp h
  exact (wordPrefix_length_lt_iff_of_color_eq hc).mpr (by omega)

/-- Among vertices of its colour, the successor is the first with a longer word prefix. -/
theorem wordPrefix_length_le_of_successor_eq_some {u v t : w.BfzVertex}
    (h : u.successor = some v) (hc : u.color = t.color)
    (hlt : u.wordPrefix.length < t.wordPrefix.length) :
    v.wordPrefix.length ≤ t.wordPrefix.length := by
  obtain ⟨hvc, hn⟩ := successor_eq_some_iff.mp h
  have ht := (wordPrefix_length_lt_iff_of_color_eq hc).mp hlt
  by_contra! htv
  have hv := (wordPrefix_length_lt_iff_of_color_eq (hc.symm.trans hvc)).mp htv
  omega

/-- The length of the successor's word prefix, with `⊤` after the end of the word. -/
def successorPrefixLength (v : w.BfzVertex) : WithTop ℕ :=
  v.successor.elim ⊤ fun u ↦ ↑u.wordPrefix.length

/-- A genuine successor contributes its prefix length to the comparison. -/
theorem successorPrefixLength_of_successor_eq_some {u v : w.BfzVertex}
    (h : u.successor = some v) : u.successorPrefixLength = ↑v.wordPrefix.length := by
  simp [successorPrefixLength, h]

@[simp]
theorem successorPrefixLength_eq_top_iff (v : w.BfzVertex) :
    v.successorPrefixLength = ⊤ ↔ v.level = w.bfzColorCount v.color := by
  rw [← successor_eq_none_iff]
  cases h : v.successor <;> simp [successorPrefixLength, h]

/-- Every vertex precedes its successor or the terminal sentinel. -/
theorem wordPrefix_length_lt_successorPrefixLength (v : w.BfzVertex) :
    (v.wordPrefix.length : WithTop ℕ) < v.successorPrefixLength := by
  cases h : v.successor with
  | none => simp [successorPrefixLength, h]
  | some u =>
    rw [successorPrefixLength_of_successor_eq_some h, WithTop.coe_lt_coe]
    exact wordPrefix_length_lt_of_successor_eq_some h

/-- Decrease the level by one at the same colour, fixing the initial boundary. -/
def predecessor (v : w.BfzVertex) : w.BfzVertex :=
  ⟨v.color, v.level - 1, (Nat.sub_le ..).trans v.level_le⟩

@[simp]
theorem color_predecessor (v : w.BfzVertex) : v.predecessor.color = v.color := by
  rfl

@[simp]
theorem level_predecessor (v : w.BfzVertex) : v.predecessor.level = v.level - 1 := by
  rfl

@[simp]
theorem successor_predecessor (v : w.BfzVertex) (h : 0 < v.level) :
    v.predecessor.successor = some v := by
  exact successor_eq_some_iff.mpr ⟨rfl, Nat.sub_add_cancel h⟩

/-- The previous vertex is the unique vertex with the given successor. -/
@[simp]
theorem predecessor_eq_iff {u v : w.BfzVertex} (h : 0 < v.level) :
    v.predecessor = u ↔ u.successor = some v := by
  rw [BfzVertex.ext_iff, successor_eq_some_iff]
  simp only [predecessor]
  rw [eq_comm (a := v.color)]
  exact and_congr_right (fun _ ↦ by omega)

/-- Internal vertices on a colour are exchangeable. -/
def IsExchangeable (v : w.BfzVertex) : Prop :=
  0 < v.level ∧ v.level < w.bfzColorCount v.color

/-- An exchangeable vertex has level strictly between the two boundaries. -/
@[simp]
theorem isExchangeable_iff (v : w.BfzVertex) :
    v.IsExchangeable ↔ 0 < v.level ∧ v.level < w.bfzColorCount v.color :=
  Iff.rfl

/-- An exchangeable vertex belongs to the actual word. -/
theorem IsExchangeable.level_pos {v : w.BfzVertex} (h : v.IsExchangeable) : 0 < v.level :=
  h.1

/-- Exchangeability requires a genuine word letter and a genuine successor. -/
theorem isExchangeable_iff_successor_ne_none (v : w.BfzVertex) :
    v.IsExchangeable ↔ 0 < v.level ∧ v.successor ≠ none := by
  rw [ne_eq, successor_eq_none_iff, isExchangeable_iff]
  have := v.level_le
  omega

instance (v : w.BfzVertex) : Decidable v.IsExchangeable :=
  inferInstanceAs (Decidable (0 < v.level ∧ v.level < w.bfzColorCount v.color))

end BfzVertex

/-- The column index type of the extended BFZ exchange matrix. -/
abbrev BfzExchangeable (w : List (I ⊕ I)) := {v : w.BfzVertex // v.IsExchangeable}

/-- The canonical embedding of exchangeable vertices into all vertices of a double word. -/
def bfzExchangeableEmb (w : List (I ⊕ I)) : w.BfzExchangeable ↪ w.BfzVertex :=
  Function.Embedding.subtype _

@[simp]
theorem bfzExchangeableEmb_apply (w : List (I ⊕ I)) (v : w.BfzExchangeable) :
    w.bfzExchangeableEmb v = v.val :=
  (rfl)

/-- The prefix length distinguishes exchangeable vertices. -/
theorem bfzExchangeable_wordPrefix_length_injective (w : List (I ⊕ I)) :
    Function.Injective (fun v : w.BfzExchangeable ↦ v.val.wordPrefix.length) :=
  fun u _ h ↦ Subtype.ext (BfzVertex.eq_of_wordPrefix_length_eq u.property.level_pos h)

noncomputable instance (w : List (I ⊕ I)) : Fintype w.BfzExchangeable :=
  Fintype.ofInjective
    (fun v ↦ (⟨v.val.wordPrefix.length, Nat.lt_succ_of_le v.val.wordPrefix_isPrefix.length_le⟩ :
      Fin (w.length + 1)))
    (fun _ _ h ↦ bfzExchangeable_wordPrefix_length_injective w (congrArg Fin.val h))

/-- The empty double word has no exchangeable vertices. -/
instance : IsEmpty (([] : List (I ⊕ I)).BfzExchangeable) :=
  ⟨fun v ↦ by simpa using v.property⟩

end List
