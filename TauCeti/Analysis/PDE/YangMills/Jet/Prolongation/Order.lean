/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Leaders
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Order of elimination of prolonged leaders

Compare the total order, then put temporal rows first. Within each group
compare the number of derivatives along its distinguished axis. This order
retains the possible same-order coupling from temporal to spatial leaders.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Finsupp

variable {σ α β V : Type*} {m : ℕ} (p : σ)

/-- Rows with the same multi-index and sector have equal rank, independently
of their field component. -/
@[expose] def rank : Row σ α β m → ℕ ×ₗ ℕ ×ₗ ℕ
  | .inl (_, I) => toLex (I.val.degree, toLex (0, I.val p))
  | .inr (_, I) => toLex (I.val.degree, toLex (1, I.val none))

/-- Total derivative order has priority over every tie-breaking count. -/
theorem rank_lt_of_degree_lt {i j : Row σ α β m}
    (h : (label j).2.val.degree < (label i).2.val.degree) : rank p j < rank p i := by
  rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases j with ⟨_, _⟩ | ⟨_, _⟩ <;>
    exact Prod.Lex.left _ _ (by simpa using h)

/-- A slot is free or its leader is available strictly before the current row. -/
@[expose] def Earlier (i : Row σ α β m) (s : Slot σ α β (m + 2)) : Prop :=
  ∀ j, leader p j = s → rank p j < rank p i

variable {p}

/-- Jets assembled from the same free data agree on every earlier slot. -/
theorem Earlier.fill_eq {i : Row σ α β m} {s : Slot σ α β (m + 2)} (hs : Earlier p i s)
    (y : Free p α β m → V) {z w : Row σ α β m → V}
    (h : ∀ j, rank p j < rank p i → z j = w j) :
    fill p y z s = fill p y w s := by
  obtain ⟨j | t, rfl⟩ := (splitSlot p).surjective s
  · rw [splitSlot_inl] at hs ⊢
    rw [fill_leader, fill_leader]
    exact h j (hs j rfl)
  rw [splitSlot_inr, fill_free, fill_free]

variable (p)

/-- All strictly lower field orders are available. -/
theorem earlier_of_degree_lt {i : Row σ α β m} {s : Slot σ α β (m + 2)}
    (h : s.2.val.degree < (label i).2.val.degree + 2) : Earlier p i s := by
  rintro j rfl
  rw [degree_leader] at h
  exact rank_lt_of_degree_lt p (Nat.lt_of_add_lt_add_right h)

private theorem degree_eq_of_shift_eq {I J : Multi σ m} {u k l : σ}
    (he : shift J u u = shift I k l) : J.val.degree = I.val.degree := by
  have hd := congrArg (fun K ↦ K.val.degree) he
  simpa using hd

private theorem count_lt_of_shift_eq {I J : Multi σ m} {u k l : σ}
    (he : shift J u u = shift I k l) (h : ¬(k = u ∧ l = u)) :
    J.val u < I.val u := by
  classical
  have hc := congrArg (fun K ↦ K.val u) he
  simp only [shift, add_apply, single_apply, ↓reduceIte] at hc
  split_ifs at hc <;> simp_all <;> omega

variable (a : α) (b : β) (k l : Option σ)

/-- Only the double `p` derivative of a temporal component can contribute
a new temporal leader to a temporal row. -/
theorem earlier_inl_inl (I : Multi σ m) (c : α) (h : ¬(k = some p ∧ l = some p)) :
    Earlier p (.inl (a, I) : Row σ α β m) (.inl c, shift (spatial I) k l) := by
  rintro (⟨d, J⟩ | ⟨d, J⟩) he
  · rw [leader_inl] at he
    have hj : shift (spatial J) (some p) (some p) = shift (spatial I) k l :=
      congrArg Prod.snd he
    have hd : J.val.degree = I.val.degree := by simpa using degree_eq_of_shift_eq hj
    have hc : J.val p < I.val p := by simpa using count_lt_of_shift_eq hj h
    simp only [rank, hd]
    exact Prod.Lex.right _ (Prod.Lex.right _ hc)
  simp [leader_inr] at he

/-- The only possible spatial-component leaders in a temporal row would
require two time derivatives. Their coefficients must vanish. -/
theorem earlier_inl_inr (I : Multi σ m) (h : ¬(k = none ∧ l = none)) :
    Earlier p (.inl (a, I)) (.inr b, shift (spatial I) k l) := by
  rintro (⟨d, J⟩ | ⟨d, J⟩) he
  · simp [leader_inl] at he
  rw [leader_inr] at he
  have hj : shift J none none = shift (spatial I) k l := congrArg Prod.snd he
  have hc := count_lt_of_shift_eq hj h
  simp at hc

/-- A same-order temporal leader precedes every spatial row. -/
theorem earlier_inr_inl (I : Multi (Option σ) m) :
    Earlier p (.inr (b, I)) (.inl a, shift I k l) := by
  rintro (⟨d, J⟩ | ⟨d, J⟩) he
  · rw [leader_inl] at he
    have hj : shift (spatial J) (some p) (some p) = shift I k l := congrArg Prod.snd he
    have hd : J.val.degree = I.val.degree := by simpa using degree_eq_of_shift_eq hj
    simp only [rank, hd]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ Nat.zero_lt_one)
  simp [leader_inr] at he

/-- Only the double time derivative contributes to the current spatial block. -/
theorem earlier_inr_inr (I : Multi (Option σ) m) (c : β) (h : ¬(k = none ∧ l = none)) :
    Earlier p (.inr (b, I) : Row σ α β m) (.inr c, shift I k l) := by
  rintro (⟨d, J⟩ | ⟨d, J⟩) he
  · simp [leader_inl] at he
  rw [leader_inr] at he
  have hj : shift J none none = shift I k l := congrArg Prod.snd he
  have hd := degree_eq_of_shift_eq hj
  simp only [rank, hd]
  exact Prod.Lex.right _ (Prod.Lex.right _ (count_lt_of_shift_eq hj h))

end TauCeti.YangMillsJet.Prolongation
