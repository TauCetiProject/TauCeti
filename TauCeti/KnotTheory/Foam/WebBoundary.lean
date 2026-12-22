/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-!
# Signed boundaries for labelled webs

Boundary words record strand labels and orientations in their horizontal order.
They are shared by raw web expressions and their monoidal diagram presentation.
`WebBoundary.Port` selects positions of a given direction, with equivalences for concatenated
words and for the two positions of a cup or cap.
-/

public section

universe u

namespace TauCeti

/-- An ordered word of strand labels and directions; `true` means upward. -/
abbrev WebBoundary (Λ : Type u) := List (Λ × Bool)

variable {Λ : Type u}

namespace WebBoundary

/-- The positions of a boundary word whose strands have direction `b`; `true` is upward. -/
abbrev Port (s : WebBoundary Λ) (b : Bool) : Type := {i : Fin s.length // s[i].2 = b}

instance isEmpty_port_nil (b : Bool) : IsEmpty (Port ([] : WebBoundary Λ) b) :=
  ⟨fun p ↦ p.val.elim0⟩

/-- The positions of a concatenated word are those of its two parts. -/
def portAppendEquiv (s s' : WebBoundary Λ) (b : Bool) :
    Port (s ++ s') b ≃ Port s b ⊕ Port s' b :=
  (Equiv.subtypeEquiv ((finCongr List.length_append).trans finSumFinEquiv.symm)
    (q := fun i ↦ Sum.elim (fun j : Fin s.length ↦ s[j].2 = b)
      (fun j : Fin s'.length ↦ s'[j].2 = b) i) fun i ↦ by
    obtain ⟨j, rfl⟩ := ((finCongr List.length_append).trans finSumFinEquiv.symm).symm.surjective i
    rcases j with j | j <;> simp [List.getElem_append_left, List.getElem_append_right]).trans
    Equiv.subtypeSum

/-- A port from the left word retains its index in the concatenation. -/
@[simp] theorem val_val_portAppendEquiv_symm_inl {s s' : WebBoundary Λ} {b : Bool}
    (p : Port s b) :
    ((portAppendEquiv s s' b).symm (Sum.inl p)).val.val = p.val.val := (rfl)

/-- A port from the right word is shifted by the length of the left word. -/
@[simp] theorem val_val_portAppendEquiv_symm_inr {s s' : WebBoundary Λ} {b : Bool}
    (p : Port s' b) :
    ((portAppendEquiv s s' b).symm (Sum.inr p)).val.val = s.length + p.val.val := (rfl)

-- These lookup lemmas are not simp lemmas: the index simp lemmas above already reduce them.
theorem getElem_portAppendEquiv_symm_inl {s s' : WebBoundary Λ} {b : Bool}
    (p : Port s b) :
    (s ++ s')[((portAppendEquiv s s' b).symm (Sum.inl p)).val.val] = s[p.val.val] := by
  simp only [val_val_portAppendEquiv_symm_inl, List.getElem_append_left p.val.isLt]

theorem getElem_portAppendEquiv_symm_inr {s s' : WebBoundary Λ} {b : Bool}
    (p : Port s' b) :
    (s ++ s')[((portAppendEquiv s s' b).symm (Sum.inr p)).val.val] = s'[p.val.val] := by
  simp only [val_val_portAppendEquiv_symm_inr, List.getElem_append_right,
    Nat.le_add_right, Nat.add_sub_cancel_left]

/-- The two positions of the boundary word `[(a, b), (a, !b)]` of a cup or cap carry the same
label and opposite directions. -/
theorem getElem_cupWord_rev (a : Λ) (b : Bool) (i : Fin 2) :
    ([(a, b), (a, !b)] : WebBoundary Λ)[i.rev] =
      (a, !([(a, b), (a, !b)] : WebBoundary Λ)[i].2) := by
  fin_cases i <;> simp

/-- Both positions of the boundary word of a cup or cap are labelled `a`. -/
theorem getElem_cupWord_fst (a : Λ) (b : Bool) (i : Fin 2) :
    ([(a, b), (a, !b)] : WebBoundary Λ)[i].1 = a := by
  fin_cases i <;> rfl

/-- The word `[(a, b), (a, !b)]` has at most one position of each direction. -/
instance subsingleton_port_cupWord (a : Λ) (b c : Bool) :
    Subsingleton (Port ([(a, b), (a, !b)] : WebBoundary Λ) c) :=
  ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ Subtype.ext <| by
    by_contra hne
    have key : ∀ i j : Fin 2, i ≠ j → j = i.rev := by decide
    rw [key i j hne, getElem_cupWord_rev] at hj
    rw [hi] at hj
    simp at hj⟩

/-- Reversing the two positions of `[(a, b), (a, !b)]` exchanges its two directions. -/
def cupPortEquiv (a : Λ) (b : Bool) :
    Port ([(a, b), (a, !b)] : WebBoundary Λ) false ≃
      Port ([(a, b), (a, !b)] : WebBoundary Λ) true :=
  Equiv.subtypeEquiv (Fin.revPerm : Equiv.Perm (Fin 2)) fun i ↦ by
    rw [Fin.revPerm_apply, getElem_cupWord_rev]
    cases ([(a, b), (a, !b)] : WebBoundary Λ)[i].2 <;> simp

instance isEmpty_port_false_of_upward (a b : Λ) :
    IsEmpty (Port ([(a, true), (b, true)] : WebBoundary Λ) false) :=
  ⟨fun p ↦ by fin_cases p⟩

instance isEmpty_port_false_singleton (c : Λ) :
    IsEmpty (Port ([(c, true)] : WebBoundary Λ) false) :=
  ⟨fun p ↦ by fin_cases p⟩

instance instUniquePortTrueSingleton (c : Λ) :
    Unique (Port ([(c, true)] : WebBoundary Λ) true) where
  default := ⟨0, rfl⟩
  uniq _ := Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)

end WebBoundary

end TauCeti
