/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.FrameFiltration
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Regression examples: filtrations of `<` on `ℕ`

These examples filter one infinite transitive model from a downstream module, through public
statements only. The worlds are the natural numbers, `R` is `<`, the variable `p` is true at the
even numbers, and `Φ` is the set of the four subformulas `□p → □□p`, `□p`, `□□p` and `p` of
the formula 4.

* Every number has an odd number above it, so `□p` and `□□p` are false everywhere and two
  numbers agree on `Φ` exactly when they have the same parity: there are exactly two classes,
  well within the bound `2 ^ 4 = 16`.
* The finest filtration, the image of `<` under the quotient map, relates every pair of
  classes, since any two parities occur in either order.
* Lemmon's filtration also relates every pair of classes, since no boxed formula of `Φ` is true
  at any world. So the two filtrations coincide on this model.
* Both filtrations are reflexive although `<` is irreflexive: a filtration of a model need not
  keep the failure of a frame condition. The filtered model, a two-world universal frame with
  `p` true at one world, still validates `□p → □□p` at both classes, as the filtration theorem
  requires.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 5.2, 5.4 and 5.7, Theorem 5.5,
  Proposition 5.12 and Theorem 5.18.
-/

public section

namespace TauCeti.Examples.ModalFiltration

open TauCeti.Modal Formula

variable {α : Type*} (p : α)

/-! ### The model and its truth values -/

/-- The valuation making every variable true exactly at the even numbers. -/
abbrev evens : α → Set ℕ := fun _ => {m | Even m}

/-- `□p` is false at every number `n`, since `2 * n + 1` is an odd successor. -/
theorem not_sat_box (n : ℕ) : ¬Sat (· < ·) evens n (box (var p)) := by
  simp only [sat_box, sat_var, Set.mem_ofPred_eq, not_forall]
  exact ⟨2 * n + 1, by omega, by simp⟩

/-- `□□p` is false at every number `n`, since `n + 1` is a successor at which `□p` is false. -/
theorem not_sat_box_box (n : ℕ) : ¬Sat (· < ·) evens n (box (box (var p))) :=
  fun h => not_sat_box p (n + 1) ((sat_box _ _ _ _).mp h _ (Nat.lt_succ_self n))

variable [DecidableEq α]

/-- The set `Φ` of subformulas of the formula 4, `□p → □□p`. -/
abbrev subformulasFour : Set (Formula α) := ↑(imp (box (var p)) (box (box (var p)))).subformulas

/-- The classes of numbers agreeing on `Φ`, the worlds of every filtration through `Φ`. -/
abbrev Classes : Type := Quotient (agreeSetoid (· < ·) evens (subformulasFour p))

-- `Φ` has four members, so the size bound for the number of classes is `2 ^ 4 = 16`.
example : (subformulasFour p).ncard = 4 := by
  simp [subformulasFour]

/-- Two numbers agree on `Φ` exactly when they have the same parity. -/
theorem mk_eq_mk_iff_even_iff {m n : ℕ} :
    Quotient.mk (agreeSetoid (· < ·) evens (subformulasFour p)) m = Quotient.mk _ n ↔
      (Even m ↔ Even n) := by
  rw [agreeSetoid_mk_eq_iff]
  simp [subformulasFour, -sat_box, not_sat_box, not_sat_box_box]

/-- `Φ` contains the argument of each of its boxes. -/
theorem mem_of_box_mem {φ : Formula α} (h : box φ ∈ (subformulasFour p)) :
    φ ∈ (subformulasFour p) :=
  mem_subformulas_of_box_mem h

/-! ### The classes -/

-- There are exactly two classes, the even and the odd numbers.
example : Nat.card (Classes p) = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨Quotient.mk _ 0, Quotient.mk _ 1, ?_, ?_⟩
  · simp
  · refine Set.eq_univ_of_forall fun a => ?_
    induction a using Quotient.inductionOn with
    | _ n =>
      rcases Nat.even_or_odd n with hn | hn
      · exact Or.inl ((mk_eq_mk_iff_even_iff p).mpr (by simp [hn]))
      · exact Or.inr ((mk_eq_mk_iff_even_iff p).mpr (by simp [Nat.not_even_iff_odd.mpr hn]))

/-! ### The finest and Lemmon's filtrations -/

/-- The finest filtration relates every pair of classes: `m` lies below `n + 2 * (m + 1)`, which
has the parity of `n`. -/
theorem relationMap_lt (a b : Classes p) :
    Relation.Map (· < ·) (Quotient.mk _) (Quotient.mk _) a b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ m n =>
    refine ⟨m, n + 2 * (m + 1), by omega, rfl, (mk_eq_mk_iff_even_iff p).mpr ?_⟩
    simp [Nat.even_add]

/-- Lemmon's filtration relates every pair of classes, since no box of `Φ` is true anywhere. -/
theorem lemmonFiltration_evens (a b : Classes p) :
    lemmonFiltration (· < ·) evens (subformulasFour p) a b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ m n =>
    rw [lemmonFiltration_mk_iff (mem_of_box_mem p)]
    intro φ hφ hm
    have h : φ = box (var p) ∨ φ = var p := by simpa [subformulasFour] using hφ
    rcases h with rfl | rfl
    · exact (not_sat_box_box p m hm).elim
    · exact (not_sat_box p m hm).elim

-- Both are filtrations through `Φ`: `Φ` contains the argument of each of its boxes, and `<` is
-- transitive.
example : IsFiltration (· < ·) evens (subformulasFour p)
    (Relation.Map (· < ·) (Quotient.mk _) (Quotient.mk _)) :=
  isFiltration_map (mem_of_box_mem p)

example : IsFiltration (· < ·) evens (subformulasFour p)
    (lemmonFiltration (· < ·) evens (subformulasFour p)) :=
  isFiltration_lemmonFiltration (mem_of_box_mem p) fun _ _ _ => Nat.lt_trans

-- On this model the two filtrations coincide.
example : Relation.Map (· < ·) (Quotient.mk _) (Quotient.mk _) =
    lemmonFiltration (· < ·) evens (subformulasFour p) := by
  funext a b
  exact propext ⟨fun _ => lemmonFiltration_evens p a b, fun _ => relationMap_lt p a b⟩

-- The filtrations are reflexive, although `<` is irreflexive.
example : ¬∀ n : ℕ, n < n := fun h => Nat.lt_irrefl 0 (h 0)

example (a : Classes p) :
    lemmonFiltration (· < ·) evens (subformulasFour p) a a :=
  lemmonFiltration_evens p a a

-- In the filtered model, `p` is true at the class of `0` and false at the class of `1` ...
example : Quotient.mk _ 0 ∈ filtrationVal (· < ·) evens (subformulasFour p) p := by
  rw [mem_filtrationVal_iff_of_mem (by simp [subformulasFour])]
  simp

example : Quotient.mk _ 1 ∉ filtrationVal (· < ·) evens (subformulasFour p) p := by
  rw [mem_filtrationVal_iff_of_mem (by simp [subformulasFour])]
  simp

-- ... and `□p → □□p` is true at every class, as at every number.
example (a : Classes p) :
    Sat (lemmonFiltration (· < ·) evens (subformulasFour p))
      (filtrationVal (· < ·) evens (subformulasFour p)) a
      (imp (box (var p)) (box (box (var p)))) := by
  induction a using Quotient.inductionOn with
  | _ n =>
    have hS := isFiltration_lemmonFiltration (R := (· < ·)) (V := evens) (mem_of_box_mem p)
      fun _ _ _ => Nat.lt_trans
    exact (sat_filtration_iff (isSubformulaClosed_subformulas _) hS (mem_subformulas_self _)
      n).mpr ((sat_imp _ _ _ _ _).mpr fun h => (not_sat_box p n h).elim)

end TauCeti.Examples.ModalFiltration
