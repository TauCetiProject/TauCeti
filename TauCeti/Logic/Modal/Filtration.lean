/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Semantics
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Filtrations of Kripke models

A filtration identifies worlds satisfying the same formulas in a set `Φ`. The accessibility
relation on the quotient can vary, subject to two conditions. It must retain each original
arrow and respect the obligations imposed by boxed formulas in `Φ`.

* `TauCeti.Modal.sat_filtration_iff` proves that all such relations preserve the truth
  of formulas in `Φ` when `Φ` is closed under subformulas.
* `TauCeti.Modal.card_quotient_agreeSetoid_le` bounds the number of classes for finite `Φ`
  by counting possible subsets of true formulas. This bound needs no closure assumption.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 5.1, 5.2 and 5.4,
  Theorem 5.5 and Proposition 5.12, pp. 78–85. There is no separate diamond
  clause here since possibility abbreviates a formula in necessity and negation.
-/

public section

namespace TauCeti.Modal

open Formula

variable {α W : Type*}

/-- A set of formulas closed under taking immediate subformulas. -/
structure IsSubformulaClosed (Φ : Set (Formula α)) : Prop where
  /-- Both arguments of an implication belong to the set. -/
  of_imp_mem : ∀ {φ ψ}, imp φ ψ ∈ Φ → φ ∈ Φ ∧ ψ ∈ Φ
  /-- The argument of a necessity belongs to the set. -/
  of_box_mem : ∀ {φ}, box φ ∈ Φ → φ ∈ Φ

/-- The subformulas of a single formula form a subformula-closed set. -/
theorem Formula.isSubformulaClosed_subformulas [DecidableEq α] (φ : Formula α) :
    IsSubformulaClosed (φ.subformulas : Set (Formula α)) where
  of_imp_mem h := ⟨mem_subformulas_of_imp_mem_left h, mem_subformulas_of_imp_mem_right h⟩
  of_box_mem h := mem_subformulas_of_box_mem h

variable (R : W → W → Prop) (V : α → Set W) (Φ : Set (Formula α))

/-- Worlds are identified when they agree on the truth of all formulas in `Φ`. -/
def agreeSetoid : Setoid W :=
  Setoid.ker fun x => {φ : Φ | Sat R V x φ}

/-- A variable is true at a class if it is true at some member of the class. -/
def filtrationVal (p : α) : Set (Quotient (agreeSetoid R V Φ)) :=
  Quotient.mk _ '' V p

/-- The accessibility relation on a filtration through `Φ`. -/
structure IsFiltration
    (R' : Quotient (agreeSetoid R V Φ) → Quotient (agreeSetoid R V Φ) → Prop) : Prop where
  /-- Each original arrow descends to an arrow on classes. -/
  map_rel : ∀ {x y}, R x y → R' (Quotient.mk _ x) (Quotient.mk _ y)
  /-- Boxed formulas in `Φ` constrain every successor of their class. -/
  sat_of_box : ∀ {x y φ}, R' (Quotient.mk _ x) (Quotient.mk _ y) →
    box φ ∈ Φ → Sat R V x (box φ) → Sat R V y φ

/-- A finite set of formulas gives at most one class per subset of true formulas. -/
theorem card_quotient_agreeSetoid_le {Φ : Set (Formula α)} (hΦ : Φ.Finite) :
    Finite (Quotient (agreeSetoid R V Φ)) ∧
      Nat.card (Quotient (agreeSetoid R V Φ)) ≤ 2 ^ Φ.ncard := by
  let := hΦ.fintype
  have hi := Setoid.kerLift_injective fun x => {φ : Φ | Sat R V x φ}
  refine ⟨Finite.of_injective _ hi, (Nat.card_le_card_of_injective _ hi).trans_eq ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

variable {R V Φ}

/-- Two quotient classes coincide exactly when the representatives agree on `Φ`. -/
theorem agreeSetoid_mk_eq_iff {x y : W} :
    Quotient.mk (agreeSetoid R V Φ) x = Quotient.mk _ y ↔
      ∀ φ ∈ Φ, (Sat R V x φ ↔ Sat R V y φ) := by
  simp only [Quotient.eq, agreeSetoid, Setoid.ker_def, Set.ext_iff, Set.mem_ofPred_eq,
    Subtype.forall]

/-- Membership in the filtered valuation is witnessed by a representative, whether
or not `var p` belongs to `Φ`. -/
theorem mem_filtrationVal_iff {p : α} {q : Quotient (agreeSetoid R V Φ)} :
    q ∈ filtrationVal R V Φ p ↔ ∃ x ∈ V p, Quotient.mk _ x = q :=
  Set.mem_image _ _ _

/-- For a variable in `Φ`, the valuation at a class can be read at any representative. -/
theorem mem_filtrationVal_iff_of_mem {p : α} (hp : var p ∈ Φ) (x : W) :
    Quotient.mk _ x ∈ filtrationVal R V Φ p ↔ x ∈ V p := by
  rw [mem_filtrationVal_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h := agreeSetoid_mk_eq_iff.mp hxy _ hp
    simp only [sat_var] at h
    exact h.mp hy
  · exact fun h => ⟨x, h, rfl⟩

/-- The filtration theorem. Truth of each formula in a subformula-closed set is preserved
and reflected by the quotient map, for every filtration through that set. -/
theorem sat_filtration_iff (hΦ : IsSubformulaClosed Φ)
    {R' : Quotient (agreeSetoid R V Φ) → Quotient (agreeSetoid R V Φ) → Prop}
    (hR' : IsFiltration R V Φ R') {φ : Formula α} (hφ : φ ∈ Φ) (x : W) :
    Sat R' (filtrationVal R V Φ) (Quotient.mk _ x) φ ↔ Sat R V x φ := by
  induction φ generalizing x with
  | var p => simp only [sat_var, mem_filtrationVal_iff_of_mem hφ]
  | bot => simp only [not_sat_bot]
  | imp φ ψ ihφ ihψ =>
    obtain ⟨h₁, h₂⟩ := hΦ.of_imp_mem hφ
    simp only [sat_imp, ihφ h₁, ihψ h₂]
  | box φ ih =>
    have h := ih (hΦ.of_box_mem hφ)
    rw [sat_box]
    constructor
    · exact fun h' => (sat_box R V x φ).mpr fun y hxy =>
        (h y).mp (h' _ (hR'.map_rel hxy))
    · intro hx q
      induction q using Quotient.inductionOn with
      | _ y => exact fun hxy => (h y).mpr (hR'.sat_of_box hxy hφ hx)

end TauCeti.Modal
