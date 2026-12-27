/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Logic.Modal.Soundness

/-!
# Regression examples: subformulas, tautological instances and derivations in K

These examples exercise the syntax and the Hilbert system of normal modal logic from a
downstream module, through public statements only. Conjunction and disjunction are not
primitive: `φ ∧ ψ` is written out as `¬(φ → ¬ψ)` and `φ ∨ ψ` as `¬φ → ψ`.

* `□p → p` has three subformulas, `◇p → □◇p` has seven, and `p → p` has two, since repeated
  subformulas are counted once;
* `□p → □p` and `¬¬□p → □p` are tautological instances, while `□p → p` and `□(p → p)` are not,
  because boxed formulas are atoms for `boolEval`;
* the theorems `□(p ∧ q) → □p`, `◇(p ∨ q) → ◇p ∨ ◇q` and `¬◇⊥` of K, each derived directly
  from tautological instances, distribution, modus ponens and necessitation;
* soundness on the one-world frame without arrows shows that K does not prove `□p → p`, and
  soundness on the frame `0 → 1` with `p` true only at `0` shows that `□p` is not derivable
  from the hypothesis `p`: necessitation does not apply to hypotheses.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 1.1–1.3 and 3.1–3.3, 3.36, and
  Proposition 3.6.
-/

open TauCeti.Modal Formula

variable {α : Type*} (p q : α)

/-! ### Subformulas -/

-- `□p → p` has the three subformulas `□p → p`, `□p` and `p`.
example [DecidableEq α] : (imp (box (var p)) (var p)).subformulas.card = 3 := by
  simp

-- `◇p → □◇p` has seven subformulas: `◇p` contributes `◇p`, `□(p → ⊥)`, `p → ⊥`, `p` and `⊥`.
example [DecidableEq α] : (imp (var p).dia (box (var p).dia)).subformulas.card = 7 := by
  simp [neg_def, dia_def]

-- `p → p` has two subformulas, not three.
example [DecidableEq α] : (imp (var p) (var p)).subformulas.card = 2 := by
  simp

/-! ### Tautological instances -/

-- `□p → □p` is a tautological instance.
example : IsTautology (imp (box (var p)) (box (var p))) :=
  isTautology_iff.mpr fun v => by simp

-- `¬¬□p → □p` is a tautological instance.
example : IsTautology (imp (box (var p)).neg.neg (box (var p))) :=
  isTautology_iff.mpr fun v => by simp

-- `□p → p` is not: give `□p` the value true and `p` the value false.
example : ¬IsTautology (imp (box (var p)) (var p)) := fun h => by
  simpa using isTautology_iff.mp h (fun φ => φ = box (var p))

-- `□(p → p)` is an atom for `boolEval`, so it is not a tautological instance ...
example : ¬IsTautology (box (imp (var p) (var p))) := fun h => by
  simpa using isTautology_iff.mp h (fun _ => False)

-- ... although it is a theorem of K, by necessitation.
example : Proves (ModalSystem.K.axioms : Set (Formula α)) (box (imp (var p) (var p))) :=
  .nec (.taut <| isTautology_iff.mpr fun v => by simp)

/-! ### Three theorems of K -/

-- `□(p ∧ q) → □p`: necessitate the tautology `p ∧ q → p` and distribute.
example : Proves (ModalSystem.K.axioms : Set (Formula α))
    (imp (box (imp (var p) (var q).neg).neg) (box (var p))) :=
  .mp (.distrib _ _) (.nec (.taut <| isTautology_iff.mpr fun v => by simp; tauto))

-- `◇(p ∨ q) → ◇p ∨ ◇q`. Necessitate the tautology `¬p → (¬q → ¬(p ∨ q))`, distribute twice to
-- get `□¬p → (□¬q → □¬(p ∨ q))`, and conclude by propositional reasoning on the boxed atoms.
example : Proves (ModalSystem.K.axioms : Set (Formula α))
    (imp (imp (var p).neg (var q)).dia (imp (var p).dia.neg (var q).dia)) := by
  have h₁ : Proves (ModalSystem.K.axioms : Set (Formula α))
      (imp (var p).neg (imp (var q).neg (imp (var p).neg (var q)).neg)) :=
    .taut <| isTautology_iff.mpr fun v => by simp; tauto
  have h₂ := Proves.mp (.distrib _ _) h₁.nec
  have h₃ := Proves.distrib (Ax := ModalSystem.K.axioms) (var q).neg (imp (var p).neg (var q)).neg
  refine Proves.of_boolEval (l := [_, _]) (List.forall_mem_cons.mpr ⟨h₂,
    List.forall_mem_singleton.mpr h₃⟩) fun v hv => ?_
  simp only [List.forall_mem_cons, boolEval_imp, boolEval_box,
    boolEval_dia, boolEval_neg] at hv ⊢
  tauto

-- `¬◇⊥`: necessitate the tautology `¬⊥` and introduce a double negation.
example : Proves (ModalSystem.K.axioms : Set (Formula α)) (bot : Formula α).dia.neg := by
  have h : Proves (ModalSystem.K.axioms : Set (Formula α)) (box (bot : Formula α).neg) :=
    .nec (.taut <| isTautology_iff.mpr fun v => by simp)
  exact .mp (.taut <| isTautology_iff.mpr fun v => by simp) h

/-! ### What K does not prove -/

-- The one-world frame without arrows, with `p` false, refutes `□p → p` ...
example : ¬Sat (fun _ _ : Unit => False) (fun _ => ∅) () (imp (box (var p)) (var p)) := by
  simp

-- ... so K does not prove `□p → p`, by soundness.
example : ¬Proves (ModalSystem.K.axioms : Set (Formula α)) (imp (box (var p)) (var p)) :=
    fun h => by
  have := (frameValid_iff _).mp (h.frameValid (R := fun _ _ : Unit => False) (by simp))
    (fun _ => ∅) ()
  simp at this

-- On the frame `0 → 1` with `p` true only at `0`, the formula `p` holds at `0` and `□p` fails,
-- so `□p` is not derivable from the hypothesis `p`.
example : ¬Derives ModalSystem.K.axioms {var p} (box (var p)) := fun h => by
  have := entails_iff.mp (ModalSystem.entails_of_derives _ h) (ULift Bool)
    (fun x y => x.down = false ∧ y.down) (ModalSystem.frameClass_K _ _)
    (fun _ => {⟨false⟩}) ⟨false⟩ (by simp)
  simpa using (sat_box _ _ _ _).mp this ⟨true⟩ ⟨rfl, rfl⟩
