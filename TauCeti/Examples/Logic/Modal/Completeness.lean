/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Completeness

/-!
# Regression examples: consistency and completeness

These examples exercise maximal consistent sets and strong completeness from a downstream module,
through public statements only. Throughout, `p` is a variable.

* **Theories of worlds.** By soundness, the formulas true at a world of a model form a maximal
  consistent set for any extra axioms true at every world of the model
  (`isMaxConsistent_setOf_sat`), and so for K at every world of every model.
* **Modal inconsistency.** The set `{□p, ◇¬p}` is not refuted by tautological reasoning alone,
  since `□p` and `□¬¬p` are distinct atoms for `boolEval`, but it is inconsistent in K: the rule
  rk applied to the tautology `p → ¬¬p` gives `□p → □¬¬p`, and `◇¬p` is `¬□¬¬p`.
* **Special cases of completeness.** For the empty set of Geach parameters,
  `derives_geachSystemAxioms_iff` is the strong completeness of K over all frames, and for the
  empty set of hypotheses it is weak completeness. Every equivalence relation satisfies the frame
  conditions of each of the six systems, so every theorem of K, T, K4, S4 or KTB is a theorem of
  S5.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorem 3.31, Definition 3.39, Definition 4.1
  and Theorem 4.17.
* James Garson, *Modal Logic*, Stanford Encyclopedia of Philosophy, revision of 23 January 2023,
  §9, for the completeness of the Geach systems.
-/

public section

namespace TauCeti.Examples.ModalCompleteness

universe u

open TauCeti.Modal Formula

variable {α : Type u} (p : α)

/-! ### Theories of worlds and modal inconsistency -/

-- By soundness, the formulas true at a world of a model form a maximal consistent set, for any
-- extra axioms true at every world of the model. For K the hypothesis is vacuous, so this holds at
-- every world of every model.
example {W : Type*} (R : W → W → Prop) (V : α → Set W) (w : W) :
    IsMaxConsistent ModalSystem.K.axioms {φ | Sat R V w φ} :=
  isMaxConsistent_setOf_sat (by simp) w

-- The set `{□p, ◇¬p}` is not refuted by tautological reasoning alone: the formula
-- `□p → (◇¬p → ⊥)`, which would derive `⊥` from it, is not a tautological instance, since making
-- the atom `□p` true and the distinct atom `□¬¬p` false refutes it ...
example : ¬IsTautology (imp (box (var p)) (imp (var p).neg.dia bot)) := fun h => by
  simpa [dia_def, neg_def] using isTautology_iff.mp h (· = box (var p))

-- ... but it is inconsistent in K: rk applied to the tautology `p → ¬¬p` gives `□p → □¬¬p`, and
-- `◇¬p` is `¬□¬¬p`.
example : ¬Consistent ModalSystem.K.axioms {box (var p), (var p).neg.dia} := by
  rw [consistent_iff, not_not]
  have hrk : Proves ModalSystem.K.axioms (imp (box (var p)) (box (var p).neg.neg)) :=
    (Proves.imp_neg_neg _).box_imp_box
  have hn : Derives ModalSystem.K.axioms {box (var p), (var p).neg.dia}
      (imp (box (var p).neg.neg) bot) := by
    rw [← neg_def, ← dia_def]
    exact .of_mem (by simp)
  exact hn.mp (hrk.derives.mp (.of_mem (by simp)))

/-! ### Special cases of completeness -/

-- For the empty set of Geach parameters, strong completeness of Geach systems is the strong
-- completeness of K over all frames ...
example (Γ : Set (Formula α)) (φ : Formula α) :
    Derives ModalSystem.K.axioms Γ φ ↔ Entails (fun _ _ => True) Γ φ := by
  simpa using derives_geachSystemAxioms_iff (∅ : Set (ℕ × ℕ × ℕ × ℕ)) Γ φ

-- ... and for the empty set of hypotheses it is weak completeness: the theorems of a Geach
-- system are the formulas valid on every frame convergent for each of its parameter tuples.
example (S : Set (ℕ × ℕ × ℕ × ℕ)) (φ : Formula α) :
    Proves (geachSystemAxioms S) φ ↔ ∀ (X : Type u) (R : X → X → Prop),
      (∀ t ∈ S, Convergent t.1 t.2.1 t.2.2.1 t.2.2.2 R) → FrameValid R φ := by
  rw [← derives_empty_iff, derives_geachSystemAxioms_iff, entails_empty_iff]

-- Every equivalence relation lies in the frame class of each of the six systems, so by soundness
-- and completeness S5 proves every theorem of each of them.
example (L : ModalSystem) {φ : Formula α} (h : Proves L.axioms φ) :
    Proves ModalSystem.S5.axioms φ :=
  (ModalSystem.S5.proves_iff_forall_frameValid φ).mpr fun X R hR =>
    (L.proves_iff_forall_frameValid φ).mp h X R
      (L.frameClass_of_equivalence ((ModalSystem.frameClass_S5 X R).mp hR))

end TauCeti.Examples.ModalCompleteness
