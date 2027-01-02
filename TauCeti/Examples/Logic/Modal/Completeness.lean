/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Completeness

/-!
# Regression examples: consistency, the canonical model of K and completeness

These examples exercise maximal consistent sets, the canonical model and strong completeness from
a downstream module, through public statements only. Throughout, `p` is a variable.

* **Theories of worlds.** By soundness, the formulas true at a world of a model form a maximal
  consistent set for any extra axioms true at every world of the model
  (`isMaxConsistent_setOf_sat`), and so for K at every world of every model.
* **Modal inconsistency.** The set `{□p, ◇¬p}` is not refuted by tautological reasoning alone,
  since `□p` and `□¬¬p` are distinct atoms for `boolEval`, but it is inconsistent in K: the rule
  rk applied to the tautology `p → ¬¬p` gives `□p → □¬¬p`, and `◇¬p` is `¬□¬¬p`.
* **The canonical model of K is not reflexive.** The set `{□p, ¬p}` is true at the one-world
  frame without arrows with `p` false, so it is consistent in K, and a maximal consistent
  extension contains `□p` but not `p`, so it does not see itself. Over any type of variables,
  even an empty one, the formulas true at that world form a canonical world of K that contains
  `□⊥` and omits `⊥`, so it does not see itself either. Thus for K both the hypothesis and the
  conclusion of `convergent_canonicalRel` fail for the parameters `(0, 1, 0, 0)` of T: the
  instance `□⊥ → ⊥` of T is false on that frame.
* **Inconsistent axioms.** If the extra axioms prove `⊥` there are no maximal consistent sets, so
  the canonical frame is empty and the truth lemma holds vacuously. The canonical frame of K is
  not empty.
* **Special cases of completeness.** For the empty set of Geach parameters,
  `derives_geachSystemAxioms_iff` is the strong completeness of K over all frames, and for the
  empty set of hypotheses it is weak completeness. Every equivalence relation satisfies the frame
  conditions of each of the six systems, so every theorem of K, T, K4, S4 or KTB is a theorem of
  S5.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorem 3.31, Definition 3.39, Definition 4.1,
  Proposition 4.2, Theorem 4.3, Definition 4.11, Proposition 4.12 and Theorem 4.17.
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

/-! ### The canonical model of K -/

/-- Some canonical world of K contains `□p` and omits `p`. -/
theorem exists_box_mem_and_notMem :
    ∃ Γ : CanonicalWorld (ModalSystem.K.axioms : Set (Formula α)),
      box (var p) ∈ Γ.val ∧ var p ∉ Γ.val := by
  -- The set `{□p, ¬p}` is true at the one-world frame without arrows with `p` false, so it is
  -- consistent in K, and Lindenbaum's lemma extends it to a maximal consistent set.
  have hc : Consistent ModalSystem.K.axioms {box (var p), (var p).neg} := by
    refine consistent_iff.mpr fun h => ?_
    simpa using entails_iff.mp (ModalSystem.entails_of_derives _ h) PUnit (fun _ _ => False)
      (ModalSystem.frameClass_K _ _) (fun _ => ∅) PUnit.unit (by simp)
  obtain ⟨Δ, hsub, hΔ⟩ := exists_isMaxConsistent_of_consistent hc
  exact ⟨⟨Δ, hΔ⟩, hsub (by simp), hΔ.neg_mem_iff.mp (hsub (by simp))⟩

-- Such a world does not see itself.
example : ∃ Γ : CanonicalWorld (ModalSystem.K.axioms : Set (Formula α)),
    box (var p) ∈ Γ.val ∧ ¬canonicalRel _ Γ Γ :=
  (exists_box_mem_and_notMem p).imp fun _ h => ⟨h.1, fun hΓ => h.2 (canonicalRel_iff.mp hΓ _ h.1)⟩

-- Over any type of variables, even an empty one, the formulas true at the world of the one-world
-- frame without arrows form a canonical world of K that contains `□⊥` and omits `⊥`, so it does
-- not see itself either. So the canonical relation of K is not reflexive: it is not convergent
-- for the parameters `(0, 1, 0, 0)` of T ...
example : ¬Convergent 0 1 0 0 (canonicalRel (ModalSystem.K.axioms : Set (Formula α))) := by
  rw [convergent_iff_refl]
  intro h
  have hΓ := isMaxConsistent_setOf_sat (Ax := ModalSystem.K.axioms) (R := fun _ _ : Unit => False)
    (V := fun _ : α => ∅) (by simp) ()
  exact hΓ.consistent.bot_notMem (canonicalRel_iff.mp (h ⟨_, hΓ⟩) bot (by simp))

-- ... and, as `convergent_canonicalRel` requires, K does not prove every instance of T: by
-- soundness, `□⊥ → ⊥` is false on that frame.
example : ¬∀ φ ∈ (geachAxioms 0 1 0 0 : Set (Formula α)), Proves ModalSystem.K.axioms φ := by
  intro h
  have hT : imp (box bot) bot ∈ (geachAxioms 0 1 0 0 : Set (Formula α)) := by
    rw [geachAxioms_eq_axT]
    exact mem_axT.mpr ⟨bot, rfl⟩
  have hv := (h _ hT).frameValid (R := fun _ _ : Unit => False) (by simp)
  simpa using (frameValid_iff _).mp hv (fun _ => ∅) ()

-- If the extra axioms prove `⊥`, for instance if `⊥` is one of them, there are no maximal
-- consistent sets, so the canonical frame is empty and the truth lemma holds vacuously.
example : IsEmpty (CanonicalWorld ({bot} : Set (Formula α))) :=
  isEmpty_canonicalWorld_iff.mpr (.ax rfl)

-- K does not prove `⊥`, by soundness on the one-world frame, so its canonical frame is not empty.
example : Nonempty (CanonicalWorld (ModalSystem.K.axioms : Set (Formula α))) :=
  not_isEmpty_iff.mp fun h => by
    simpa using (frameValid_iff _).mp ((isEmpty_canonicalWorld_iff.mp h).frameValid
      (R := fun _ _ : Unit => False) (by simp)) (fun _ => ∅) ()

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
