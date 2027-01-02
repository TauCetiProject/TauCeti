/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Canonicity
public import TauCeti.Logic.Modal.Soundness

/-!
# Regression examples: canonical models of K, T, K4 and S5

These examples exercise the canonical model construction from a downstream module, through
public statements only. Throughout, `p` is a variable.

* **K.** The canonical relation is not reflexive. The set `{□p, ¬p}` is true at the one-world
  frame without arrows with `p` false, so it is consistent in K, and a maximal consistent
  extension contains `□p` but not `p`, so it does not see itself. Over any type of variables,
  even an empty one, the formulas true at that world form a canonical world of K that contains
  `□⊥` and omits `⊥`, so it does not see itself either. Thus for K both the hypothesis and the
  conclusion of `convergent_canonicalRel` fail for the parameters `(0, 1, 0, 0)` of T: the
  instance `□⊥ → ⊥` of T is false on that frame.
* **Inconsistent axioms.** If the extra axioms prove `⊥` there are no maximal consistent sets, so
  the canonical frame is empty and the truth lemma holds vacuously. The canonical frame of K is
  not empty.
* **T.** The canonical relation is reflexive, so every canonical world containing `□p` contains
  `p`. The canonical worlds containing `□p` are not closed under successors: T does not prove
  `□p → □□p` (the reflexive closure of the path `0 → 1 → 2` with `p` true at `0` and `1`
  refutes it at `0`), so some canonical world contains `□p` and sees a world omitting `□p`.
* **K4.** The canonical relation is transitive. K4 does not prove `□p → p` (the one-world frame
  without arrows is transitive and refutes it), so there are canonical worlds at which `□p → p`
  fails. These are exactly the worlds containing `□p` and omitting `p`, and none of them sees
  itself.
* **S5.** The canonical relation is an equivalence: two canonical worlds are related exactly when
  they contain the same boxed formulas. For every formula `φ`, the canonical worlds containing
  `□φ` are therefore closed under successors, and the canonical model restricted to them keeps
  the truth lemma.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Theorem 3.31, Definition 3.39, Definition 4.1,
  Proposition 4.2, Theorem 4.3, Definition 4.11, Proposition 4.12 and Theorem 4.16.
-/

public section

namespace TauCeti.Examples.ModalCanonical

open TauCeti.Modal Formula

variable {α : Type*} (p : α)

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

/-! ### The canonical model of T -/

-- The canonical relation of T is reflexive.
example (Γ : CanonicalWorld (axT : Set (Formula α))) : canonicalRel axT Γ Γ :=
  convergent_iff_refl.mp (convergent_canonicalRel fun _ hφ => .ax (by simpa using hφ)) Γ

-- So a canonical world of T containing `□p` contains `p`.
example (Γ : CanonicalWorld (axT : Set (Formula α))) (h : box (var p) ∈ Γ.val) :
    var p ∈ Γ.val :=
  canonicalRel_iff.mp
    (convergent_iff_refl.mp (convergent_canonicalRel fun _ hφ => .ax (by simpa using hφ)) Γ) _ h

-- The reflexive closure of the path `0 → 1 → 2`, with `p` true at `0` and `1`, refutes
-- `□p → □□p` at `0` ...
example : ¬Sat (fun i j : Fin 3 => i.val ≤ j.val ∧ j.val ≤ i.val + 1) (fun _ => {0, 1}) 0
    (imp (box (var p)) (box (box (var p)))) := by
  simp [Fin.forall_fin_succ]

-- ... so some canonical world of T contains `□p` and sees a world omitting `□p`.
example : ∃ Γ Δ : CanonicalWorld (axT : Set (Formula α)),
    box (var p) ∈ Γ.val ∧ canonicalRel axT Γ Δ ∧ box (var p) ∉ Δ.val := by
  have hn : ¬Proves (axT : Set (Formula α)) (imp (box (var p)) (box (box (var p)))) := by
    intro h
    have := (frameValid_iff _).mp (h.frameValid fun _ hψ =>
      frameValid_of_mem_axT (R := fun i j : Fin 3 => i.val ≤ j.val ∧ j.val ≤ i.val + 1)
        (fun i => ⟨le_rfl, Nat.le_succ _⟩) hψ) (fun _ => {0, 1}) 0
    simp [Fin.forall_fin_succ] at this
  obtain ⟨Γ, hφ⟩ := not_forall.mp (mt proves_iff_forall_canonicalWorld_mem.mpr hn)
  rw [Γ.property.imp_mem_iff, not_or, not_not] at hφ
  obtain ⟨Δ, hΔ⟩ := not_forall.mp (mt box_mem_iff_forall_canonicalRel.mpr hφ.2)
  exact ⟨Γ, Δ, hφ.1, not_imp.mp hΔ⟩

/-! ### The canonical model of K4 -/

-- The canonical relation of K4 is transitive.
example (Γ Δ Θ : CanonicalWorld (ax4 : Set (Formula α))) (h₁ : canonicalRel ax4 Γ Δ)
    (h₂ : canonicalRel ax4 Δ Θ) : canonicalRel ax4 Γ Θ :=
  convergent_iff_trans.mp (convergent_canonicalRel fun _ hφ => .ax (by simpa using hφ))
    Γ Δ Θ h₁ h₂

-- `□p → p` fails at a canonical world of K4 exactly when the world contains `□p` and omits `p`
-- ...
example (Γ : CanonicalWorld (ax4 : Set (Formula α))) :
    ¬Sat (canonicalRel ax4) (canonicalVal ax4) Γ (imp (box (var p)) (var p)) ↔
      box (var p) ∈ Γ.val ∧ var p ∉ Γ.val := by
  rw [sat_canonical_iff, Γ.property.imp_mem_iff, not_or, not_not]

-- ... and such a world does not see itself.
example (Γ : CanonicalWorld (ax4 : Set (Formula α))) (h : imp (box (var p)) (var p) ∉ Γ.val) :
    ¬canonicalRel ax4 Γ Γ := by
  rw [Γ.property.imp_mem_iff, not_or, not_not] at h
  exact fun hΓ => h.2 (canonicalRel_iff.mp hΓ _ h.1)

-- The one-world frame without arrows is transitive and refutes `□p → p`, so K4 does not prove
-- it, and `□p → p` fails at some canonical world of K4.
example : ∃ Γ : CanonicalWorld (ax4 : Set (Formula α)), imp (box (var p)) (var p) ∉ Γ.val := by
  have hn : ¬Proves (ax4 : Set (Formula α)) (imp (box (var p)) (var p)) := by
    intro h
    have := (frameValid_iff _).mp (h.frameValid fun _ hψ =>
      frameValid_of_mem_ax4 (R := fun _ _ : Unit => False) (fun _ _ _ h => h.elim) hψ)
      (fun _ => ∅) ()
    simp at this
  exact not_forall.mp (mt proves_iff_forall_canonicalWorld_mem.mpr hn)

/-! ### The canonical model of S5 -/

-- The canonical relation of S5, axiomatized by T and 5, is an equivalence relation ...
example : Equivalence (canonicalRel (axT ∪ ax5 : Set (Formula α))) :=
  equivalence_canonicalRel (fun _ hφ => .ax (Or.inl hφ)) (fun _ hφ => .ax (Or.inr hφ))

-- ... so two canonical worlds of S5 are related exactly when they contain the same boxed formulas
-- ...
example {Γ Δ : CanonicalWorld (axT ∪ ax5 : Set (Formula α))} :
    canonicalRel _ Γ Δ ↔ ∀ φ, box φ ∈ Γ.val ↔ box φ ∈ Δ.val :=
  canonicalRel_iff_forall_box_mem_iff
    (equivalence_canonicalRel (fun _ hφ => .ax (Or.inl hφ)) (fun _ hφ => .ax (Or.inr hφ)))

-- ... and on each class of the relation it is universal.
example (Γ Δ Θ : CanonicalWorld (axT ∪ ax5 : Set (Formula α))) (hΔ : canonicalRel _ Γ Δ)
    (hΘ : canonicalRel _ Γ Θ) : canonicalRel _ Δ Θ :=
  have he : Equivalence (canonicalRel (axT ∪ ax5 : Set (Formula α))) :=
    equivalence_canonicalRel (fun _ hφ => .ax (Or.inl hφ)) (fun _ hφ => .ax (Or.inr hφ))
  he.trans (he.symm hΔ) hΘ

-- For each formula `φ`, the canonical worlds of S5 containing `□φ` are closed under successors,
-- so the canonical model restricted to them keeps the truth lemma.
example (φ ψ : Formula α)
    (Γ : {Γ : CanonicalWorld (axT ∪ ax5 : Set (Formula α)) | box φ ∈ Γ.val}) :
    Sat (fun Γ Δ : {Γ : CanonicalWorld (axT ∪ ax5 : Set (Formula α)) | box φ ∈ Γ.val} =>
        canonicalRel _ Γ.val Δ.val) (fun q => Subtype.val ⁻¹' canonicalVal _ q) Γ ψ ↔
      ψ ∈ Γ.val.val :=
  have he : Equivalence (canonicalRel (axT ∪ ax5 : Set (Formula α))) :=
    equivalence_canonicalRel (fun _ hφ => .ax (Or.inl hφ)) (fun _ hφ => .ax (Or.inr hφ))
  (sat_subtype_iff (canonicalRel _) (canonicalVal _)
    (fun _ _ hΓ h => ((canonicalRel_iff_forall_box_mem_iff he).mp h φ).mp hΓ) Γ ψ).trans
    (sat_canonical_iff _ _ _)

end TauCeti.Examples.ModalCanonical
