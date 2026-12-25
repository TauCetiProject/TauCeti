/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Canonicity
public import TauCeti.Logic.Modal.Soundness

/-!
# Regression examples: canonical models of T, K4 and S5

These examples exercise the canonical model construction from a downstream module, through
public statements only. Throughout, `p` is a variable.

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

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definition 4.11, Proposition 4.12 and
  Theorem 4.16.
-/

public section

namespace TauCeti.Examples.ModalCanonical

open TauCeti.Modal Formula

variable {α : Type*} (p : α)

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
  obtain ⟨Γ, hΓ, hφ⟩ : ∃ Γ, IsMaxConsistent axT Γ ∧
      imp (box (var p)) (box (box (var p))) ∉ Γ := by
    simpa using mt (derives_iff_forall_isMaxConsistent (Γ := ∅)).mpr (by rwa [derives_empty_iff])
  rw [hΓ.imp_mem_iff, not_or, not_not] at hφ
  obtain ⟨Δ, hΔ⟩ := not_forall.mp (mt (box_mem_iff_forall_canonicalRel (Γ := ⟨Γ, hΓ⟩)).mpr hφ.2)
  exact ⟨⟨Γ, hΓ⟩, Δ, hφ.1, not_imp.mp hΔ⟩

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
  obtain ⟨Γ, hΓ, hφ⟩ : ∃ Γ, IsMaxConsistent ax4 Γ ∧ imp (box (var p)) (var p) ∉ Γ := by
    simpa using mt (derives_iff_forall_isMaxConsistent (Γ := ∅)).mpr (by rwa [derives_empty_iff])
  exact ⟨⟨Γ, hΓ⟩, hφ⟩

/-! ### The canonical model of S5 -/

/-- The canonical relation of S5, axiomatized by T and 5, is an equivalence relation. -/
theorem equivalence_canonicalRel :
    Equivalence (canonicalRel (axT ∪ ax5 : Set (Formula α))) :=
  equivalence_iff_convergent.mpr
    ⟨convergent_canonicalRel fun _ hφ => .ax (Or.inl (by simpa using hφ)),
      convergent_canonicalRel fun _ hφ => .ax (Or.inr (by simpa using hφ))⟩

/-- Two canonical worlds of S5 are related exactly when they contain the same boxed formulas. -/
theorem canonicalRel_iff_forall_box_mem_iff {Γ Δ : CanonicalWorld (axT ∪ ax5 : Set (Formula α))} :
    canonicalRel _ Γ Δ ↔ ∀ φ, box φ ∈ Γ.val ↔ box φ ∈ Δ.val := by
  have he := equivalence_canonicalRel (α := α)
  refine ⟨fun h φ => ?_, fun h => canonicalRel_iff.mpr fun φ hφ =>
    canonicalRel_iff.mp (he.refl Δ) φ ((h φ).mp hφ)⟩
  simp only [box_mem_iff_forall_canonicalRel]
  exact ⟨fun hΓ Θ hΔΘ => hΓ Θ (he.trans h hΔΘ), fun hΔ Θ hΓΘ => hΔ Θ (he.trans (he.symm h) hΓΘ)⟩

-- For each formula `φ`, the canonical worlds of S5 containing `□φ` are closed under successors
-- ...
example (φ : Formula α) {Γ Δ : CanonicalWorld (axT ∪ ax5 : Set (Formula α))}
    (hΓ : box φ ∈ Γ.val) (h : canonicalRel _ Γ Δ) : box φ ∈ Δ.val :=
  (canonicalRel_iff_forall_box_mem_iff.mp h φ).mp hΓ

-- ... so the canonical model restricted to them keeps the truth lemma ...
example (φ ψ : Formula α)
    (Γ : {Γ : CanonicalWorld (axT ∪ ax5 : Set (Formula α)) | box φ ∈ Γ.val}) :
    Sat (fun Γ Δ : {Γ : CanonicalWorld (axT ∪ ax5 : Set (Formula α)) | box φ ∈ Γ.val} =>
        canonicalRel _ Γ.val Δ.val) (fun q => Subtype.val ⁻¹' canonicalVal _ q) Γ ψ ↔
      ψ ∈ Γ.val.val :=
  (sat_subtype_iff (canonicalRel _) (canonicalVal _)
    (fun _ _ hΓ h => (canonicalRel_iff_forall_box_mem_iff.mp h φ).mp hΓ) Γ ψ).trans
    (sat_canonical_iff _ _ _)

-- ... and on each class of the relation it is universal.
example (Γ Δ Θ : CanonicalWorld (axT ∪ ax5 : Set (Formula α))) (hΔ : canonicalRel _ Γ Δ)
    (hΘ : canonicalRel _ Γ Θ) : canonicalRel _ Δ Θ :=
  equivalence_canonicalRel.trans (equivalence_canonicalRel.symm hΔ) hΘ

end TauCeti.Examples.ModalCanonical
