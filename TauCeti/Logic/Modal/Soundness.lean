/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Derivability
public import TauCeti.Logic.Modal.Semantics

/-!
# Strong soundness for normal modal logic

Every theorem holds on every frame validating the extra axioms. Necessitation
uses the induction hypothesis at all successors, which is legitimate for
theorems. The finite list of local premises in a derivation is then discharged
at the original world, so the premises need only be true there.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Proposition 1.16 and Theorem 3.31.
-/

public section

universe u v

namespace TauCeti.Modal

open Formula

variable {α : Type u} {W : Type v} {φ : Formula α} {Ax Γ : Set (Formula α)}

/-- At a fixed world, the truth values of variables and boxes determine satisfaction
by classical evaluation. -/
@[simp] theorem boolEval_sat (R : W → W → Prop) (V : α → Set W) (w : W) (φ : Formula α) :
    boolEval (Sat R V w) φ ↔ Sat R V w φ := by
  induction φ with
  | var p => exact boolEval_var _ p
  | bot => simp
  | imp φ ψ ihφ ihψ => rw [boolEval_imp, sat_imp, ihφ, ihψ]
  | box φ _ => exact boolEval_box _ φ

/-- Every tautological instance is valid on every frame. -/
theorem IsTautology.frameValid (h : IsTautology φ) (R : W → W → Prop) : FrameValid R φ :=
  (frameValid_iff R).mpr fun V w => (boolEval_sat R V w φ).mp (isTautology_iff.mp h _)

/-- Theorems are valid on any frame that validates all the extra axioms. -/
theorem Proves.frameValid {R : W → W → Prop} (h : Proves Ax φ)
    (hAx : ∀ ψ ∈ Ax, FrameValid R ψ) : FrameValid R φ := by
  induction h with
  | taut ht => exact ht.frameValid R
  | distrib ψ χ => exact frameValid_distrib R ψ χ
  | ax ha => exact hAx _ ha
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | nec _ ih => exact ih.box

/-- A chain of implications tests all its premises at the same world. -/
theorem sat_foldr_imp (R : W → W → Prop) (V : α → Set W) (w : W)
    (l : List (Formula α)) (φ : Formula α) :
    Sat R V w (l.foldr imp φ) ↔ ((∀ ψ ∈ l, Sat R V w ψ) → Sat R V w φ) := by
  simpa only [boolEval_sat] using boolEval_foldr_imp (Sat R V w) l φ

/-- Strong soundness for local consequence on any class of frames validating the
extra axioms. The set of premises may be infinite. -/
theorem entails_of_derives {C : (X : Type u) → (X → X → Prop) → Prop}
    (hAx : ∀ (X : Type u) (R : X → X → Prop), C X R → ∀ ψ ∈ Ax, FrameValid R ψ)
    (h : Derives Ax Γ φ) : Entails C Γ φ := by
  obtain ⟨l, hl, hp⟩ := derives_iff.mp h
  rw [entails_iff]
  intro X R hC V w hΓ
  have hs := (frameValid_iff R).mp (hp.frameValid (hAx X R hC)) V w
  exact (sat_foldr_imp R V w l φ).mp hs fun ψ hψ => hΓ ψ (hl ψ hψ)

end TauCeti.Modal
