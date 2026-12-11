/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import Mathlib.Data.Set.Operations
public import TauCeti.Logic.Modal.Formula

/-!
# Kripke semantics and universal frames

Restricting a Kripke model to a set of worlds closed under successors preserves
truth at the remaining worlds. For an equivalence relation we can therefore
restrict to the equivalence class of the current world, on which the relation
is universal. This proves equality of the two local consequence relations,
even for infinite sets of hypotheses, and rules out a modal definition of
universality.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Definitions 1.7, 1.23 and 2.4,
  Propositions 1.8, 1.19 and 2.14, and §2.5.
-/

public section

universe u v

namespace TauCeti.Modal

open Formula

variable {α : Type u} {W : Type v}

/-- Truth at a world in a Kripke model with accessibility relation `R` and valuation `V`. -/
def Sat (R : W → W → Prop) (V : α → Set W) : W → Formula α → Prop
  | w, var p => w ∈ V p
  | _, bot => False
  | w, imp φ ψ => Sat R V w φ → Sat R V w ψ
  | w, box φ => ∀ y, R w y → Sat R V y φ

/-- Truth at every world under every valuation on a fixed frame. -/
def FrameValid (R : W → W → Prop) (φ : Formula α) : Prop :=
  ∀ V w, Sat R V w φ

/-- Local consequence on a class of frames in the universe of the variable type.
All hypotheses are evaluated at the same world as the conclusion. -/
def Entails (C : (X : Type u) → (X → X → Prop) → Prop) (Γ : Set (Formula α))
    (φ : Formula α) : Prop :=
  ∀ (X : Type u) (R : X → X → Prop), C X R → ∀ V w, (∀ ψ ∈ Γ, Sat R V w ψ) → Sat R V w φ

section Truth

variable (R : W → W → Prop) (V : α → Set W) (w : W)

@[simp] theorem sat_var (p : α) : Sat R V w (var p) ↔ w ∈ V p := (Iff.rfl)

@[simp] theorem not_sat_bot : ¬ Sat R V w bot := by simp [Sat]

@[simp] theorem sat_imp (φ ψ : Formula α) :
    Sat R V w (imp φ ψ) ↔ (Sat R V w φ → Sat R V w ψ) := (Iff.rfl)

@[simp] theorem sat_box (φ : Formula α) :
    Sat R V w (box φ) ↔ ∀ y, R w y → Sat R V y φ := (Iff.rfl)

@[simp] theorem sat_neg (φ : Formula α) : Sat R V w φ.neg ↔ ¬ Sat R V w φ := by
  simp [neg_def]

/-- Possibility is witnessed by an accessible world. -/
@[simp] theorem sat_dia (φ : Formula α) :
    Sat R V w φ.dia ↔ ∃ y, R w y ∧ Sat R V y φ := by
  simp [dia_def]

theorem frameValid_iff {φ : Formula α} : FrameValid R φ ↔ ∀ V w, Sat R V w φ := (Iff.rfl)

/-- Necessity distributes over implication on every frame. -/
theorem frameValid_distrib (φ ψ : Formula α) :
    FrameValid R (imp (box (imp φ ψ)) (imp (box φ) (box ψ))) := by
  intro V w h hφ y hy
  exact h y hy (hφ y hy)

/-- Restricting a model to a successor-closed set of worlds preserves truth there. -/
theorem sat_subtype_iff {s : Set W} (hs : ∀ ⦃x y⦄, x ∈ s → R x y → y ∈ s)
    (x : s) (φ : Formula α) :
    Sat (fun a b : s => R a b) (fun p => Subtype.val ⁻¹' V p) x φ ↔ Sat R V x φ := by
  induction φ generalizing x with
  | var | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ x) (ihψ x)
  | box φ ih =>
    constructor
    · intro h y hy
      exact (ih ⟨y, hs x.property hy⟩).mp (h _ hy)
    · intro h y hy
      exact (ih y).mpr (h y hy)

end Truth

variable {C : (X : Type u) → (X → X → Prop) → Prop} {Γ : Set (Formula α)} {φ : Formula α}

theorem entails_iff : Entails C Γ φ ↔
    ∀ (X : Type u) (R : X → X → Prop), C X R →
      ∀ V w, (∀ ψ ∈ Γ, Sat R V w ψ) → Sat R V w φ := (Iff.rfl)

/-- Consequence without hypotheses amounts to validity on all frames in the class. -/
@[simp] theorem entails_empty_iff : Entails C ∅ φ ↔
    ∀ (X : Type u) (R : X → X → Prop), C X R → FrameValid R φ := by
  simp [Entails, FrameValid]

/-- Equivalence frames and universal frames have the same local consequences. -/
theorem entails_equivalence_iff_universal (Γ : Set (Formula α)) (φ : Formula α) :
    Entails (fun _ R => Equivalence R) Γ φ ↔ Entails (fun _ R => ∀ x y, R x y) Γ φ := by
  constructor
  · intro h X R hR
    exact h X R ⟨fun x => hR x x, fun _ => hR _ _, fun _ _ => hR _ _⟩
  · intro h X R hR V w hΓ
    let s : Set X := {x | R w x}
    let x : s := ⟨w, hR.refl w⟩
    have hs : ∀ ⦃a b⦄, a ∈ s → R a b → b ∈ s := fun _ _ ha hab => hR.trans ha hab
    have hu : ∀ a b : s, R a b := fun a b => hR.trans (hR.symm a.property) b.property
    apply (sat_subtype_iff R V hs x φ).mp
    exact h s _ hu _ x fun ψ hψ => (sat_subtype_iff R V hs x ψ).mpr (hΓ ψ hψ)

/-- No modal formula is valid on exactly the universal frames. -/
theorem not_exists_frameValid_iff_universal :
    ¬ ∃ φ : Formula α, ∀ (X : Type u) (R : X → X → Prop), FrameValid R φ ↔ ∀ x y, R x y := by
  rintro ⟨φ, hφ⟩
  have h : Entails (fun _ R => ∀ x y, R x y) ∅ φ :=
    entails_empty_iff.mpr fun X R => (hφ X R).mpr
  have he := entails_empty_iff.mp ((entails_equivalence_iff_universal ∅ φ).mpr h)
  have hu := (hφ (ULift.{u} Bool) Eq).mp (he _ _ ⟨Eq.refl, Eq.symm, Eq.trans⟩)
  cases hu ⟨true⟩ ⟨false⟩

end TauCeti.Modal
