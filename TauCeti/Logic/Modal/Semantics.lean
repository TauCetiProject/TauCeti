/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Formula
public import TauCeti.Logic.Relation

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

/-- `□ⁿφ` is true at `w` if and only if `φ` is true at every world reached from `w` in `n`
steps. -/
@[simp] theorem sat_box_iterate (n : ℕ) (φ : Formula α) :
    Sat R V w (box^[n] φ) ↔ ∀ u, Relation.relPow R n w u → Sat R V u φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', sat_box, ih, Relation.relPow_succ_iff]
    exact ⟨fun h u ⟨y, hy, hyu⟩ => h y hy u hyu, fun h y hy u hyu => h u ⟨y, hy, hyu⟩⟩

/-- `◇ⁿφ` is true at `w` if and only if `φ` is true at some world reached from `w` in `n`
steps. -/
@[simp] theorem sat_dia_iterate (n : ℕ) (φ : Formula α) :
    Sat R V w (dia^[n] φ) ↔ ∃ u, Relation.relPow R n w u ∧ Sat R V u φ := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', sat_dia, ih, Relation.relPow_succ_iff]
    exact ⟨fun ⟨y, hy, u, hyu, hu⟩ => ⟨u, ⟨y, hy, hyu⟩, hu⟩,
      fun ⟨u, ⟨y, hy, hyu⟩, hu⟩ => ⟨y, hy, u, hyu, hu⟩⟩

theorem frameValid_iff {φ : Formula α} : FrameValid R φ ↔ ∀ V w, Sat R V w φ := (Iff.rfl)

/-- Necessity distributes over implication on every frame. -/
theorem frameValid_distrib (φ ψ : Formula α) :
    FrameValid R (imp (box (imp φ ψ)) (imp (box φ) (box ψ))) := by
  rw [frameValid_iff]
  simp only [sat_imp, sat_box]
  intro V w h
  exact forall₂_imp h

/-- Frame validity is closed under modus ponens. -/
theorem FrameValid.mp {R : W → W → Prop} {φ ψ : Formula α}
    (h : FrameValid R (imp φ ψ)) (hφ : FrameValid R φ) : FrameValid R ψ :=
  (frameValid_iff R).mpr fun V w =>
    (sat_imp R V w _ _).mp ((frameValid_iff R).mp h V w) ((frameValid_iff R).mp hφ V w)

/-- A formula valid on a frame is necessary on that frame. -/
theorem FrameValid.box {R : W → W → Prop} {φ : Formula α}
    (h : FrameValid R φ) : FrameValid R (Formula.box φ) :=
  (frameValid_iff R).mpr fun V w =>
    (sat_box R V w φ).mpr fun y _ => (frameValid_iff R).mp h V y

/-- Pulling a model back along a surjection preserves and reflects satisfaction. -/
theorem sat_comap_iff {X : Type*} {f : X → W} (hf : Function.Surjective f)
    (x : X) (φ : Formula α) :
    Sat (fun a b => R (f a) (f b)) (fun p => f ⁻¹' V p) x φ ↔ Sat R V (f x) φ := by
  induction φ generalizing x with
  | var p => simp only [sat_var, Set.mem_preimage]
  | bot => simp only [not_sat_bot]
  | imp φ ψ ihφ ihψ => simp only [sat_imp, ihφ x, ihψ x]
  | box φ ih =>
    simp only [sat_box, ih]
    exact (hf.forall (p := fun y => R (f x) y → Sat R V y φ)).symm

/-- Restricting a model to a successor-closed set of worlds preserves truth there. -/
theorem sat_subtype_iff {s : Set W} (hs : ∀ ⦃x y⦄, x ∈ s → R x y → y ∈ s)
    (x : s) (φ : Formula α) :
    Sat (fun a b : s => R a b) (fun p => Subtype.val ⁻¹' V p) x φ ↔ Sat R V x φ := by
  induction φ generalizing x with
  | var p => simp only [sat_var, Set.mem_preimage]
  | bot => simp only [not_sat_bot]
  | imp φ ψ ihφ ihψ =>
    simp only [sat_imp, ihφ x, ihψ x]
  | box φ ih =>
    simp only [sat_box]
    constructor
    · intro h y hy
      exact (ih ⟨y, hs x.property hy⟩).mp (h _ hy)
    · intro h y hy
      exact (ih y).mpr (h y hy)

end Truth

variable {C D : (X : Type u) → (X → X → Prop) → Prop}
  {Γ Δ : Set (Formula α)} {φ ψ : Formula α}

theorem entails_iff : Entails C Γ φ ↔
    ∀ (X : Type u) (R : X → X → Prop), C X R →
      ∀ V w, (∀ ψ ∈ Γ, Sat R V w ψ) → Sat R V w φ := (Iff.rfl)

/-- Consequence without hypotheses amounts to validity on all frames in the class. -/
@[simp] theorem entails_empty_iff : Entails C ∅ φ ↔
    ∀ (X : Type u) (R : X → X → Prop), C X R → FrameValid R φ := by
  simp [Entails, FrameValid]

/-- A premise follows from its own context on any class of frames. -/
theorem entails_of_mem (h : φ ∈ Γ) : Entails C Γ φ :=
  entails_iff.mpr fun _ _ _ _ _ hΓ => hΓ φ h

/-- Local consequence on a frame class is closed under modus ponens in a shared context. -/
theorem Entails.mp (h : Entails C Γ (imp φ ψ)) (hφ : Entails C Γ φ) : Entails C Γ ψ := by
  rw [entails_iff] at h hφ ⊢
  intro X R hC V w hΓ
  exact (sat_imp R V w _ _).mp (h X R hC V w hΓ) (hφ X R hC V w hΓ)

/-- Local consequence allows additional premises. -/
theorem Entails.mono (h : Entails C Γ φ) (hΓ : Γ ⊆ Δ) : Entails C Δ φ := by
  rw [entails_iff] at h ⊢
  exact fun X R hC V w hΔ => h X R hC V w fun χ hχ => hΔ χ (hΓ hχ)

/-- Local consequence passes to a smaller class of frames. -/
theorem Entails.mono_frames (h : Entails C Γ φ)
    (hD : ∀ (X : Type u) (R : X → X → Prop), D X R → C X R) : Entails D Γ φ := by
  rw [entails_iff] at h ⊢
  exact fun X R hR => h X R (hD X R hR)

/-- The semantic deduction theorem for a local premise. -/
theorem entails_insert_iff : Entails C (insert ψ Γ) φ ↔ Entails C Γ (imp ψ φ) := by
  constructor
  · rw [entails_iff, entails_iff]
    intro h X R hC V w hΓ
    apply (sat_imp R V w _ _).mpr
    intro hψ
    apply h X R hC V w
    intro χ hχ
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ
    · exact hψ
    · exact hΓ χ hχ
  · intro h
    exact (h.mono (Set.subset_insert ψ Γ)).mp (entails_of_mem (Set.mem_insert ψ Γ))

/-- Equivalence frames and universal frames have the same local consequences. -/
theorem entails_equivalence_iff_universal (Γ : Set (Formula α)) (φ : Formula α) :
    Entails (fun _ R => Equivalence R) Γ φ ↔ Entails (fun _ R => ∀ x y, R x y) Γ φ := by
  simp only [entails_iff]
  constructor
  · intro h X R hR
    exact h X R ⟨fun x => hR x x, fun _ => hR _ _, fun _ _ => hR _ _⟩
  · intro h X R hR V w hΓ
    let s : Set X := {x | R w x}
    let x : s := ⟨w, Set.mem_ofPred.mpr (hR.refl w)⟩
    have hs : ∀ ⦃a b⦄, a ∈ s → R a b → b ∈ s := fun _ _ ha hab =>
      Set.mem_ofPred.mpr (hR.trans (Set.mem_ofPred.mp ha) hab)
    have hu : ∀ a b : s, R a b := fun a b =>
      hR.trans (hR.symm (Set.mem_ofPred.mp a.property)) (Set.mem_ofPred.mp b.property)
    apply (sat_subtype_iff R V hs x φ).mp
    exact h s _ hu _ x fun ψ hψ => (sat_subtype_iff R V hs x ψ).mpr (hΓ ψ hψ)

/-- No modal formula is valid on exactly the universal frames. -/
theorem not_exists_frameValid_iff_universal :
    ¬ ∃ φ : Formula α, ∀ (X : Type u) (R : X → X → Prop), FrameValid R φ ↔ ∀ x y, R x y := by
  rintro ⟨φ, hφ⟩
  have h : Entails (fun _ R => ∀ x y, R x y) ∅ φ :=
    entails_empty_iff.mpr fun X R => (hφ X R).mpr
  have he := entails_empty_iff.mp ((entails_equivalence_iff_universal ∅ φ).mpr h)
  have hu := (hφ (ULift.{u} Bool) Eq).mp (he _ _ eq_equivalence)
  cases hu ⟨true⟩ ⟨false⟩

end TauCeti.Modal
