/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Consistency
public import TauCeti.Logic.Modal.Semantics
public import TauCeti.Logic.Modal.System
import TauCeti.Logic.Modal.Correspondence

/-!
# Strong soundness for normal modal logic

Every theorem is true at every world of a model in which the extra axioms are
true at every world (`Proves.sat`), and so valid on every frame validating them.
Necessitation uses the induction hypothesis at all successors, which is
legitimate for theorems. The finite list of local premises in a derivation is
then discharged at the original world, so the premises need only be true there
(`Derives.sat`).

For the six classical systems, reflexivity, transitivity, symmetry and
the Euclidean property give validity of T, 4, B and 5 respectively.
`ModalSystem.entails_of_derives` specializes soundness to each frame class.

By soundness, the formulas true at a world of a model in which the extra axioms are true at every
world form a maximal consistent set (`isMaxConsistent_setOf_sat`).

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Proposition 1.16, Corollary 2.8,
  Theorem 3.31, Definition 3.39 and Definition 4.1.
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

/-- Theorems are true at every world of any model in which all the extra axioms are true at every
world. -/
theorem Proves.sat {R : W → W → Prop} {V : α → Set W} (h : Proves Ax φ)
    (hAx : ∀ ψ ∈ Ax, ∀ v, Sat R V v ψ) (w : W) : Sat R V w φ := by
  induction h generalizing w with
  | taut ht => exact (frameValid_iff R).mp (ht.frameValid R) V w
  | distrib ψ χ => exact (frameValid_iff R).mp (frameValid_distrib R ψ χ) V w
  | ax ha => exact hAx _ ha w
  | mp _ _ ih₁ ih₂ => exact (sat_imp R V w _ _).mp (ih₁ w) (ih₂ w)
  | nec _ ih => exact (sat_box R V w _).mpr fun y _ => ih y

/-- Theorems are valid on any frame that validates all the extra axioms. -/
theorem Proves.frameValid {R : W → W → Prop} (h : Proves Ax φ)
    (hAx : ∀ ψ ∈ Ax, FrameValid R ψ) : FrameValid R φ :=
  (frameValid_iff R).mpr fun V => h.sat fun ψ hψ => (frameValid_iff R).mp (hAx ψ hψ) V

/-- A chain of implications tests all its premises at the same world. -/
theorem sat_foldr_imp (R : W → W → Prop) (V : α → Set W) (w : W)
    (l : List (Formula α)) (φ : Formula α) :
    Sat R V w (l.foldr imp φ) ↔ ((∀ ψ ∈ l, Sat R V w ψ) → Sat R V w φ) := by
  simpa only [boolEval_sat] using boolEval_foldr_imp (Sat R V w) l φ

/-- Strong soundness at one world of one model: if the extra axioms are true at every world of the
model and the premises are true at the world, so is every formula they derive. The worlds may lie
in any universe. -/
theorem Derives.sat {R : W → W → Prop} {V : α → Set W} (h : Derives Ax Γ φ)
    (hAx : ∀ ψ ∈ Ax, ∀ v, Sat R V v ψ) (w : W) (hΓ : ∀ ψ ∈ Γ, Sat R V w ψ) : Sat R V w φ := by
  obtain ⟨l, hl, hp⟩ := derives_iff.mp h
  exact (sat_foldr_imp R V w l φ).mp (hp.sat hAx w) fun ψ hψ => hΓ ψ (hl ψ hψ)

/-- Strong soundness for local consequence on any class of frames validating the
extra axioms. The set of premises may be infinite. -/
theorem entails_of_derives {C : (X : Type u) → (X → X → Prop) → Prop}
    (hAx : ∀ (X : Type u) (R : X → X → Prop), C X R → ∀ ψ ∈ Ax, FrameValid R ψ)
    (h : Derives Ax Γ φ) : Entails C Γ φ :=
  entails_iff.mpr fun X R hC V w hΓ =>
    h.sat (fun ψ hψ => (frameValid_iff R).mp (hAx X R hC ψ hψ) V) w hΓ

/-- The formulas true at a world of a model form a maximal consistent set, for any extra axioms
true at every world of the model. -/
theorem isMaxConsistent_setOf_sat {R : W → W → Prop} {V : α → Set W}
    (hAx : ∀ ψ ∈ Ax, ∀ v, Sat R V v ψ) (w : W) : IsMaxConsistent Ax {φ | Sat R V w φ} :=
  -- By soundness the set does not derive `⊥`, and each formula or its negation is true at `w`.
  isMaxConsistent_iff.mpr
    ⟨consistent_iff.mpr fun h => not_sat_bot R V w (h.sat hAx w fun _ hψ => hψ),
      fun φ => (em (Sat R V w φ)).imp id (sat_neg R V w φ).mpr⟩

variable {R : W → W → Prop}

/-- Reflexivity validates every instance of T, `□φ → φ`. -/
theorem frameValid_of_mem_axT (hR : ∀ x, R x x) (hφ : φ ∈ axT) : FrameValid R φ :=
  (convergent_iff_refl.mpr hR).frameValid_of_mem_geachAxioms (geachAxioms_eq_axT ▸ hφ)

/-- Transitivity validates every instance of 4, `□φ → □□φ`. -/
theorem frameValid_of_mem_ax4 (hR : ∀ x y z, R x y → R y z → R x z)
    (hφ : φ ∈ ax4) : FrameValid R φ :=
  (convergent_iff_trans.mpr hR).frameValid_of_mem_geachAxioms (geachAxioms_eq_ax4 ▸ hφ)

/-- Symmetry validates every instance of B, `φ → □◇φ`. -/
theorem frameValid_of_mem_axB (hR : ∀ x y, R x y → R y x) (hφ : φ ∈ axB) :
    FrameValid R φ :=
  (convergent_iff_symm.mpr hR).frameValid_of_mem_geachAxioms (geachAxioms_eq_axB ▸ hφ)

/-- The Euclidean property validates every instance of 5, `◇φ → □◇φ`. -/
theorem frameValid_of_mem_ax5 (hR : ∀ x y z, R x y → R x z → R y z)
    (hφ : φ ∈ ax5) : FrameValid R φ :=
  (convergent_iff_euclidean.mpr hR).frameValid_of_mem_geachAxioms (geachAxioms_eq_ax5 ▸ hφ)

namespace ModalSystem

/-- All extra axioms of a classical system are valid on each frame in its class.
The variable type and world type may both be empty. -/
theorem frameValid_of_mem_axioms (L : ModalSystem) (hR : L.frameClass W R)
    (hφ : φ ∈ L.axioms) : FrameValid R φ := by
  cases L with
  | K => simp at hφ
  | T => exact frameValid_of_mem_axT ((frameClass_T W R).mp hR) (by simpa using hφ)
  | K4 => exact frameValid_of_mem_ax4 ((frameClass_K4 W R).mp hR) (by simpa using hφ)
  | S4 =>
    obtain ⟨hr, ht⟩ := (frameClass_S4 W R).mp hR
    rw [axioms_S4, Set.mem_union] at hφ
    exact hφ.elim (frameValid_of_mem_axT hr) (frameValid_of_mem_ax4 ht)
  | KTB =>
    obtain ⟨hr, hs⟩ := (frameClass_KTB W R).mp hR
    rw [axioms_KTB, Set.mem_union] at hφ
    exact hφ.elim (frameValid_of_mem_axT hr) (frameValid_of_mem_axB hs)
  | S5 =>
    have he := (frameClass_S5 W R).mp hR
    rw [axioms_S5, Set.mem_union] at hφ
    exact hφ.elim (frameValid_of_mem_axT he.refl)
      (frameValid_of_mem_ax5 fun _ _ _ hxy hxz => he.trans (he.symm hxy) hxz)

/-- Strong soundness of K, T, K4, S4, KTB and S5 for local consequence. -/
theorem entails_of_derives (L : ModalSystem) (h : Derives L.axioms Γ φ) :
    Entails L.frameClass Γ φ :=
  Modal.entails_of_derives (fun _ _ hR _ => L.frameValid_of_mem_axioms hR) h

end ModalSystem

end TauCeti.Modal
