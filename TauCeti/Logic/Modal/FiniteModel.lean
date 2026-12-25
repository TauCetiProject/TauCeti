/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Completeness
public import TauCeti.Logic.Modal.FrameFiltration

/-!
# The finite model property of the six normal modal systems

A formula `φ` is a theorem of K, T, K4, S4, KTB or S5 if and only if it is valid on
all frames of the corresponding system on `Fin n` for `n ≤ 2 ^ φ.subformulas.card`.
For S5 it suffices to check only the universal relation on `Fin n` at each such size.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Propositions 5.12, 5.14, 5.15,
  Corollary 5.16 and Theorem 5.18, pp. 84–88.
-/

public section

universe u

namespace TauCeti.Modal

open Formula

variable {α : Type u} [DecidableEq α] {φ : Formula α}

/-- **Finite universal model property of S5.** Theorems of S5 are exactly the formulas
valid on all universal frames having at most `2 ^ φ.subformulas.card` worlds. -/
theorem proves_S5_iff_forall_fin_universal (φ : Formula α) :
    Proves ModalSystem.S5.axioms φ ↔ ∀ n ≤ 2 ^ φ.subformulas.card,
      FrameValid (fun _ _ : Fin n => True) φ := by
  refine ⟨fun hp n _ => hp.frameValid fun _ hψ => ModalSystem.S5.frameValid_of_mem_axioms
    ((ModalSystem.frameClass_S5 _ _).mpr true_equivalence)
    hψ, ?_⟩
  intro h
  by_contra hn
  have hc : ¬ Entails (fun _ R => ∀ x y, R x y) ∅ φ := by
    intro he
    apply hn
    apply (ModalSystem.proves_iff_forall_frameValid .S5 φ).mpr
    simpa only [ModalSystem.frameClass_S5] using
      entails_empty_iff.mp ((entails_equivalence_iff_universal ∅ φ).mpr he)
  simp only [entails_empty_iff, frameValid_iff] at hc
  push Not at hc
  obtain ⟨W, R, hR, V, x, hx⟩ := hc
  have hS := isFiltration_map (R := R) (V := V) φ.isSubformulaClosed_subformulas.mem_of_box_mem
  obtain ⟨n, hn', e, he⟩ := exists_fin_not_frameValid_of_filtration hS hx
  apply he
  have hr : (fun a b => Relation.Map R (Quotient.mk _) (Quotient.mk _) (e a) (e b)) =
      (fun _ _ : Fin n => True) := by
    funext a b
    exact propext (iff_true_intro (hS.universal hR (e a) (e b)))
  rw [hr]
  exact h n hn'

namespace ModalSystem

/-- **Bounded finite model property.** For each of the six systems, a formula is a theorem
if and only if it is valid on every frame of the system with at most
`2 ^ φ.subformulas.card` worlds. -/
theorem proves_iff_forall_fin (L : ModalSystem) (φ : Formula α) :
    Proves L.axioms φ ↔ ∀ n ≤ 2 ^ φ.subformulas.card, ∀ R : Fin n → Fin n → Prop,
      L.frameClass (Fin n) R → FrameValid R φ := by
  refine ⟨fun hp n _ R hR => hp.frameValid fun _ => L.frameValid_of_mem_axioms hR, ?_⟩
  intro h
  by_cases hL : L = S5
  · subst L
    exact (proves_S5_iff_forall_fin_universal φ).mpr fun n hn =>
      h n hn _ ((frameClass_S5 _ _).mpr true_equivalence)
  by_contra hn
  rw [L.proves_iff_forall_frameValid] at hn
  simp only [frameValid_iff] at hn
  push Not at hn
  obtain ⟨W, R, hR, V, x, hx⟩ := hn
  obtain ⟨S, hS, hclass⟩ := exists_isFiltration_frameClass (V := V) L hL hR
    φ.isSubformulaClosed_subformulas.mem_of_box_mem
  obtain ⟨n, hn', e, he⟩ := exists_fin_not_frameValid_of_filtration hS hx
  exact he (h n hn' _ (L.frameClass_comap hclass e))

end ModalSystem

end TauCeti.Modal
