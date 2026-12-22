/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Modal.Completeness
public import TauCeti.Logic.Modal.FrameFiltration
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The finite model property of the six normal modal systems

Every non-theorem of K, T, K4, S4, KTB or S5 has a countermodel with at most
`2 ^ φ.subformulas.card` worlds. We use the finest filtration for K and T, the
symmetric filtration for KTB, and Lemmon's transitive filtration for K4 and S4. For S5
one first passes to a universal frame using equality of the local consequence
relations on equivalence and universal frames. Its filtration is again universal.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Propositions 5.12, 5.14, 5.15,
  Corollary 5.16 and Theorem 5.18, pp. 84–88.
-/

public section

universe u

namespace TauCeti.Modal

open Formula

variable {α : Type u} [DecidableEq α] {φ : Formula α}

/-- A filtration through the subformulas of a refuted formula gives a refutation on a
finite enumeration of its classes. The relation is pulled back along the enumeration. -/
private theorem exists_fin_not_frameValid_of_filtration {W : Type*} {R : W → W → Prop}
    {V : α → Set W} {x : W}
    {S : Quotient (agreeSetoid R V φ.subformulas) → Quotient (agreeSetoid R V φ.subformulas) → Prop}
    (hS : IsFiltration R V φ.subformulas S) (hx : ¬ Sat R V x φ) :
    ∃ n ≤ 2 ^ φ.subformulas.card, ∃ e : Fin n ≃ Quotient (agreeSetoid R V φ.subformulas),
      ¬ FrameValid (fun a b => S (e a) (e b)) φ := by
  obtain ⟨hfin, hcard⟩ := card_quotient_agreeSetoid_le R V φ.subformulas.finite_toSet
  let := hfin
  let e := (Finite.equivFin (Quotient (agreeSetoid R V φ.subformulas))).symm
  refine ⟨_, hcard.trans_eq (by rw [Set.ncard_coe_finset]), e, ?_⟩
  intro h
  have hsat := (frameValid_iff _).mp h
    (fun p => e ⁻¹' filtrationVal R V φ.subformulas p) (e.symm (Quotient.mk _ x))
  have hq := (sat_comap_iff S (filtrationVal R V φ.subformulas) e.surjective _ φ).mp hsat
  rw [Equiv.apply_symm_apply] at hq
  exact hx ((sat_filtration_iff φ.isSubformulaClosed_subformulas hS
    (mem_subformulas_self φ) x).mp hq)

/-- **Finite universal model property of S5.** Theorems of S5 are exactly the formulas
valid on all universal frames having at most `2 ^ φ.subformulas.card` worlds. -/
theorem proves_S5_iff_forall_fin_universal (φ : Formula α) :
    Proves ModalSystem.S5.axioms φ ↔ ∀ n ≤ 2 ^ φ.subformulas.card,
      FrameValid (fun _ _ : Fin n => True) φ := by
  refine ⟨fun hp n _ => hp.frameValid fun _ hψ => ModalSystem.S5.frameValid_of_mem_axioms
    ((ModalSystem.frameClass_S5 _ _).mpr ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩)
    hψ, ?_⟩
  intro h
  by_contra hn
  have hc : ¬ Entails (fun _ R => ∀ x y, R x y) ∅ φ := by
    intro he
    apply hn
    rw [← derives_empty_iff, ModalSystem.derives_iff_entails]
    simpa only [entails_iff, ModalSystem.frameClass_S5] using
      (entails_equivalence_iff_universal ∅ φ).mpr he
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

omit [DecidableEq α] in
/-- A frame of K, T, K4, S4 or KTB admits a filtration in the same class through any set
containing the arguments of its boxed formulas. -/
private theorem exists_isFiltration_frameClass {W : Type*} {R : W → W → Prop}
    {V : α → Set W} {Φ : Set (Formula α)} (L : ModalSystem) (hL : L ≠ S5)
    (hR : L.frameClass W R) (hΦ : ∀ {ψ}, box ψ ∈ Φ → ψ ∈ Φ) :
    ∃ S : Quotient (agreeSetoid R V Φ) → Quotient (agreeSetoid R V Φ) → Prop,
      IsFiltration R V Φ S ∧ L.frameClass _ S := by
  cases L with
  | K => exact ⟨_, isFiltration_map hΦ, frameClass_K _ _⟩
  | T =>
    have hS := isFiltration_map (R := R) (V := V) hΦ
    exact ⟨_, hS, (frameClass_T _ _).mpr (hS.refl ((frameClass_T _ _).mp hR))⟩
  | K4 =>
    have hS := isFiltration_lemmonFiltration (V := V) hΦ ((frameClass_K4 _ _).mp hR)
    exact ⟨_, hS, (frameClass_K4 _ _).mpr IsTrans.trans⟩
  | S4 =>
    obtain ⟨hr, ht⟩ := (frameClass_S4 _ _).mp hR
    have hS := isFiltration_lemmonFiltration (V := V) hΦ ht
    exact ⟨_, hS, (frameClass_S4 _ _).mpr ⟨hS.refl hr, IsTrans.trans⟩⟩
  | KTB =>
    obtain ⟨hr, hs⟩ := (frameClass_KTB _ _).mp hR
    have hS := isFiltration_antisymmRel (V := V) hΦ hs
    exact ⟨_, hS, (frameClass_KTB _ _).mpr ⟨hS.refl hr, fun _ _ h => ⟨h.2, h.1⟩⟩⟩
  | S5 => exact (hL rfl).elim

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
      h n hn _ ((frameClass_S5 _ _).mpr ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩)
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
