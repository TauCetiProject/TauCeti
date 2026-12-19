/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Logic.Modal.Filtration
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Bounded universal frames for equivalence-frame validity

An equivalence frame can be restricted to the class of the current world. Within that
class every world sees every other, and the universal relation on any quotient gives
a filtration. Filtering through the subformulas of `φ` and numbering the resulting
classes gives a test of validity using only the universal frames on `Fin n` for
`n ≤ 2 ^ φ.subformulas.card`.

## References

* Richard Zach, *Boxes and Diamonds*, Fall 2025, Propositions 2.14, 5.12 and 5.15.
-/

public section

universe u

namespace TauCeti.Modal

variable {α : Type u} {W X : Type*}

/-- Pulling back both accessibility and the valuation along a surjection preserves
truth. Surjectivity ensures that every successor downstairs has a representative. -/
theorem sat_preimage_iff_of_surjective {f : W → X} (hf : Function.Surjective f)
    (R : X → X → Prop) (V : α → Set X) (w : W) (φ : Formula α) :
    Sat (fun x y => R (f x) (f y)) (fun p => f ⁻¹' V p) w φ ↔ Sat R V (f w) φ := by
  induction φ generalizing w with
  | var p => simp only [sat_var, Set.mem_preimage]
  | bot => simp only [not_sat_bot]
  | imp φ ψ ihφ ihψ => simp only [sat_imp, ihφ, ihψ]
  | box φ ih =>
    simp only [sat_box, ih]
    rw [hf.forall]

/-- Numbering the worlds by an equivalent type does not affect validity. -/
theorem frameValid_preimage_iff (e : W ≃ X) (R : X → X → Prop) (φ : Formula α) :
    FrameValid (fun x y => R (e x) (e y)) φ ↔ FrameValid R φ := by
  simp only [frameValid_iff]
  constructor
  · intro h V x
    obtain ⟨w, rfl⟩ := e.surjective x
    exact (sat_preimage_iff_of_surjective e.surjective R V w φ).mp (h _ _)
  · intro h V w
    have hs := (sat_preimage_iff_of_surjective e.surjective R
      (fun p => e.symm ⁻¹' V p) w φ).mpr (h _ _)
    simpa only [← Set.preimage_comp, Equiv.symm_comp_self, Set.preimage_id] using hs

/-- On a universal frame the universal quotient relation always defines a filtration,
even for a set of formulas that is not closed under subformulas. -/
theorem isFiltration_of_universal {R : W → W → Prop} (hR : ∀ x y, R x y)
    (V : α → Set W) (Φ : Set (Formula α)) : IsFiltration R V Φ (fun _ _ => True) where
  map_rel _ := trivial
  sat_of_box {x y φ} _ _ h := (sat_box R V x φ).mp h y (hR x y)

/-- Validity over equivalence relations reduces to the bounded universal frames.
The bound counts distinct subformulas. The type of variables can be empty. -/
theorem entails_equivalence_iff_forall_fin_universal [DecidableEq α] (φ : Formula α) :
    Entails (fun _ R => Equivalence R) ∅ φ ↔
      ∀ n ≤ 2 ^ φ.subformulas.card, FrameValid (fun _ _ : Fin n => True) φ := by
  rw [entails_equivalence_iff_universal, entails_empty_iff]
  constructor
  · intro h n _
    exact (frameValid_preimage_iff (Equiv.ulift.{u} (α := Fin n))
      (fun _ _ => True) φ).mp (h _ _ fun _ _ => trivial)
  · intro h W R hR
    rw [frameValid_iff]
    intro V w
    obtain ⟨hfin, hcard⟩ := card_quotient_agreeSetoid_le R V φ.subformulas.finite_toSet
    rw [Set.ncard_coe_finset] at hcard
    let e := Finite.equivFin (Quotient (agreeSetoid R V φ.subformulas))
    have hv := (frameValid_preimage_iff e (fun _ _ => True) φ).mpr
      (h _ hcard)
    apply (sat_filtration_iff φ.isSubformulaClosed_subformulas
      (isFiltration_of_universal hR V _) (Finset.mem_coe.mpr φ.mem_subformulas_self) w).mp
    exact (frameValid_iff _).mp hv _ _

end TauCeti.Modal
