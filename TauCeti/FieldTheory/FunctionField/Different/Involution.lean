/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Automorphism.FixedField
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.Separable.PrimeDegree

/-!
# The different of the quotient by an involution

An involution in characteristic different from two has a tame quotient. Applying
Hurwitz gives the degree of the different (Stichtenoth, Algebraic Function Fields and
Codes, Theorem 3.4.13 and Corollary 3.5.6).
-/

public section

namespace TauCeti

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The degree of the different of the fixed field of an involution, in characteristic other than
two, is determined by the two genera. -/
theorem degree_tameDifferent_of_natCard_eq_two (h2 : (2 : k) ≠ 0) (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (H : Subgroup (F ≃ₐ[k] F)) [Finite H]
    (hH : Nat.card H = 2) :
    Divisor.degree (Divisor.tameDifferent k F (hF.fixedField H)) =
      2 * (genus k F : ℤ) + 2 - 4 * genus k (IntermediateField.fixedField H) := by
  let E := IntermediateField.fixedField H
  have hFE : IsFunctionField k E := hF.fixedField H
  have hexE : IsIntegrallyClosedIn k E := E.val.isIntegrallyClosedIn E.val.injective hex
  have hdeg : Module.finrank E F = 2 := by rw [Subgroup.finrank_fixedField_eq_card, hH]
  have htame (P : Place k F) : Place.IsTame k E P := by
    let K := (P.restrict k E).ResidueField
    let L := P.ResidueField
    have h2K : (2 : K) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).2 h2
    have hdim : Module.finrank K L ≤ 2 := by
      rw [← Place.relativeDegree_def (k := k) (F := E) P, ← hdeg]
      exact Place.relativeDegree_le_finrank k E P
    have hf : Module.finrank K L = 1 ∨ Module.finrank K L = 2 := by
      have := Module.finrank_pos (R := K) (M := L)
      omega
    have he : Place.ramificationIdx E P = 1 ∨ Place.ramificationIdx E P = 2 := by
      have hpos := Place.ramificationIdx_pos (F := E) P
      have hle := (Nat.mul_le_mul_left (Place.ramificationIdx E P)
        (Place.one_le_relativeDegree k E P)).trans
          (Place.ramificationIdx_mul_relativeDegree_le_finrank k E P)
      rw [hdeg, Nat.mul_one] at hle
      omega
    refine (Place.isTame_iff_isSeparable_residueField k E P).2 ⟨?_, ?_⟩
    · apply Algebra.isSeparable_of_cast_finrank_ne_zero
      change (Module.finrank K L : K) ≠ 0
      rcases hf with h | h
      · rw [h, Nat.cast_one]
        exact one_ne_zero
      · simpa only [h, Nat.cast_ofNat] using h2K
    · rcases he with h | h <;> simp [h, h2K]
  have hhur := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE hF hexE hex).2 htame
  rw [geometricDegree_eq_finrank, hdeg] at hhur
  dsimp [E] at hhur ⊢
  linarith

end TauCeti
