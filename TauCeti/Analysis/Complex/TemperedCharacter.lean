/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Normed.Field.ZPowers
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter

/-!
# Tempered complex characters

A complex character is tempered (has relatively compact image in the multiplicative group)
exactly when every value has norm one. Every continuous complex character has a unique
positive real-valued continuous character whose product with it is tempered. The twisting
character sends a group element to the reciprocal of the norm of the original character.

This gives the rank-one case of the central twisting criterion for essential temperedness.
-/

public section

namespace TauCeti

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- A continuous complex character has a unique positive real-valued continuous twist whose
product with the character has relatively compact image in the complex units. -/
theorem existsUnique_positive_twist_isCompact_closure_range (χ : G →ₜ* ℂˣ) :
    ∃! a : G →ₜ* ℂˣ,
      (∀ g, ∃ r : ℝ, 0 < r ∧ (a g : ℂ) = (r : ℂ)) ∧
        IsCompact (closure (Set.range (a * χ))) := by
  let a := (normCpowCharacter ℂ (-1)).comp χ
  have ha (g : G) : (a g : ℂ) = ((‖(χ g : ℂ)‖)⁻¹ : ℝ) := by
    simp only [a, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      coe_normCpowCharacter_apply, Complex.cpow_neg_one, Complex.ofReal_inv]
  have hnorm (b : G →ₜ* ℂˣ) (g : G) (r : ℝ) (hr : 0 < r) (hbr : (b g : ℂ) = r) :
      ‖((b * χ) g : ℂ)‖ = r * ‖(χ g : ℂ)‖ := by
    rw [mul_apply, Units.val_mul, norm_mul, hbr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  refine ⟨a, ⟨fun g ↦ ⟨_, inv_pos.mpr (norm_pos_iff.mpr (χ g).ne_zero), ha g⟩, ?_⟩, ?_⟩
  · apply (isCompact_closure_range_iff_norm_eq_one (a * χ)).2
    intro g
    rw [hnorm a g _ (inv_pos.mpr (norm_pos_iff.mpr (χ g).ne_zero)) (ha g),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (χ g).ne_zero)]
  · intro b hb
    apply ContinuousMonoidHom.ext
    intro g
    apply Units.ext
    obtain ⟨r, hr, hbr⟩ := hb.1 g
    have hunit := (isCompact_closure_range_iff_norm_eq_one (b * χ)).1 hb.2 g
    rw [hnorm b g r hr hbr] at hunit
    rw [hbr, ha, eq_inv_of_mul_eq_one_left hunit]

end TauCeti
