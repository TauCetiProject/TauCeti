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
  let m : ℂˣ →ₜ* ℝˣ :=
    ⟨Units.map normHom.toMonoidHom, Continuous.units_map _ continuous_norm⟩
  let c : ℝˣ →ₜ* ℂˣ :=
    ⟨Units.map Complex.ofRealHom.toMonoidHom, Continuous.units_map _ Complex.continuous_ofReal⟩
  let a := (c.comp (m.comp χ))⁻¹
  have ha (g : G) : (a g : ℂ) = ((‖(χ g : ℂ)‖)⁻¹ : ℝ) := by
    simp [a, c, m, Units.val_inv_eq_inv_val]
    rfl
  refine ⟨a, ⟨fun g ↦ ⟨_, inv_pos.mpr (norm_pos_iff.mpr (χ g).ne_zero), ha g⟩, ?_⟩, ?_⟩
  · apply (isCompact_closure_range_iff_norm_eq_one (a * χ).toMonoidHom).2
    intro g
    -- Evaluate the underlying monoid homomorphism as the continuous character.
    change ‖((a * χ) g : ℂ)‖ = 1
    rw [mul_apply, Units.val_mul, norm_mul, ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (χ g).ne_zero)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (χ g).ne_zero)]
  · intro b hb
    apply ContinuousMonoidHom.ext
    intro g
    apply Units.ext
    obtain ⟨r, hr, hbr⟩ := hb.1 g
    have hunit := (isCompact_closure_range_iff_norm_eq_one (b * χ).toMonoidHom).1 hb.2 g
    -- Express the norm of the twisted character using its two factors.
    change ‖((b * χ) g : ℂ)‖ = 1 at hunit
    rw [mul_apply, Units.val_mul, norm_mul, hbr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] at hunit
    have hr' : r = ‖(χ g : ℂ)‖⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff_mul_eq (norm_ne_zero_iff.mpr (χ g).ne_zero)).2 hunit
    rw [hbr, ha, hr']

end TauCeti
