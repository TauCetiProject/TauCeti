/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace

/-!
# Short-lift contact normals

For nearby particles in a flat position space, the contact normal is the displacement lifted
to the Euclidean cover and scaled by the inverse diameter. At contact below the injectivity
radius it is a unit vector. Reversing the two positions negates this normal.
-/

public section

namespace TauCeti.HardSphere

open FlatPositionSpace MeasureTheory

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [MeasureSpace X]
    [BorelSpace X] [ProperSpace X]

/-- The oriented displacement at contact, with scale given by the diameter. -/
noncomputable def contactNormal (d : ℕ) [FlatPositionSpace d X] (ε : ℝ) (x y : X) :
    EuclideanSpace ℝ (Fin d) :=
  ε⁻¹ • shortLift (d := d) (x - y)

variable [FlatPositionSpace d X]

/-- The contact normal is the rescaled short lift of the displacement. -/
theorem contactNormal_def (ε : ℝ) (x y : X) :
    contactNormal d ε x y = ε⁻¹ • shortLift (x - y) := (rfl)

/-- Reversing the two positions reverses the contact normal. -/
theorem contactNormal_swap (ε : ℝ) (x y : X) :
    contactNormal d ε y x = -contactNormal d ε x y := by
  rw [contactNormal, ← neg_sub x y, shortLift_neg, smul_neg, contactNormal]

/-- If the separation is the positive diameter below the injectivity radius, the normal has
unit norm. -/
theorem norm_contactNormal {ε : ℝ} (hε : 0 < ε) (hρ : ENNReal.ofReal ε < radius d X)
    {x y : X} (hxy : dist x y = ε) : ‖contactNormal d ε x y‖ = 1 := by
  rw [dist_eq_norm] at hxy
  have hlift : ‖x - y‖ₑ < radius d X := by
    rwa [← ofReal_norm, hxy]
  rw [contactNormal, norm_smul, norm_shortLift hlift, hxy, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_cancel₀ hε.ne']

/-- Translating both particles leaves the contact normal unchanged. -/
theorem contactNormal_add (ε : ℝ) (x y a : X) :
    contactNormal d ε (x + a) (y + a) = contactNormal d ε x y := by
  rw [contactNormal, add_sub_add_right_eq_sub, contactNormal]

/-- In Euclidean positions the contact normal is the scaled displacement. -/
@[simp] theorem contactNormal_euclidean (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    contactNormal d ε x y = ε⁻¹ • (x - y) := by
  rw [contactNormal, shortLift_euclidean]

/-- At a contact outside the positive injectivity-radius regime, the extended contact normal
vanishes. -/
theorem contactNormal_eq_zero_of_invalid {ε : ℝ} {x y : X} (hdist : dist x y = ε)
    (h : ¬ (0 < ε ∧ ENNReal.ofReal ε < FlatPositionSpace.radius d X)) :
    contactNormal d ε x y = 0 := by
  by_cases hε : 0 < ε
  · have hn : FlatPositionSpace.radius d X ≤ ‖x - y‖ₑ := by
      rw [← ofReal_norm, ← dist_eq_norm, hdist]
      exact le_of_not_gt fun hρ ↦ h ⟨hε, hρ⟩
    rw [contactNormal_def, FlatPositionSpace.shortLift_eq_zero_of_radius_le hn, smul_zero]
  · have he : ε = 0 := le_antisymm (le_of_not_gt hε) (hdist ▸ dist_nonneg)
    simp [he, contactNormal_def]

end TauCeti.HardSphere
