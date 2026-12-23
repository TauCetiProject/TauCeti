/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Standard.Compatible

/-!
# The symplectic form on time-frequency space

The same pairing fixes the sign of both the centered shift composition law
and the kernel of the symplectic Fourier transform.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The alternating bilinear form on phase space. The time-frequency convention uses the
negative of `TauCeti.stdSymplecticForm`. -/
def sigma : LinearMap.BilinForm ℝ (E × E) := -stdSymplecticForm.toBilinForm

theorem sigma_def :
    sigma (E := E) = -stdSymplecticForm.toBilinForm := (rfl)

/-- The time-frequency pairing is alternating. -/
theorem isAlt_sigma : (sigma (E := E)).IsAlt := by
  rw [sigma_def]
  exact stdSymplecticForm.isAlt.neg

@[simp] theorem sigma_self (z : E × E) : sigma z z = 0 :=
  isAlt_sigma.self_eq_zero z

theorem sigma_anticomm (z w : E × E) : sigma w z = -sigma z w :=
  (isAlt_sigma.neg_eq z w).symm

theorem sigma_eq_neg_stdSymplecticForm (z w : E × E) :
    sigma z w = -stdSymplecticForm z w := (rfl)

theorem sigma_apply (z w : E × E) :
    sigma z w = ⟪z.2, w.1⟫_ℝ - ⟪z.1, w.2⟫_ℝ := by
  rw [sigma_eq_neg_stdSymplecticForm, stdSymplecticForm_apply, neg_sub]

end TauCeti.TimeFrequencyAnalysis
