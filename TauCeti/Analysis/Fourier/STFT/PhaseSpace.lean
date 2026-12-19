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

/-- The time-frequency convention uses the negative of `TauCeti.stdSymplecticForm`. -/
def sigma (z w : E × E) : ℝ := -stdSymplecticForm z w

theorem sigma_eq_neg_stdSymplecticForm (z w : E × E) :
    sigma z w = -stdSymplecticForm z w := (rfl)

theorem sigma_apply (z w : E × E) :
    sigma z w = ⟪z.2, w.1⟫_ℝ - ⟪z.1, w.2⟫_ℝ := by
  rw [sigma_eq_neg_stdSymplecticForm, stdSymplecticForm_apply, neg_sub]

end TauCeti.TimeFrequencyAnalysis
