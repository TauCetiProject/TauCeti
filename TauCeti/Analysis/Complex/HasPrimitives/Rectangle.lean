/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.Abel

/-!
# Testing conservativity on positively oriented rectangles

For Morera's theorem it suffices to test nondegenerate rectangles traversed from the
bottom left corner to the top right and back. This lets estimates for the boundary
integral use positive side lengths throughout.
-/

public section

open Set Complex

namespace TauCeti

/-- A function is conservative precisely when the sum of its two wedge integrals
vanishes on every rectangle with strictly increasing real and imaginary coordinates.
No continuity or integrability assumption is needed to change the order of the corners. -/
theorem isConservativeOn_iff_wedgeIntegral_add_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {U : Set ℂ} :
    IsConservativeOn f U ↔ ∀ z w : ℂ, z.re < w.re → z.im < w.im → Rectangle z w ⊆ U →
      wedgeIntegral z w f + wedgeIntegral w z f = 0 := by
  refine ⟨fun h z w _ _ hsub => add_eq_zero_iff_eq_neg.mpr (h z w hsub), ?_⟩
  intro h z w hsub
  rw [← add_eq_zero_iff_eq_neg]
  wlog hre : z.re ≤ w.re generalizing z w
  · rw [add_comm]
    apply this w z _ (le_of_not_ge hre)
    simpa only [Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im] using hsub
  rcases hre.eq_or_lt with he | hr
  · simp [wedgeIntegral_add_wedgeIntegral_eq, he]
  rcases lt_trichotomy z.im w.im with hi | he | hi
  · exact h z w hr hi hsub
  · simp [wedgeIntegral_add_wedgeIntegral_eq, he]
  -- Crossing the corners reverses the orientation of the boundary.
  have hc := h ⟨z.re, w.im⟩ ⟨w.re, z.im⟩ hr hi (by
    simpa only [Rectangle, uIcc_comm w.im z.im] using hsub)
  rw [wedgeIntegral_add_wedgeIntegral_eq] at hc ⊢
  dsimp only at hc
  simp only [intervalIntegral.integral_symm z.im w.im, smul_neg] at hc
  apply neg_eq_zero.mp
  rw [← hc]
  abel

end TauCeti
