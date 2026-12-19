/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform perturbations of real suprema

A uniform pointwise bound on the difference of two functions bounds the difference of their
suprema even when the domain is empty or the functions are unbounded above. The bound can be
expressed using either one-sided differences or their absolute value.
-/

public section

open Set

namespace Real

/-- If `F ≤ G + c` and `G ≤ F + c` on `U` with `c ≥ 0`, the suprema of `F` and `G` over `U` differ
by at most `c`. If either image is unbounded above, so is the other and both suprema are `0`. -/
theorem abs_sSup_image_sub_sSup_image_le {W : Type*} {U : Set W} {F G : W → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hFG : ∀ u ∈ U, F u ≤ G u + c) (hGF : ∀ u ∈ U, G u ≤ F u + c) :
    |sSup (F '' U) - sSup (G '' U)| ≤ c := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simpa using hc
  have ub {F G : W → ℝ} (hFG : ∀ u ∈ U, F u ≤ G u + c) (hG : BddAbove (G '' U)) :
      sSup (G '' U) + c ∈ upperBounds (F '' U) :=
    forall_mem_image.2 fun u hu ↦
      (hFG u hu).trans (add_le_add (le_csSup hG (mem_image_of_mem _ hu)) le_rfl)
  by_cases hG : BddAbove (G '' U)
  · have hF : BddAbove (F '' U) := ⟨_, ub hFG hG⟩
    have h₁ := csSup_le (hU.image _) (ub hFG hG)
    have h₂ := csSup_le (hU.image _) (ub hGF hF)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · have hF : ¬BddAbove (F '' U) := fun hF ↦ hG ⟨_, ub hGF hF⟩
    rw [Real.sSup_of_not_bddAbove hF, Real.sSup_of_not_bddAbove hG]
    simpa using hc

/-- If `0 ≤ c` and `|F - G| ≤ c` on `U`, the suprema of `F` and `G` over `U` differ by at most
`c`. -/
theorem abs_sSup_image_sub_sSup_image_le_of_abs_le {W : Type*} {U : Set W} {F G : W → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ u ∈ U, |F u - G u| ≤ c) : |sSup (F '' U) - sSup (G '' U)| ≤ c := by
  apply abs_sSup_image_sub_sSup_image_le hc
  · intro u hu
    exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h u hu)).1
  · intro u hu
    exact sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (h u hu)).2

end Real
