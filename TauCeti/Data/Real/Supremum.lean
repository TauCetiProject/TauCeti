/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform perturbations and contraction bounds for real suprema

A uniform pointwise bound on the difference of two functions bounds the difference of their
suprema even when the domain is empty or the functions are unbounded above. The bound can be
expressed using either one-sided differences or their absolute value.

We also record a contraction criterion for upper bounds: a real-valued function bounded above is
at most `c ≥ 0` if every nonnegative upper bound `M` can be improved pointwise to either `θ * M`
(for a fixed `θ < 1`) or `c`.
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

/-- Contraction criterion for upper bounds: if `f : X → ℝ` is bounded above, `θ < 1`, `0 ≤ c`,
and for every nonnegative upper bound `M` of `f` each value `f x` is at most `θ * M` or at most
`c`, then `f x ≤ c` for all `x`.

Adapted from `New.le_of_halving` in `grh/src/Lib/General/Analysis/MeanValueAndTaylor.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem le_of_contraction {X : Sort*} {f : X → ℝ} {θ c : ℝ} (hB : BddAbove (Set.range f))
    (hθ : θ < 1) (hc : 0 ≤ c)
    (hcontr : ∀ M ≥ (0 : ℝ), (∀ x : X, f x ≤ M) → ∀ x : X, f x ≤ θ * M ∨ f x ≤ c) (x : X) :
    f x ≤ c := by
  set s : ℝ := max (sSup (Set.range f)) 0
  have hs0 : 0 ≤ s := le_max_right _ _
  have hfs : ∀ y : X, f y ≤ s := fun y ↦ (le_csSup hB ⟨y, rfl⟩).trans (le_max_left _ _)
  have hsup : sSup (Set.range f) ≤ max (θ * s) c :=
    Real.sSup_le (by rintro _ ⟨y, rfl⟩; exact le_max_iff.mpr (hcontr s hs0 hfs y))
      (le_max_of_le_right hc)
  have hs : s ≤ max (θ * s) c := max_le hsup (hc.trans (le_max_right _ _))
  have hsc : s ≤ c := by
    rcases le_max_iff.mp hs with hle | hle
    · have : s ≤ 0 := by nlinarith
      linarith
    · exact hle
  exact (hfs x).trans hsc

end Real
