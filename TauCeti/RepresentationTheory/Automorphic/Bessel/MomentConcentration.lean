/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Data.Finset.PartialIntersection
import Mathlib.Tactic.Linarith

/-!
# Concentration of a second moment on intersections of fixers

The full second moment is controlled by testing partial intersections of the local vector
fixers. If a further fixer captures too much of the moment, include it and charge its loss
against a factor in the bound. At a selected intersection, either every place has been used,
or the open-cell estimate can be combined with a relative estimate for its complement.

This is the concentration and absorption argument of `New.Filling.sum_secondMoment_le` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/MomentBounds.lean).
-/

public section

open Finset

namespace TauCeti.Bessel

open Classical in
/-- Assemble the whole-group second-moment bound from three estimates on intersections of
fixers: the bound at a full assignment, the open-cell bound at a partial assignment, and the
relative bound off the open cell when no single extension at some unused place is heavy.

Here `β` is the moment at each group element, with nonnegative total. The set `A i d` fixes
vector `d` at place `i`, `U` consists of the open reductions, and `C` is the main moment.
For the Bessel estimate the concentration factor `r` is `b ^ (6 * k)`. -/
theorem sum_secondMoment_le {ι G : Type*} [Fintype ι] [Fintype G] {D : ι → Type*}
    (A : (i : ι) → D i → Finset G) (U : Finset G) (β : G → ℝ) (hβ : 0 ≤ ∑ g, β g)
    {r b C : ℝ} (hr : 0 ≤ r) (hb : 9 ≤ 4 * b ^ 4)
    (hfull : ∀ v : (i : ι) → Option (D i), (∀ i, v i ≠ none) →
      r ^ #{i | (v i).isSome} * (∑ g ∈ univ.partialIntersection A v, β g) ≤ C)
    (hopen : ∀ (v : (i : ι) → Option (D i)) (i : ι), v i = none →
      r ^ #{j | (v j).isSome} * (∑ g ∈ univ.partialIntersection A v ∩ U, β g) ≤
        (1 + 4 / b ^ 4) * C)
    (hclosed : ∀ (v : (i : ι) → Option (D i)) (i : ι), v i = none →
      (∀ d, r * (∑ g ∈ univ.partialIntersection A v ∩ A i d, β g) ≤
        ∑ g ∈ univ.partialIntersection A v, β g) →
      (∑ g ∈ univ.partialIntersection A v \ U, β g) ≤
        (∑ g ∈ univ.partialIntersection A v, β g) / b ^ 4) :
    ∑ g, β g ≤ (1 + 9 / b ^ 4) * C := by
  obtain ⟨v, hmass, hlight⟩ := univ.exists_partialIntersection_sum_le A β hr
  have hden : 0 < b ^ 4 := by linarith
  have hgap : 0 < b ^ 4 - 1 := by linarith
  by_cases hv : ∀ i, v i ≠ none
  · have h := hmass.trans (hfull v hv)
    exact h.trans (le_mul_of_one_le_left (hβ.trans h)
      (le_add_of_nonneg_right (div_nonneg (by norm_num) hden.le)))
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    let s := univ.partialIntersection A v
    let K := r ^ #{j | (v j).isSome}
    let Y := K * ∑ g ∈ s, β g
    have hrec : Y ≤ (1 + 4 / b ^ 4) * C + Y / b ^ 4 := by
      calc
        Y = K * (∑ g ∈ s ∩ U, β g) + K * (∑ g ∈ s \ U, β g) := by
          rw [← mul_add, sum_inter_add_sum_sdiff]
        _ ≤ (1 + 4 / b ^ 4) * C + Y / b ^ 4 := by
          have hK : 0 ≤ K := pow_nonneg hr _
          have hsmall := mul_le_mul_of_nonneg_left (hclosed v i hi (hlight i hi)) hK
          exact add_le_add (hopen v i hi) (by simpa only [← mul_div_assoc] using hsmall)
    -- Move the relative error to the left before comparing the coefficients of `C`.
    have hden_mul (t : ℝ) : b ^ 4 * (t / b ^ 4) = t := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden.ne']
    have hclear (t : ℝ) : b ^ 4 * (1 + t / b ^ 4) = b ^ 4 + t := by
      rw [mul_add, mul_one, hden_mul]
    have hscaled : (b ^ 4 - 1) * Y ≤ (b ^ 4 + 4) * C := by
      have h : b ^ 4 * Y ≤ (b ^ 4 + 4) * C + Y := calc
        _ ≤ b ^ 4 * ((1 + 4 / b ^ 4) * C + Y / b ^ 4) :=
          mul_le_mul_of_nonneg_left hrec hden.le
        _ = (b ^ 4 + 4) * C + Y := by
          rw [mul_add, ← mul_assoc (b ^ 4) (1 + 4 / b ^ 4) C, hclear, hden_mul]
      linarith only [h]
    have hY : 0 ≤ Y := hβ.trans hmass
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_right
      ((mul_nonneg hgap.le hY).trans hscaled) (by linarith)
    have hcoeff : b ^ 4 + 4 ≤ (b ^ 4 - 1) * (1 + 9 / b ^ 4) := by
      apply le_of_mul_le_mul_right _ hden
      rw [mul_assoc, mul_comm (1 + 9 / b ^ 4), hclear]
      linarith only [hb]
    have hYle : Y ≤ (1 + 9 / b ^ 4) * C := by
      exact le_of_mul_le_mul_left (hscaled.trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff hC)) hgap
    exact hmass.trans hYle

end TauCeti.Bessel
