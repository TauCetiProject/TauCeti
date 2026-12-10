/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The `q`-expansion coefficients of a finite sum of cusp forms

At a strict period `h` of `Γ`, the coefficient `aₙ` of a finite sum of cusp forms of the same
weight is the sum of their coefficients `aₙ`. For `0 < h` the cusp functions are analytic at `0`,
so their Taylor coefficients add (`UpperHalfPlane.qExpansion_add`). For `h ≤ 0` the points
`invQParam h q` with `‖q‖ < 1` lie off the upper half-plane, where `UpperHalfPlane.ofComplex`
takes its junk value, so the cusp functions are constant near `0` and the coefficients add as well.

## Main results

* `CuspForm.qExpansion_coeff_sum`: `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §1.2.
-/

public section

open UpperHalfPlane Filter Topology Function

/-- **The coefficients of a finite sum of cusp forms are the sums of their coefficients**: at a
strict period `h`, `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`. -/
theorem CuspForm.qExpansion_coeff_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ}
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k)
    (n : ℕ) :
    (qExpansion h ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion h ⇑(F i)).coeff n := by
  have hF (f : CuspForm Γ k) : AnalyticAt ℂ (cuspFunction h f) 0 := by
    rcases lt_or_ge 0 h with hh | hh
    · exact ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ
    -- for `h ≤ 0`, `invQParam h` maps the unit disc off `ℍ`, where `ofComplex` is constant
    have hg : (⇑f ∘ ofComplex) ∘ Periodic.invQParam h =ᶠ[𝓝 0] fun _ ↦ (⇑f ∘ ofComplex) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
      refine comp_ofComplex_of_im_le_zero f _ _ ?_ (by simp)
      rw [Periodic.im_invQParam]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (neg_nonneg.mpr hh) (by positivity))
        (Real.log_nonpos (norm_nonneg q) (mem_ball_zero_iff.mp hq).le)
    refine (analyticAt_const (v := (⇑f ∘ ofComplex) 0)).congr ?_
    filter_upwards [hg] with q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp only [cuspFunction, Periodic.cuspFunction, update_self]
      exact ((tendsto_const_nhds.congr' (hg.filter_mono nhdsWithin_le_nhds).symm).limUnder_eq).symm
    · rw [cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
      exact hq.symm
  classical
  induction s using Finset.induction_on with
  | empty => simp [qExpansion_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, FunLike.coe_add, qExpansion_add (hF _) (hF _),
      map_add, ih]
