/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Order.Northcott.Enumeration

/-!
# Inverting counting function asymptotics

For a family `f` with finite sublevel sets, write `N(R)` for the number of indices with
`f i ≤ R`. Suppose the scale `g` satisfies `g (R - 1) / g R → 1`, as for powers of `R` or
powers with logarithmic factors. If `N(R) / g R → c`, then the values `r n` in nondecreasing
order satisfy `n / g (r n) → c`. This allows repeated values, as for integer vector lengths.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Invert the asymptotics of a counting function along a nondecreasing enumeration,
counting each occurrence of a repeated value. -/
theorem tendsto_natCast_div_of_tendsto_ncard {ι : Type*} {f : ι → ℝ}
    (hf : ∀ R, {i | f i ≤ R}.Finite) {e : ℕ ≃ ι} (he : Monotone (f ∘ e))
    {g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto (fun R ↦ g (R - 1) / g R) atTop (𝓝 1))
    (h : Tendsto (fun R : ℝ ↦ ({i | f i ≤ R}.ncard : ℝ) / g R) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / g (f (e n))) atTop (𝓝 c) := by
  let r := f ∘ e
  have hr : Tendsto r atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le hf e.injective
  -- Counting at a slightly smaller radius excludes every tie at the current value.
  have hshift : Tendsto (fun n ↦ ({i | f i ≤ r n - 1}.ncard : ℝ) / g (r n)) atTop (𝓝 c) := by
    have hsub : Tendsto (fun n ↦ r n - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hr
    have hlim := (h.comp hsub).mul (hg.comp hr)
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [(hg.comp hr).eventually_ne one_ne_zero] with n hn
    exact div_mul_div_cancel₀ (div_ne_zero_iff.mp hn).1
  -- The distance between the two normalized counts bounds the error for either sign of g.
  have hgap := (h.comp hr).dist hshift
  rw [dist_self] at hgap
  refine (h.comp hr).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hgap)
  have hlo : ({i | f i ≤ r n - 1}.ncard : ℝ) ≤ n := by
    refine Nat.cast_le.mpr (le_trans ?_ (ncard_Iio_nat n).le)
    refine ncard_le_ncard_of_injOn e.symm (fun i hi ↦ ?_) e.symm.injective.injOn
    refine mem_Iio.mpr (lt_of_not_ge ?_)
    intro hni
    have hi' : f (e n) ≤ f i := by simpa using he hni
    exact (sub_lt_self (r n) one_pos).not_ge (hi'.trans hi)
  have hhi : (n : ℝ) ≤ {i | f i ≤ r n}.ncard := by
    refine Nat.cast_le.mpr ((ncard_Iio_nat n).ge.trans ?_)
    exact ncard_le_ncard_of_injOn e (fun _ hi ↦ he (le_of_lt hi)) e.injective.injOn (hf _)
  simp only [r, Function.comp_apply, Real.dist_eq, ← sub_div, abs_div] at hlo hhi ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hhi), abs_of_nonneg (sub_nonneg.mpr (hlo.trans hhi))]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hlo _) (abs_nonneg _)

end TauCeti
