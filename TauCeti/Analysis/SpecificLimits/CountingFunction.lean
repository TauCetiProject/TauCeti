/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Order.Northcott.Enumeration

/-!
# Inverting a power law for a counting function

For a family `f` with finite sublevel sets, write `N(R)` for the number of indices with
`f i ≤ R`. If `N(R) / R ^ d → c`, then the values `r n` in nondecreasing order satisfy
`n / (r n) ^ d → c`. This allows repeated values, as occur for the lengths of integer vectors.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- Invert the asymptotics of a counting function along a nondecreasing enumeration,
counting each occurrence of a repeated value. -/
theorem tendsto_natCast_div_pow_of_tendsto_ncard {ι : Type*} {f : ι → ℝ}
    (hf : ∀ R, {i | f i ≤ R}.Finite) {e : ℕ ≃ ι} (he : Monotone (f ∘ e))
    {d : ℕ} {c : ℝ}
    (h : Tendsto (fun R : ℝ ↦ ({i | f i ≤ R}.ncard : ℝ) / R ^ d) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / f (e n) ^ d) atTop (𝓝 c) := by
  let r := f ∘ e
  have hr : Tendsto r atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le hf e.injective
  -- Counting at a slightly smaller radius excludes every tie at the current value.
  have hshift : Tendsto (fun n ↦ ({i | f i ≤ r n - 1}.ncard : ℝ) / r n ^ d) atTop (𝓝 c) := by
    have hsub := tendsto_atTop_add_const_right atTop (-1) hr
    have hratio := (tendsto_add_div_add_atTop (-1 : ℝ) 0).comp hr
    have hlim := (h.comp hsub).mul (hratio.pow d)
    rw [one_pow, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 1)] with n hn
    simp only [Function.comp_apply, add_zero, ← sub_eq_add_neg, div_pow]
    exact div_mul_div_cancel₀ (pow_ne_zero d (sub_pos.mpr hn).ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift (h.comp hr) ?_ ?_
  · filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_nonneg hn d)
    refine le_trans ?_ (ncard_Iio_nat n).le
    refine ncard_le_ncard_of_injOn e.symm (fun i hi ↦ ?_) e.symm.injective.injOn
    refine mem_Iio.mpr (lt_of_not_ge ?_)
    intro hni
    have hi' : f (e n) ≤ f i := by simpa using he hni
    exact (sub_lt_self (r n) one_pos).not_ge (hi'.trans hi)
  · filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (pow_nonneg hn d)
    refine (ncard_Iio_nat n).ge.trans ?_
    exact ncard_le_ncard_of_injOn e (fun _ hi ↦ he (le_of_lt hi)) e.injective.injOn (hf _)

end TauCeti
