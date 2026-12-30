/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.ChangeOfParameter
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Primitives of positive functions are oriented changes of parameter

Let `f` be a real function that is locally integrable on an interval `s` and positive at almost
every point of `s`. Its primitive `x ↦ ∫ r in t₀..x, f r`, for `t₀ ∈ s`, is an oriented change of
parameter from `s` onto its image. The function `f` need not be bounded below by a positive
constant, so the inverse need not be Lipschitz. An example is the arc length of an absolutely
continuous curve, where `f` is the speed.

## Main results

* `MeasureTheory.LocallyIntegrableOn.locallyAbsolutelyContinuousOn_intervalIntegral`: primitives
  are locally absolutely continuous.
* `MeasureTheory.LocallyIntegrableOn.isOrientedChangeOfParameter_intervalIntegral`: primitives of
  positive functions are oriented changes of parameter.
-/

public section

open Set TauCeti

namespace MeasureTheory.LocallyIntegrableOn

variable {s : Set ℝ} {t₀ : ℝ}

/-- The primitive, based at a point of an interval `s`, of a function that is locally integrable on
`s` is locally absolutely continuous on `s`. -/
theorem locallyAbsolutelyContinuousOn_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} (hf : LocallyIntegrableOn f s) (hs : s.OrdConnected)
    (ht₀ : t₀ ∈ s) : LocallyAbsolutelyContinuousOn (fun x ↦ ∫ r in t₀..x, f r) s := by
  refine hs.locallyAbsolutelyContinuousOn_iff.2 fun a ha b hb hab ↦ ?_
  -- The primitive is absolutely continuous on the hull of `a`, `b` and `t₀`.
  have hmin : min a t₀ ∈ s := min_rec' (· ∈ s) ha ht₀
  have hmax : max b t₀ ∈ s := max_rec' (· ∈ s) hb ht₀
  have hle : min a t₀ ≤ max b t₀ := (min_le_right _ _).trans (le_max_right _ _)
  refine ((hf.intervalIntegrable
    (hs.uIcc_subset hmin hmax)).absolutelyContinuousOnInterval_intervalIntegral' (c := t₀) ?_).mono
    ?_
  · rw [uIcc_of_le hle]
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [uIcc_of_le hle, uIcc_of_le hab]
    exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)

/-- **Primitives of positive functions.** Let `f` be locally integrable on an interval `s` and
positive at almost every point of `s`. Its primitive based at a point of `s` is an oriented change
of parameter from `s` onto its image. -/
theorem isOrientedChangeOfParameter_intervalIntegral {f : ℝ → ℝ} (hf : LocallyIntegrableOn f s)
    (hs : s.OrdConnected) (ht₀ : t₀ ∈ s) (hpos : ∀ᵐ x, x ∈ s → 0 < f x) :
    IsOrientedChangeOfParameter (fun x ↦ ∫ r in t₀..x, f r) s
      ((fun x ↦ ∫ r in t₀..x, f r) '' s) := by
  have hint : ∀ a ∈ s, ∀ b ∈ s, IntervalIntegrable f volume a b := fun a ha b hb ↦
    hf.intervalIntegrable (hs.uIcc_subset ha hb)
  refine .of_monotoneOn hs (fun x hx y hy hxy ↦ ?_)
    (hf.locallyAbsolutelyContinuousOn_intervalIntegral hs ht₀) ?_
  · rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hint _ ht₀ _ hy)
      (hint _ ht₀ _ hx)]
    refine intervalIntegral.integral_nonneg_of_ae_restrict hxy ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hpos] with r hr hrs using (hr (hs.out hx hy hrs)).le
  · filter_upwards [(ae_restrict_iff' hs.measurableSet).1 (hs.ae_hasDerivAt_integral hint), hpos]
      with x hx hposx hxs
    rw [(hx hxs t₀ ht₀).deriv]
    exact hposx hxs

end MeasureTheory.LocallyIntegrableOn
