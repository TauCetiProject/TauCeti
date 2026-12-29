/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Divergence from a reciprocal derivative bound

A positive multiple of the reciprocal of the remaining time is a borderline
nonintegrable rate. Comparing a primitive with a logarithm only requires the
derivative bound on a left neighbourhood of the terminal time.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- If the derivative eventually dominates a positive multiple of `1 / (T - t)`,
then the function tends to positive infinity from the left at `T`. -/
theorem tendsto_atTop_of_div_sub_le_deriv {f f' : ℝ → ℝ} {T c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ t in 𝓝[<] T, HasDerivAt f (f' t) t)
    (hle : ∀ᶠ t in 𝓝[<] T, c / (T - t) ≤ f' t) :
    Tendsto f (𝓝[<] T) atTop := by
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hf.and hle)
  let F := fun t ↦ f t + c * Real.log (T - t)
  have hd (t) (ht : t ∈ Ioo a T) : HasDerivAt F (f' t - c / (T - t)) t := by
    have hl := ((hasDerivAt_id' t).const_sub T).log (sub_pos.mpr ht.2).ne'
    simpa only [F, neg_mul, one_mul, mul_neg, sub_eq_add_neg, div_eq_mul_inv] using
      (h ht).1.fun_add (hl.const_mul c)
  have hm : MonotoneOn F (Ioo a T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo a T)
    · exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (h (interior_subset ht)).2
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hzero : Tendsto (fun t ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := T)).sub
        (tendsto_id.mono_right (nhdsWithin_le_nhds (a := T) (s := Iio T)))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp hzero).const_mul_atBot hc
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (F b)
    (tendsto_neg_atTop_iff.mpr hlog))
  filter_upwards [Ioo_mem_nhdsLT hb] with t ht
  rw [← sub_eq_add_neg]
  exact sub_le_iff_le_add.mpr (hm ⟨hab, hb⟩ ⟨hab.trans ht.1, ht.2⟩ ht.1.le)

end TauCeti
