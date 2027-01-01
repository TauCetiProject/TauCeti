/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.LaplaceTransform.Watson.Basic
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq

/-!
# Laplace transform of the binomial weight `(1 − t²)^a` on the unit interval

`Complex.hasAsymptoticExpansion_laplace_one_sub_sq_cpow` applies Watson's lemma to the
binomial expansion at zero after extending the weight by zero beyond the interval.
This is the integral step in the expansion of the modified Struve function (DLMF 11.6.2),
following `struveM_asymptotic` in B. Braams, `lean-DLMF`, `DLMF/Struve/Asymptotics/Watson.lean`.
-/

public section

open Asymptotics Bornology Filter Finset MeasureTheory TauCeti
open scoped Real Topology

namespace Complex

/-- The binomial expansion of the weight `(1 − t²)^a` at `t = 0`, in the form of Watson's lemma. -/
private theorem isBigO_indicator_one_sub_sq_cpow (a : ℂ) (N : ℕ) :
    (fun t : ℝ => (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ a) t -
        ∑ k ∈ range N, (-1) ^ k * Ring.choose a k * (t : ℂ) ^ ((2 * k + 1 : ℂ) - 1))
      =O[𝓝[>] 0] fun t => t ^ ((2 * N + 1 : ℂ).re - 1) := by
  have hsq : Tendsto (fun t : ℝ => -(t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ((isBigO_one_add_cpow_sub_sum a N).comp_tendsto hsq).congr' ?_ .rfl |>.trans ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [Function.comp_apply, ← sub_eq_add_neg, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self ht)]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [add_sub_cancel_right, show (2 * k : ℂ) = (2 * k : ℕ) by push_cast; rfl, cpow_natCast,
      neg_pow, pow_mul]
    ring
  · refine .of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hre : (2 * N + 1 : ℂ).re - 1 = (2 * N : ℕ) := by simp
    rw [Function.comp_apply, hre, Real.rpow_natCast, one_mul, norm_pow, norm_neg, norm_pow,
      norm_real, norm_pow, pow_mul]

/-- For `Re a > −1`, the Laplace integral of `(1 − t²)^a` over `[0, 1]` has an expansion
in odd inverse powers of `z` as `z → ∞` in every sector `|arg z| ≤ π/2 − δ` with `δ > 0`. -/
theorem hasAsymptoticExpansion_laplace_one_sub_sq_cpow {a : ℂ} (ha : -1 < a.re)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun k z => z ^ (-(2 * k + 1 : ℂ)))
      (fun k => Gamma (2 * k + 1) * ((-1) ^ k * Ring.choose a k))
      fun z => ∫ t in (0 : ℝ)..1, exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ a := by
  have heq (z : ℂ) : (∫ t in (0 : ℝ)..1, exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ a) =
      ∫ t in Set.Ioi (0 : ℝ), exp (-(z * t)) *
        (Set.Ioc 0 1).indicator (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ a) t := by
    simp_rw [← Set.indicator_mul_right _ (fun t : ℝ => exp (-(z * t)))]
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le zero_le_one]
  simp_rw [heq]
  refine hasAsymptoticExpansion_laplace_sector_of_re_pos (α := fun k => 2 * k + 1) (σ := 0)
    (fun k => ?_) hδ ?_ (isBigO_indicator_one_sub_sq_cpow a)
  · simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re]
    positivity
  · simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
    exact ((integrable_indicator_iff measurableSet_Ioc).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_one_sub_sq_cpow ha))).integrableOn

end Complex
