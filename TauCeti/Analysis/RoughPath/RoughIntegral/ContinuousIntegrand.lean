/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.RoughPath.YoungIntegral.Basic

/-!
# The rough integral of a continuous integrand against a canonical lift

Let `X : ℝ → ℝ^d` be of class `C¹`, with canonical lift
`canonicalLift X s t = ∫_s^t (X r - X s) ⊗ X' r dr`. For an integrand controlled by `X`, the rough
integral against the canonical lift is the Riemann integral `∫_s^t Y r (X' r) dr`
(`TauCeti.roughIntegral_canonicalLift`). This file proves the same identity for every continuous
integrand `Y` and every bounded `Y'` in the place of the Gubinelli derivative: no Hölder condition
on `Y` or `Y'`, and no relation between them, is needed. The canonical lift is `O((v - u) ^ 2)` over
`[u, v]`, so the second-level terms contribute `O(2 ^ (-n))` to the dyadic sum of level `n`, and
the first-level terms form a Riemann–Stieltjes sum of `Y` against `X`.

This applies to integrands `f(Y)` for which `f` is only locally Lipschitz, where the pair of `f(Y)`
and its Gubinelli derivative need not be controlled by `X`.

## Main results

* `TauCeti.norm_canonicalLift_le`: `‖canonicalLift X s t‖ ≤ (M (t - s)) ^ 2` if `‖X'‖ ≤ M` on
  `[s, t]`.
* `TauCeti.tendsto_map_dyadicSum_roughIncrement_canonicalLift`: convergence of the dyadic sums of
  the rough integral of a continuous `Y`, with any bounded `Y'`, after a continuous linear map into
  a complete space.
* `TauCeti.roughIntegral_canonicalLift_of_continuousOn`: the rough integral of a continuous `Y`,
  with any bounded `Y'`, against the canonical lift of `X` is `∫_s^t Y r (X' r) dr`.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, Section 4.2
  (the rough integral is the Riemann–Stieltjes integral for smooth paths).
-/

public section

open Filter Set Topology

namespace TauCeti

open RoughPath

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : ℝ → Vec d}

/-- If the derivative of a differentiable path `X` is bounded by `M` on `[s, t]`, then its
canonical lift over `[s, t]` is at most `(M (t - s)) ^ 2`. -/
theorem norm_canonicalLift_le (hX : Differentiable ℝ X) {s t M : ℝ} (hst : s ≤ t)
    (hM : ∀ r ∈ Icc s t, ‖deriv X r‖ ≤ M) : ‖canonicalLift X s t‖ ≤ (M * (t - s)) ^ 2 := by
  have hs : s ∈ Icc s t := left_mem_Icc.2 hst
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs)
  have h : ‖canonicalLift X s t‖ ≤ M * (t - s) * M * |t - s| := by
    rw [canonicalLift_def]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    rw [uIoc_of_le hst] at hr
    have hr' : r ∈ Icc s t := Ioc_subset_Icc_self hr
    rw [norm_outer]
    refine mul_le_mul ?_ (hM r hr') (norm_nonneg _) (mul_nonneg hM0 (sub_nonneg.2 hst))
    refine ((convex_Icc s t).norm_image_sub_le_of_norm_deriv_le (fun x _ ↦ hX x) hM hs hr').trans ?_
    rw [Real.norm_of_nonneg (sub_nonneg.2 hr.1.le)]
    gcongr
    exact hr.2
  rw [abs_of_nonneg (sub_nonneg.2 hst)] at h
  exact h.trans_eq (by ring)

/-- For a `C¹` path `X` and a bounded `Y'`, the dyadic sums of the second-level terms
`contract2 (Y' u) (canonicalLift X u v)` tend to `0`. -/
private theorem tendsto_dyadicSum_contract2_canonicalLift (hX : ContDiff ℝ 1 X)
    {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} {s t C : ℝ} (hst : s ≤ t)
    (hC : ∀ r ∈ Icc s t, ‖Y' r‖ ≤ C) :
    Tendsto (dyadicSum (fun u v ↦ contract2 (Y' u) (canonicalLift X u v)) s t) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hX.continuous_deriv le_rfl).continuousOn (s := Icc s t)
  have hlim : Tendsto (fun n : ℕ ↦ d ^ 2 * C * (M * (t - s)) ^ 2 / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [dyadicSum_eq_sum_dyadicNode]
  have hpiece : ∀ k ∈ Finset.range (2 ^ n), ‖contract2 (Y' (dyadicNode s t n k))
      (canonicalLift X (dyadicNode s t n k) (dyadicNode s t n (k + 1)))‖ ≤
        d ^ 2 * C * (M * ((t - s) / 2 ^ n)) ^ 2 := fun k hk ↦ by
    have hk := Finset.mem_range.1 hk
    have hu := dyadicNode_mem_Icc hst hk.le
    have hv := dyadicNode_mem_Icc hst (Nat.succ_le_of_lt hk)
    have hXX := norm_canonicalLift_le (hX.differentiable one_ne_zero)
      (monotone_dyadicNode hst n k.le_succ) fun r hr ↦ hM r ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
    rw [dyadicNode_succ, add_sub_cancel_left, ← dyadicNode_succ] at hXX
    have hC0 : 0 ≤ C := (norm_nonneg (Y' _)).trans (hC _ hu)
    refine (norm_contract2_le _ _).trans ?_
    gcongr
    exact hC _ hu
  refine (norm_sum_le_of_le _ hpiece).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

/-- For a `C¹` path `X`, a `Y` that is continuous on `[s, t]` and a `Y'` that is bounded on
`[s, t]`, the images under a continuous linear map `J` into a complete space of the dyadic sums that
define the rough integral of `(Y, Y')` against the canonical lift of `X` converge to
`∫_s^t J (Y r (X' r)) dr`. The values of `Y` and `Y'` need not lie in a complete space. -/
theorem tendsto_map_dyadicSum_roughIncrement_canonicalLift {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] (J : W →L[ℝ] G) (hX : ContDiff ℝ 1 X)
    {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} {s t : ℝ} (hst : s ≤ t)
    (hY : ContinuousOn Y (Icc s t)) (hY' : ∃ C, ∀ r ∈ Icc s t, ‖Y' r‖ ≤ C) :
    Tendsto (fun n ↦ J (dyadicSum (roughIncrement X (canonicalLift X) Y Y') s t n)) atTop
      (𝓝 (∫ r in s..t, J (Y r (deriv X r)))) := by
  obtain ⟨C, hC⟩ := hY'
  have h₁ := tendsto_dyadicSum_intervalIntegral (Y := fun r ↦ J.comp (Y r)) hst
    hX.continuous.continuousOn (fun r _ ↦ (hX.differentiable one_ne_zero r).hasDerivAt)
    (hX.continuous_deriv le_rfl).continuousOn (continuousOn_const.clm_comp hY)
  have h₂ := (J.continuous.tendsto 0).comp (tendsto_dyadicSum_contract2_canonicalLift hX hst hC)
  rw [map_zero] at h₂
  have h := h₁.add h₂
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [dyadicSum_def, roughIncrement_def, Finset.sum_add_distrib, map_add, map_sum,
    Function.comp_apply, ContinuousLinearMap.comp_apply]

/-- **Consistency of the rough integral** for a continuous integrand. For a `C¹` path `X`, a `Y`
that is continuous on `[s, t]` and a `Y'` that is bounded on `[s, t]`, the rough integral of
`(Y, Y')` over `[s, t]` against the canonical lift of `X` is the Riemann integral
`∫_s^t Y r (X' r) dr`. -/
theorem roughIntegral_canonicalLift_of_continuousOn [CompleteSpace W] (hX : ContDiff ℝ 1 X)
    {Y : ℝ → Vec d →L[ℝ] W} {Y' : ℝ → Vec d →L[ℝ] Vec d →L[ℝ] W} {s t : ℝ} (hst : s ≤ t)
    (hY : ContinuousOn Y (Icc s t)) (hY' : ∃ C, ∀ r ∈ Icc s t, ‖Y' r‖ ≤ C) :
    roughIntegral X (canonicalLift X) Y Y' s t = ∫ r in s..t, Y r (deriv X r) := by
  rw [roughIntegral_def, sewing_def]
  exact (tendsto_map_dyadicSum_roughIncrement_canonicalLift (.id ℝ W) hX hst hY hY').limUnder_eq

end TauCeti
