/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The second-order expansion of a flow, uniformly in the initial value

Let `v` be a globally Lipschitz vector field on a Banach space with flow `φ`
(`TauCeti.flowOfLipschitz`). If `v x = v y + v' (x - y) + O(‖x - y‖²)` as `x → y`, for instance if
`v` is `C²` at `y`, then
`φₜ x = x + t • v y + t • v' (x - y) + (t² / 2) • v' (v y) + O(‖(t, x) - (0, y)‖³)`
as `(t, x) → (0, y)`. The initial value `x` varies together with the time, so the expansion can be
composed: this is what the local error of splitting methods needs.

The first-order remainder `φₜ x - x - t • v y` is `O(‖(t, x) - (0, y)‖²)`, by the first-order
expansion at `y` and the Lipschitz bound for the displacement. Substituting this into the expansion
of `v` shows that the derivative in `t` of the second-order remainder is `O(‖(t, x) - (0, y)‖²)`,
and the mean value inequality on the segment from `0` to `t` gives the claim.

## Main results

* `TauCeti.flowOfLipschitz_sub_sub_smul_isBigO_norm_sq`: the first-order expansion.
* `TauCeti.flowOfLipschitz_sub_isBigO_norm_pow_three`: the second-order expansion.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer Series
  in Computational Mathematics 31, Springer, 2006, Section II.5, pp. 47–48.
-/

public section

open Asymptotics Filter Set Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : E → E} {K : ℝ≥0}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem fst_isBigO_norm_sub (y : E) :
    (fun p : ℝ × E ↦ p.1) =O[𝓝 (0, y)] fun p ↦ ‖p - (0, y)‖ :=
  isBigO_of_le _ fun p ↦ by
    have h := norm_fst_le (p - ((0 : ℝ), y))
    rw [show (p - ((0 : ℝ), y)).1 = p.1 from sub_zero p.1] at h
    exact h.trans (le_abs_self _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem snd_sub_isBigO_norm_sub (y : E) :
    (fun p : ℝ × E ↦ p.2 - y) =O[𝓝 (0, y)] fun p ↦ ‖p - (0, y)‖ :=
  isBigO_of_le _ fun p ↦ (norm_snd_le (p - (0, y))).trans (le_abs_self _)

/-- **First-order expansion of the flow, uniformly in the initial value.** For a Lipschitz vector
field `v`, the displacement of `x` along the flow is `t • v y` up to `O(‖(t, x) - (0, y)‖²)` as
`(t, x) → (0, y)`. -/
theorem flowOfLipschitz_sub_sub_smul_isBigO_norm_sq (hv : LipschitzWith K v) (y : E) :
    (fun p : ℝ × E ↦ flowOfLipschitz v hv p.1 p.2 - p.2 - p.1 • v y) =O[𝓝 (0, y)]
      fun p ↦ ‖p - (0, y)‖ ^ 2 := by
  have hr1 := fst_isBigO_norm_sub y
  have hfst : Tendsto (Prod.fst : ℝ × E → ℝ) (𝓝 (0, y)) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hexp : (fun p : ℝ × E ↦ Real.exp (K * |p.1|) - 1) =O[𝓝 (0, y)] fun p ↦ p.1 := by
    have hc : Tendsto (fun p : ℝ × E ↦ (K : ℝ) * |p.1|) (𝓝 (0, y)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact Real.isBigO_exp_comp_sub_one hc
      (isBigO_of_le' (c := K) (g := fun p : ℝ × E ↦ p.1) _ fun p ↦ by simp)
  -- The displacement of `x` is that of `y` up to `O(|t| ‖x - y‖)`.
  have hmove : (fun p : ℝ × E ↦ (flowOfLipschitz v hv p.1 p.2 - p.2) -
      (flowOfLipschitz v hv p.1 y - y)) =O[𝓝 (0, y)] fun p ↦ ‖p - (0, y)‖ ^ 2 := by
    refine (isBigO_of_le' (c := 1) _ fun p ↦ ?_).trans
      (((hexp.trans hr1).mul (snd_sub_isBigO_norm_sub y).norm_left).congr_right
        fun p ↦ (sq ‖p - (0, y)‖).symm)
    simpa only [one_mul, Real.norm_eq_abs] using
      (norm_flowOfLipschitz_sub_sub_le hv p.1 p.2 y).trans (le_abs_self _)
  refine (hmove.add (((flowOfLipschitz_sub_sub_smul_isBigO hv y).comp_tendsto hfst).trans
    (hr1.pow 2))).congr_left fun p ↦ ?_
  simp only [Function.comp_apply]
  abel

/-- The vector field along the flow, expanded to first order at `y`. -/
private theorem comp_flowOfLipschitz_sub_isBigO_norm_sq (hv : LipschitzWith K v) {y : E}
    {v' : E →L[ℝ] E} (hv' : (fun x ↦ v x - v y - v' (x - y)) =O[𝓝 y] fun x ↦ ‖x - y‖ ^ 2) :
    (fun p : ℝ × E ↦ v (flowOfLipschitz v hv p.1 p.2) -
      (v y + v' (p.2 - y) + p.1 • v' (v y))) =O[𝓝 (0, y)] fun p ↦ ‖p - (0, y)‖ ^ 2 := by
  set r : ℝ × E → ℝ := fun p ↦ ‖p - (0, y)‖
  have hr0 : Tendsto r (𝓝 (0, y)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp [r])
  have h1 := flowOfLipschitz_sub_sub_smul_isBigO_norm_sq hv y
  have h2 : (fun p : ℝ × E ↦ flowOfLipschitz v hv p.1 p.2 - y) =O[𝓝 (0, y)] r := by
    have hsq : (fun p ↦ r p ^ 2) =O[𝓝 (0, y)] r := by
      simpa only [sq, one_mul] using (hr0.isBigO_one ℝ).mul (isBigO_refl r (𝓝 (0, y)))
    refine (((h1.trans hsq).add (snd_sub_isBigO_norm_sub y)).add
      (((fst_isBigO_norm_sub y).smul (isBigO_refl (fun _ ↦ v y) _)).trans
        (isBigO_of_le' (c := ‖v y‖) _ fun p ↦ by
          simp [r, norm_smul, mul_comm]))).congr_left fun p ↦ ?_
    abel
  have ht : Tendsto (fun p : ℝ × E ↦ flowOfLipschitz v hv p.1 p.2) (𝓝 (0, y)) (𝓝 y) := by
    simpa using (h2.trans_tendsto hr0).add_const y
  refine ((((hv'.comp_tendsto ht).trans (h2.norm_left.pow 2)).add
    ((v'.isBigO_comp _ _).trans h1))).congr_left fun p ↦ ?_
  simp only [Function.comp_apply, map_sub, map_smul]
  abel

/-- **Second-order expansion of the flow, uniformly in the initial value.** Let `v` be a Lipschitz
vector field with a second-order expansion `v x = v y + v' (x - y) + O(‖x - y‖²)` at `y`. Then
`φₜ x = x + t • v y + t • v' (x - y) + (t² / 2) • v' (v y) + O(‖(t, x) - (0, y)‖³)` as
`(t, x) → (0, y)`. -/
theorem flowOfLipschitz_sub_isBigO_norm_pow_three (hv : LipschitzWith K v) {y : E} {v' : E →L[ℝ] E}
    (hv' : (fun x ↦ v x - v y - v' (x - y)) =O[𝓝 y] fun x ↦ ‖x - y‖ ^ 2) :
    (fun p : ℝ × E ↦ flowOfLipschitz v hv p.1 p.2 -
        (p.2 + p.1 • v y + p.1 • v' (p.2 - y) + (p.1 ^ 2 / 2) • v' (v y))) =O[𝓝 (0, y)]
      fun p ↦ ‖p - (0, y)‖ ^ 3 := by
  set r : ℝ × E → ℝ := fun p ↦ ‖p - (0, y)‖
  have hfst_le (p : ℝ × E) : ‖p.1‖ ≤ r p := by
    have h := norm_fst_le (p - ((0 : ℝ), y))
    rwa [show (p - ((0 : ℝ), y)).1 = p.1 from sub_zero p.1] at h
  -- The derivative in `t` of the difference is `O(r²)`.
  obtain ⟨C, hC0, hC⟩ := (comp_flowOfLipschitz_sub_isBigO_norm_sq hv hv').exists_nonneg
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 hC.bound
  refine IsBigO.of_bound C (Metric.eventually_nhds_iff.2 ⟨ε, hε, fun p hp ↦ ?_⟩)
  have hle (τ : ℝ) (hτ : τ ∈ uIcc 0 p.1) : r (τ, p.2) ≤ r p := by
    have : |τ| ≤ |p.1| := by simpa using abs_sub_left_of_mem_uIcc hτ
    simpa [r, Prod.norm_def] using max_le_max_right ‖p.2 - y‖ this
  have key := (convex_uIcc 0 p.1).norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (C := C * r p ^ 2)
    (f := fun τ ↦ flowOfLipschitz v hv τ p.2 -
      (p.2 + τ • v y + τ • v' (p.2 - y) + (τ ^ 2 / 2) • v' (v y)))
    (f' := fun τ ↦ v (flowOfLipschitz v hv τ p.2) - (v y + v' (p.2 - y) + τ • v' (v y)))
    (fun τ _ ↦ ?_) (fun τ hτ ↦ ?_) left_mem_uIcc right_mem_uIcc
  · refine le_trans (by simpa using key) ((mul_le_mul_of_nonneg_left (hfst_le p)
      (mul_nonneg hC0 (sq_nonneg _))).trans_eq ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    ring
  · have h := (((((hasDerivAt_id' τ).smul_const (v y)).const_add p.2).add
      ((hasDerivAt_id' τ).smul_const (v' (p.2 - y)))).add
        (((hasDerivAt_pow 2 τ).div_const 2).smul_const (v' (v y))))
    refine ((hasDerivAt_flowOfLipschitz hv p.2 τ).sub h).hasDerivWithinAt.congr_deriv ?_
    simp
  · have hτp : dist (τ, p.2) (0, y) < ε := by
      rw [dist_eq_norm] at hp ⊢
      exact (hle τ hτ).trans_lt hp
    refine (hP hτp).trans ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact hle τ hτ

end TauCeti
