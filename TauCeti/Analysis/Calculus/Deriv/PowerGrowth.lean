/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Growth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Growth at a singular endpoint

Near zero a bound on a power-weighted derivative gives decay of the weighted function,
even when the derivative is not integrable. This allows one to control singular radial
profiles from their flux without computing a primitive.
-/

public section

open Filter Topology Asymptotics

namespace TauCeti

/-- If `r^(n+1) f'(r) → 0` as `r → 0⁺` for a positive integer `n`, then `r^n f(r) → 0`.
No differentiability at the endpoint is needed. -/
theorem tendsto_pow_smul_nhdsGT_zero_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {n : ℕ} (hn : 0 < n)
    (hf : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt f (f' r) r)
    (h : Tendsto (fun r ↦ r ^ (n + 1) • f' r) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun r ↦ r ^ n • f r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Compare `f(1/t)` with `t^n` as `t → ∞`.
  have hd : ∀ᶠ t : ℝ in atTop,
      HasDerivAt (fun s : ℝ ↦ f s⁻¹) (-(t ^ 2)⁻¹ • f' t⁻¹) t := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_nhdsGT_zero.eventually hf]
      with t ht ht'
    exact ht'.scomp t (hasDerivAt_inv ht.ne')
  have ho : (fun t : ℝ ↦ -(t ^ 2)⁻¹ • f' t⁻¹) =o[atTop] fun t ↦ (n : ℝ) * t ^ (n - 1) := by
    rw [← isLittleO_norm_left]
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact fun he ↦ absurd he (by positivity)
    have ht := (h.comp tendsto_inv_atTop_nhdsGT_zero).norm.div_const (n : ℝ)
    rw [norm_zero, zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, norm_smul, norm_neg, inv_pow, norm_inv, norm_pow,
      Real.norm_of_nonneg ht.le]
    rw [pow_succ, ← pow_sub_one_mul hn.ne' t]
    field_simp
  have hsmall := isLittleO_atTop_of_hasDerivAt hd (.of_forall (hasDerivAt_pow n))
    ((eventually_gt_atTop 0).mono fun t ht ↦ by positivity) (tendsto_pow_atTop hn.ne') ho
  simpa [Function.comp_def, inv_pow] using
    hsmall.tendsto_inv_smul_nhds_zero.comp tendsto_inv_nhdsGT_zero

end TauCeti
