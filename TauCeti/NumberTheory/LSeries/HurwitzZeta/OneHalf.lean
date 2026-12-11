/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The even Hurwitz zeta functions at `a = 1 / 2`

At the half period `a = 1 / 2` the even Hurwitz zeta function and the cosine zeta function are
multiples of the Riemann zeta function:

* `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for every `s ≠ 1`, where for `Re s > 1` the left
  side is `∑_{n ≥ 0} (n + 1/2)⁻ˢ`;
* `cosZeta (1 / 2) s = ∑_{n ≥ 1} (-1)ⁿ n⁻ˢ = -(1 - 2 ^ (1 - s)) ζ(s)`, for every `s ≠ 1`, and
  `cosZeta (1 / 2) 1 = -log 2`. At `s = 1` the right side is not the value of the left side,
  since Mathlib's `riemannZeta 1` is a junk value: `log 2` is the limit of
  `(1 - 2 ^ (1 - s)) ζ(s)` as `s → 1`.

The theta kernel `cosKernel (1 / 2) t = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` tends to `0` as `t → 0+`.

## Main results

* `Complex.eq_of_differentiableAt_of_eqOn_one_lt_re`: two functions holomorphic on `ℂ \ {1}`
  that agree for `Re s > 1` agree on `ℂ \ {1}`.
* `HurwitzZeta.hurwitzZetaEven_one_half`: `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for
  `s ≠ 1`.
* `HurwitzZeta.cosZeta_one_half`: `cosZeta (1 / 2) s = -(1 - 2 ^ (1 - s)) ζ(s)` for `s ≠ 1`.
* `HurwitzZeta.cosZeta_one_half_one`: `cosZeta (1 / 2) 1 = -log 2`.
* `HurwitzZeta.tendsto_cosKernel_one_half_nhdsGT_zero`: `cosKernel (1 / 2) t → 0` as `t → 0+`.

## References

* NIST *Digital Library of Mathematical Functions*, §25.2 (25.2.3) and §25.11.
* B. Braams, `lean-DLMF`, `DLMF/Theta/Integrals.lean`
  <https://github.com/bjbraams/lean-DLMF>, for the limit of the kernel and the value at `s = 1`.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace HurwitzZeta

/-- The half period `1 / 2` is not `0` on the unit circle `ℝ / ℤ`. -/
theorem one_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num)]
  norm_num

/-- Two functions that are holomorphic on `ℂ \ {1}` and agree for `Re s > 1` agree on
`ℂ \ {1}`. -/
theorem _root_.Complex.eq_of_differentiableAt_of_eqOn_one_lt_re {f g : ℂ → ℂ}
    (hf : ∀ s, s ≠ 1 → DifferentiableAt ℂ f s) (hg : ∀ s, s ≠ 1 → DifferentiableAt ℂ g s)
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) {s : ℂ} (hs : s ≠ 1) : f s = g s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  refine (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hf z hz).differentiableWithinAt) hU)
    |>.eqOn_of_preconnected_of_eventuallyEq
      (DifferentiableOn.analyticOnNhd (fun z hz ↦ (hg z hz).differentiableWithinAt) hU)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (z₀ := 2) (by norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact hfg z hz

/-- `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for `s ≠ 1`. -/
theorem hurwitzZetaEven_one_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven (1 / 2 : ℝ) s = (2 ^ s - 1) * riemannZeta s := by
  refine Complex.eq_of_differentiableAt_of_eqOn_one_lt_re
    (g := fun s ↦ (2 ^ s - 1) * riemannZeta s)
    (fun _ hz ↦ differentiableAt_hurwitzZetaEven _ hz)
    (fun _ hz ↦ (((differentiableAt_id.const_cpow (Or.inl two_ne_zero)).sub_const 1).mul
      (differentiableAt_riemannZeta hz)))
    (fun s hs ↦ ?_) hs
  -- for `Re s > 1`, compare the Dirichlet series
  have h2 : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff_of_exponent_ne_zero (by
    rintro rfl; norm_num at hs) |>.2 two_ne_zero
  refine (hasSum_nat_hurwitzZetaEven _ hs).unique
    (((TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta hs).mul_left (2 ^ s)).congr_fun
      fun n ↦ ?_) |>.trans ?_
  · -- both absolute values are `(2 n + 1) / 2`
    have e : ∀ x : ℝ, x = n + 1 / 2 → (((|x| : ℝ) : ℂ) ^ s) = (2 ^ s)⁻¹ * (2 * n + 1) ^ s := by
      rintro x rfl
      rw [abs_of_nonneg (by positivity), show (n : ℝ) + 1 / 2 = 2⁻¹ * (2 * n + 1) by ring,
        ofReal_mul, ofReal_mul_cpow (by norm_num), ofReal_inv,
        inv_cpow _ _ (by norm_num [arg_ofReal_of_nonneg, Real.pi_ne_zero.symm])]
      push_cast
      rfl
    rw [e _ rfl, e (n + 1 - 1 / 2) (by ring), cpow_neg]
    field_simp
    norm_num
  · rw [cpow_neg]
    field_simp

/-- `cosZeta (1 / 2) s = -(1 - 2 ^ (1 - s)) ζ(s)` for `s ≠ 1`. -/
theorem cosZeta_one_half {s : ℂ} (hs : s ≠ 1) :
    cosZeta (1 / 2 : ℝ) s = -((1 - 2 ^ (1 - s)) * riemannZeta s) := by
  refine Complex.eq_of_differentiableAt_of_eqOn_one_lt_re
    (g := fun s ↦ -((1 - 2 ^ (1 - s)) * riemannZeta s))
    (fun _ _ ↦ differentiable_cosZeta_of_ne_zero one_half_ne_zero _)
    (fun _ hz ↦ (((differentiableAt_const _).sub ((differentiableAt_id.const_sub 1).const_cpow
      (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta hz)).neg)
    (fun s hs ↦ ?_) hs
  -- for `Re s > 1`, compare the Dirichlet series
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [← TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta hs, LSeries, ← tsum_neg]
  refine (hasSum_nat_cosZeta _ hs).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn, show 2 * π * (1 / 2) * n = n * π by ring,
      Real.cos_nat_mul_pi, pow_succ]
    push_cast
    ring

/-- `(1 - 2 ^ (1 - s)) ζ(s) → log 2` as `s → 1`. -/
private theorem tendsto_one_sub_two_cpow_mul_riemannZeta :
    Tendsto (fun s : ℂ ↦ (1 - 2 ^ (1 - s)) * riemannZeta s) (𝓝[≠] 1)
      (𝓝 (Real.log 2 : ℂ)) := by
  have hφ : HasDerivAt (fun s : ℂ ↦ (2 : ℂ) ^ (1 - s))
      ((2 : ℂ) ^ ((1 : ℂ) - 1) * Complex.log 2 * (-1)) 1 :=
    ((hasDerivAt_id (1 : ℂ)).const_sub 1).const_cpow (Or.inl two_ne_zero)
  have hA : Tendsto (fun s : ℂ ↦ (1 - 2 ^ (1 - s)) / (s - 1)) (𝓝[≠] 1)
      (𝓝 (Real.log 2 : ℂ)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hφ).neg
    have hlog : Complex.log 2 = (Real.log 2 : ℂ) :=
      ((ofReal_log zero_le_two).trans (by norm_num)).symm
    rw [sub_self, cpow_zero, one_mul, mul_neg_one, neg_neg, hlog] at h
    refine h.congr fun s ↦ ?_
    rw [slope_def_field, sub_self, cpow_zero]
    ring
  have h := hA.mul riemannZeta_residue_one
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp

/-- `cosZeta (1 / 2) 1 = -log 2`, the limit of `-(1 - 2 ^ (1 - s)) ζ(s)` as `s → 1`. -/
theorem cosZeta_one_half_one : cosZeta (1 / 2 : ℝ) 1 = -Real.log 2 := by
  have hc : Tendsto (cosZeta (1 / 2 : ℝ)) (𝓝[≠] 1) (𝓝 (cosZeta (1 / 2 : ℝ) 1)) :=
    ((differentiable_cosZeta_of_ne_zero one_half_ne_zero) 1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (tendsto_one_sub_two_cpow_mul_riemannZeta.neg.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (cosZeta_one_half hs).symm

/-- `cosKernel (1 / 2) t = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` tends to `0` as `t → 0+`: by the
functional equation it is `t^{-1/2} evenKernel (1 / 2) (1 / t)`, and `evenKernel (1 / 2)` decays
exponentially at `+∞`. -/
theorem tendsto_cosKernel_one_half_nhdsGT_zero :
    Tendsto (cosKernel (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨p, hp, h⟩ := isBigO_atTop_evenKernel_sub ((1 / 2 : ℝ) : UnitAddCircle)
  simp only [one_half_ne_zero, ite_false, sub_zero] at h
  have hH : Tendsto (fun u : ℝ ↦ u ^ (1 / 2 : ℝ) * evenKernel (1 / 2 : ℝ) u) atTop (𝓝 0) :=
    ((isBigO_refl (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) atTop).mul h).trans_tendsto
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hp)
  refine (hH.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [Function.comp_apply, evenKernel_functional_equation, ← mul_assoc,
    mul_one_div_cancel (Real.rpow_pos_of_pos (inv_pos.mpr ht') _).ne', one_mul]
  simp only [one_div, inv_inv]

end HurwitzZeta
