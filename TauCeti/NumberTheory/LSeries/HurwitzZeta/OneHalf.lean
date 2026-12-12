/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.Topology.Circle.AddCircle

/-!
# The even Hurwitz zeta functions at `a = 1 / 2`

At the half period `a = 1 / 2` the even Hurwitz zeta function and the cosine zeta function are
multiples of the Riemann zeta function:

* `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for every `s ≠ 1`, where for `Re s > 1` the left
  side is `∑_{n ≥ 0} (n + 1/2)⁻ˢ`;
* `cosZeta (1 / 2) s = -(1 - 2 ^ (1 - s)) ζ(s)` for every `s ≠ 1`, where for `Re s > 1`
  the left side is `∑_{n ≥ 1} (-1)ⁿ n⁻ˢ`; also `cosZeta (1 / 2) 1 = -log 2`. At `s = 1`
  the right side is not the value of the left side, since Mathlib's `riemannZeta 1` is a junk value:
  `log 2` is the limit of `(1 - 2 ^ (1 - s)) ζ(s)` as `s → 1`.

The theta kernel `cosKernel (1 / 2) t = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` tends to `0` as `t → 0+`.

## Main results

* `HurwitzZeta.hurwitzZetaEven_one_half`: `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for
  `s ≠ 1`.
* `HurwitzZeta.cosZeta_one_half`: `cosZeta (1 / 2) s = -(1 - 2 ^ (1 - s)) ζ(s)` for `s ≠ 1`.
* `HurwitzZeta.cosZeta_one_half_one`: `cosZeta (1 / 2) 1 = -log 2`.

## References

* NIST *Digital Library of Mathematical Functions*, §25.2 (25.2.3) and §25.11.
* B. Braams, `lean-DLMF`, `DLMF/Theta/Integrals.lean`
  <https://github.com/bjbraams/lean-DLMF>, for the limit of the kernel and the value at `s = 1`.
-/

public section

open Complex Filter Topology Asymptotics
open scoped Real

namespace HurwitzZeta

/-- `hurwitzZetaEven (1 / 2) s = (2 ^ s - 1) ζ(s)` for `s ≠ 1`. -/
theorem hurwitzZetaEven_one_half {s : ℂ} (hs : s ≠ 1) :
    hurwitzZetaEven (1 / 2 : ℝ) s = (2 ^ s - 1) * riemannZeta s := by
  refine (DifferentiableOn.analyticOnNhd (s := ({1}ᶜ : Set ℂ))
    (fun z hz ↦ (differentiableAt_hurwitzZetaEven _ hz).differentiableWithinAt)
    isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (g := fun s ↦ (2 ^ s - 1) * riemannZeta s)
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (((differentiableAt_id.const_cpow (Or.inl two_ne_zero)).sub_const 1).mul
        (differentiableAt_riemannZeta hz)).differentiableWithinAt) isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := 2) (by norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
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
        inv_cpow_ofReal_nonneg (by norm_num)]
      norm_cast
    rw [e _ rfl, e (n + 1 - 1 / 2) (by ring), cpow_neg]
    field_simp
    norm_num
  · rw [cpow_neg]
    field_simp

/-- `cosZeta (1 / 2) s = -(1 - 2 ^ (1 - s)) ζ(s)` for `s ≠ 1`. -/
theorem cosZeta_one_half {s : ℂ} (hs : s ≠ 1) :
    cosZeta (1 / 2 : ℝ) s = -((1 - 2 ^ (1 - s)) * riemannZeta s) := by
  refine (DifferentiableOn.analyticOnNhd (s := ({1}ᶜ : Set ℂ))
    (fun z _ ↦ (differentiable_cosZeta_of_ne_zero
      (AddCircle.coe_half_period_ne_zero one_ne_zero) z).differentiableWithinAt)
    isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (g := fun s ↦ -((1 - 2 ^ (1 - s)) * riemannZeta s))
    (DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (((differentiableAt_const _).sub ((differentiableAt_id.const_sub 1).const_cpow
        (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta hz)).neg.differentiableWithinAt)
      isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (z₀ := 2) (by norm_num) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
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

/-- `cosZeta (1 / 2) 1 = -log 2`, the limit of `-(1 - 2 ^ (1 - s)) ζ(s)` as `s → 1`. -/
theorem cosZeta_one_half_one : cosZeta (1 / 2 : ℝ) 1 = -Real.log 2 := by
  have hc : Tendsto (cosZeta (1 / 2 : ℝ)) (𝓝[≠] 1) (𝓝 (cosZeta (1 / 2 : ℝ) 1)) :=
    ((differentiable_cosZeta_of_ne_zero (AddCircle.coe_half_period_ne_zero one_ne_zero)) 1)
      |>.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hc (TauCeti.tendsto_one_sub_two_cpow_mul_riemannZeta.neg.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (cosZeta_one_half hs).symm

end HurwitzZeta
