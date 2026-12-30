/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Kummer function for large parameters in a fixed ratio

Let `M(α, β, z) = Γ(β) 𝐌(α, β, z) = ∑ₙ (α)ₙ zⁿ / ((β)ₙ n!)` be the ordinary Kummer function. If
`β → ∞` in the closed right half-plane and `α / β → c`, then `M(α, β, z) → e^{c z}`: each factor
`(α + j) / (β + j)` of `(α)ₙ / (β)ₙ` tends to `c`, and all of them are bounded by a common
constant.

## Main results

* `Complex.tendsto_Gamma_mul_regularizedHGFun_singleton_exp`: the limit, along any filter.

## References

The proof follows `KummerContinuedFraction.tendsto_exp_half` of B. Braams, `lean-DLMF`, file
`DLMF/Confluent/KummerContinuedFractions.lean` (<https://github.com/bjbraams/lean-DLMF>), which is
the case `α = a + m`, `β = b + 2 m`, `m → ∞`.
-/

public section

open Bornology Filter Finset TauCeti
open scoped Nat Topology

namespace Complex

/-- The terms of the ordinary Kummer series, with `(α)ₙ / (β)ₙ` as a product of ratios. -/
private theorem hasSum_Gamma_mul_regularizedHGFun_singleton_prod_div (α z : ℂ) {β : ℂ}
    (hβ : ∀ m : ℕ, β ≠ -m) :
    HasSum (fun n : ℕ => (∏ j ∈ range n, (α + j) / (β + j)) / n ! * z ^ n)
      (Gamma β * regularizedHGFun {α} {β} z) := by
  refine ((hasSum_regularizedHGFun (by simp) z).mul_left (Gamma β)).congr_fun fun n => ?_
  have hG := Gamma_ne_zero hβ
  rw [regularizedHGFunCoeff_singleton, Gamma_add_natCast_eq_ascPochhammer_eval_mul hβ,
    prod_div_distrib, ← ascPochhammer_eval_eq_prod_range,
    ← ascPochhammer_eval_eq_prod_range]
  field_simp

/-- **The Kummer function for large parameters in a fixed ratio.** If `β` tends to infinity in the
closed right half-plane and `α / β` tends to `c`, then the ordinary Kummer function
`Γ(β) 𝐌(α, β, z)` tends to `exp (c * z)`, for every `z`. -/
theorem tendsto_Gamma_mul_regularizedHGFun_singleton_exp {ι : Type*} {l : Filter ι}
    {α β : ι → ℂ} {c : ℂ} (hβ : Tendsto β l (cobounded ℂ)) (hre : ∀ᶠ i in l, 0 ≤ (β i).re)
    (hc : Tendsto (fun i => α i / β i) l (𝓝 c)) (z : ℂ) :
    Tendsto (fun i => Gamma (β i) * regularizedHGFun {α i} {β i} z) l (𝓝 (exp (c * z))) := by
  have hβ0 : ∀ᶠ i in l, β i ≠ 0 := hβ.eventually_ne_cobounded 0
  have hratio (j : ℕ) : Tendsto (fun i => (α i + j) / (β i + j)) l (𝓝 c) := by
    have hj : Tendsto (fun i => (j : ℂ) / β i) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded.comp hβ).const_mul (j : ℂ)
    have h := (hc.add hj).div (hj.const_add 1) (by simp)
    simp only [add_zero, div_one] at h
    refine h.congr' (hβ0.mono fun i hi => ?_)
    rw [Pi.div_apply, ← add_div, one_add_div hi, div_div_div_cancel_right₀ hi]
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := fun i n => (∏ j ∈ range n, (α i + j) / (β i + j)) / n ! * z ^ n)
    (bound := fun n => ((‖c‖ + 2) * ‖z‖) ^ n / n !)
    (Real.summable_pow_div_factorial _)
    (fun n => ((tendsto_finsetProd _ fun j _ => hratio j).div_const _).mul_const _) ?_
  · simp only [prod_const, card_range] at hlim
    have hsum : ∑' n : ℕ, c ^ n / n ! * z ^ n = exp (c * z) := by
      rw [exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp (c * z)).tsum_eq]
      exact tsum_congr fun n => by rw [mul_pow, div_mul_eq_mul_div]
    rw [hsum] at hlim
    refine hlim.congr' ?_
    filter_upwards [hβ0, hre] with i hi hi'
    exact (hasSum_Gamma_mul_regularizedHGFun_singleton_prod_div _ _ (ne_neg_natCast_of_mem_slitPlane
      (mem_slitPlane_of_re_nonneg_of_ne_zero hi' hi))).tsum_eq
  · filter_upwards [hβ0, hre, hc.norm.eventually_le_const (lt_add_one ‖c‖)] with i hi hi' hci n
    have hprod : ‖∏ j ∈ range n, (α i + j) / (β i + j)‖ ≤ (‖c‖ + 2) ^ n := by
      rw [norm_prod]
      calc ∏ j ∈ range n, ‖(α i + j) / (β i + j)‖ ≤ ∏ _j ∈ range n, (‖c‖ + 2) := by
            gcongr with j
            linarith [norm_add_natCast_div_add_natCast_le (α i) hi hi' j]
        _ = (‖c‖ + 2) ^ n := by rw [prod_const, card_range]
    rw [norm_mul, norm_div, norm_pow, norm_natCast, mul_pow, div_mul_eq_mul_div]
    gcongr

/-- Along the shifts `a + ⌈n/2⌉`, `b + n` the Kummer function tends to `exp (z / 2)`. -/
theorem tendsto_Gamma_mul_regularizedHGFun_singleton_exp_div_two (a b z : ℂ) :
    Tendsto (fun n : ℕ => Gamma (b + n) *
      regularizedHGFun {a + ((n + 1) / 2 : ℕ)} {b + n} z) atTop (𝓝 (exp (z / 2))) := by
  rw [show z / 2 = 1 / 2 * z by ring]
  have key (a b : ℂ) : Tendsto (fun m : ℕ =>
      Gamma (b + 2 * m) * regularizedHGFun {a + m} {b + 2 * m} z) atTop
        (𝓝 (exp (1 / 2 * z))) := by
    refine tendsto_Gamma_mul_regularizedHGFun_singleton_exp ?_ ?_ ?_ z
    · exact (tendsto_const_add_cobounded b).comp
        ((tendsto_mul_left_cobounded two_ne_zero).comp tendsto_natCast_atTop_cobounded)
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-b.re)]
        with m hm
      simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero]
      linarith [m.cast_nonneg (α := ℝ)]
    · simpa only [one_mul] using
        tendsto_add_mul_div_add_mul_atTop_nhds a b 1 (d := (2 : ℂ)) two_ne_zero
  refine tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one
    ((key a b).congr fun m => ?_) ((key (a + 1) (b + 1)).congr fun m => ?_)
  · rw [show (2 * m + 1) / 2 = m by omega]
    push_cast
    rfl
  · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    push_cast
    rw [add_right_comm a, add_right_comm b, add_assoc a, add_assoc b]

end Complex
