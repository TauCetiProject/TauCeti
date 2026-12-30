/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The Laplace transform of `t^(β-1) E_{α,β}(λ t^α)`

For `α > 0`, `Re β > 0` and `Re s > |λ|^(1/α)`, the one-sided Laplace transform of
`t ↦ t^(β-1) E_{α,β}(λ t^α)` (with `λ` written `c` in the statements) is

`∫₀^∞ e^(-st) t^(β-1) E_{α,β}(λ t^α) dt = s^(α-β) / (s^α - λ)`.

The proof integrates the series `t^(β-1) E_{α,β}(λ t^α) = ∑ₖ λ^k t^(αk+β-1) / Γ(αk + β)` term by
term. The `k`-th term has transform `λ^k s^(-(αk+β))`, and these form the geometric series
`s^(-β) ∑ₖ (λ s^(-α))^k`, with ratio of modulus `|λ| |s|^(-α) < 1`. The interchange of sum and
integral is justified by the summability of the integrals of the moduli,
`∑ₖ |λ|^k Γ(αk + Re β) / (|Γ(αk + β)| (Re s)^(αk + Re β))`: the ratio
`Γ(αk + Re β) / |Γ(αk + β)|` is at most `Γ(Re β) / |Γ(β)|`
(`TauCeti.Gamma_add_re_div_norm_Gamma_add_le`),
and `|λ| (Re s)^(-α) < 1` is exactly the hypothesis `Re s > |λ|^(1/α)`.

The half-plane printed in Gorenflo–Kilbas–Mainardi–Rogosin (4.10.1), `Re s > 0` and
`|λ s^(-α)| < 1`, does not make the integral converge: at `α = β = 1`, `λ = 1` the integrand is
`e^((1-s)t)`, which is not integrable for `0 < Re s ≤ 1`.

## Main results

* `TauCeti.hasLaplace_rpow_mul_mittagLeffler`: the Laplace transform of `t^(β-1) E_{α,β}(λ t^α)`.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014, (4.10.1),
  p. 84, and (3.7.7), p. 41.
* A. M. Mathai and H. J. Haubold, *Special Functions for Applied Scientists*, Springer, 2008,
  (2.2.23), p. 86.
* K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics
  2004, Springer, Berlin, 2010, Theorem 4.5, p. 72 (for `β = 1`).
-/

public section

noncomputable section

open Complex MeasureTheory Set

namespace TauCeti

/-- The `k`-th term of the series of `t^(β-1) E_{α,β}(λ t^α)` for `t > 0`. -/
private theorem cpow_mul_pow_div_Gamma {α : ℝ} (β c : ℂ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (t : ℂ) ^ (β - 1) * ((c * ((t ^ α : ℝ) : ℂ)) ^ k / Gamma (α * k + β)) =
      c ^ k / Gamma (α * k + β) * (t : ℂ) ^ (α * k + β - 1) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hpow : ((t ^ α : ℝ) : ℂ) ^ k = (t : ℂ) ^ ((α * k : ℝ) : ℂ) := by
    rw [← ofReal_pow, ← Real.rpow_mul_natCast ht.le, ofReal_cpow ht.le]
  have hexp : α * k + β - 1 = β - 1 + ((α * k : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mul_pow, hpow, hexp, cpow_add _ _ ht0]
  ring

/-- The `k`-th term `λ^k t^(αk+β-1) / Γ(αk + β)` has Laplace transform `λ^k s^(-(αk+β))`, for
`α ≥ 0`, `Re β > 0` and `Re s > 0`. -/
private theorem hasLaplace_mittagLefflerTerm {α : ℝ} (hα : 0 ≤ α) {β : ℂ} (hβ : 0 < β.re)
    (c : ℂ) {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    HasLaplace (fun t : ℝ ↦ c ^ k / Gamma (α * k + β) * (t : ℂ) ^ (α * k + β - 1)) s
      (c ^ k * s ^ (-(α * k + β))) := by
  have hw : 0 < (α * k + β : ℂ).re := by
    simp only [add_re, mul_re, ofReal_re, natCast_re, ofReal_im, natCast_im, mul_zero, sub_zero]
    positivity
  have hΓ : Gamma (α * k + β) ≠ 0 := Gamma_ne_zero_of_re_pos hw
  convert (hasLaplace_cpow_sub_one hw hs).const_smul (c ^ k / Gamma (α * k + β)) using 1
  rw [smul_eq_mul]
  field_simp

/-- The integral of the modulus of the `k`-th Laplace integrand,
`|λ|^k Γ(αk + Re β) / (|Γ(αk + β)| (Re s)^(αk + Re β))`, for `α ≥ 0`, `Re β > 0` and
`Re s > 0`. -/
private theorem integral_norm_cexp_smul_mittagLefflerTerm {α : ℝ} (hα : 0 ≤ α) {β : ℂ}
    (hβ : 0 < β.re) (c : ℂ) {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ),
        ‖cexp (-s * t) • (c ^ k / Gamma (α * k + β) * (t : ℂ) ^ (α * k + β - 1))‖ =
      ‖c ^ k / Gamma (α * k + β)‖ *
        ((1 / s.re) ^ (α * k + β.re) * Real.Gamma (α * k + β.re)) := by
  have hre : (α * k + β : ℂ).re = α * k + β.re := by simp
  have hw : 0 < (α * k + β : ℂ).re := hre ▸ by positivity
  rw [← hre, ← integral_norm_cpow_mul_exp_neg_mul_Ioi hw hs, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [norm_smul, norm_mul, neg_mul]
  ring

/-- The Laplace transforms of the terms form a geometric series: for `|λ| < |s^α|`,
`∑ₖ λ^k s^(-(αk+β)) = s^(α-β) / (s^α - λ)`. -/
private theorem hasSum_mul_cpow_neg {α : ℝ} {β c s : ℂ} (hsα : ‖c‖ < ‖s ^ (α : ℂ)‖) :
    HasSum (fun k : ℕ ↦ c ^ k * s ^ (-(α * k + β))) (s ^ ((α : ℂ) - β) / (s ^ (α : ℂ) - c)) := by
  have hsα0 : s ^ (α : ℂ) ≠ 0 := norm_pos_iff.1 ((norm_nonneg c).trans_lt hsα)
  obtain rfl | hs := eq_or_ne s 0
  · -- `0^α ≠ 0` only for `α = 0`, and then the terms are `λ^k 0^(-β)`
    obtain rfl : α = 0 := by simpa using (cpow_ne_zero_iff.1 hsα0).resolve_left (by simp)
    have hc : ‖c‖ < 1 := by simpa using hsα
    simpa [div_eq_inv_mul] using (hasSum_geometric_of_norm_lt_one hc).mul_right ((0 : ℂ) ^ (-β))
  have hsαc : s ^ (α : ℂ) - c ≠ 0 := fun h ↦ (sub_eq_zero.1 h ▸ hsα).false
  have hq : ‖c * s ^ (-(α : ℂ))‖ < 1 := by
    rw [cpow_neg, norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact hsα
  convert (hasSum_geometric_of_norm_lt_one hq).mul_left (s ^ (-β)) using 1
  · funext k
    rw [mul_pow, ← cpow_nat_mul, mul_left_comm, ← cpow_add _ _ hs]
    congr 2
    ring
  · rw [cpow_sub _ _ hs, cpow_neg, cpow_neg]
    field_simp

/-- **Laplace transform of `t^(β-1) E_{α,β}(λ t^α)`**: for `α > 0`, `Re β > 0` and
`Re s > |λ|^(1/α)`, `∫₀^∞ e^(-st) t^(β-1) E_{α,β}(λ t^α) dt = s^(α-β) / (s^α - λ)`, and the
integral converges absolutely. -/
theorem hasLaplace_rpow_mul_mittagLeffler {α : ℝ} (hα : 0 < α) {β : ℂ} (hβ : 0 < β.re) (c : ℂ)
    {s : ℂ} (hs : ‖c‖ ^ α⁻¹ < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) * mittagLeffler α β (c * ((t ^ α : ℝ) : ℂ))) s
      (s ^ ((α : ℂ) - β) / (s ^ (α : ℂ) - c)) := by
  have hσ : 0 < s.re := (Real.rpow_nonneg (norm_nonneg c) _).trans_lt hs
  have hcα : ‖c‖ < s.re ^ α := by
    simpa [Real.rpow_inv_rpow (norm_nonneg c) hα.ne'] using
      Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg c) _) hs hα
  have hr : ‖c‖ * (1 / s.re) ^ α < 1 := by
    rw [Real.div_rpow zero_le_one hσ.le, Real.one_rpow, mul_one_div,
      div_lt_one (Real.rpow_pos_of_pos hσ α)]
    exact hcα
  have hsα : ‖c‖ < ‖s ^ (α : ℂ)‖ := by
    rw [norm_cpow_real]
    exact hcα.trans_le (Real.rpow_le_rpow hσ.le (re_le_norm s) hα.le)
  have hL (k : ℕ) := hasLaplace_mittagLefflerTerm hα.le hβ c hσ k
  -- the integrals of the moduli are dominated by a geometric series of ratio `|λ| (Re s)^(-α)`
  have hsum : Summable fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      ‖cexp (-s * t) • (c ^ k / Gamma (α * k + β) * (t : ℂ) ^ (α * k + β - 1))‖ := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left
        (Real.Gamma β.re / ‖Gamma β‖ * (1 / s.re) ^ β.re))
    have hpow : (1 / s.re) ^ (α * k + β.re) = ((1 / s.re) ^ α) ^ k * (1 / s.re) ^ β.re := by
      rw [Real.rpow_add (by positivity), Real.rpow_mul_natCast (by positivity)]
    have hratio := Gamma_add_re_div_norm_Gamma_add_le hβ (by positivity : 0 ≤ α * k)
    push_cast at hratio
    rw [integral_norm_cexp_smul_mittagLefflerTerm hα.le hβ c hσ k, hpow, norm_div, norm_pow]
    convert mul_le_mul_of_nonneg_right hratio
      (by positivity : 0 ≤ (1 / s.re) ^ β.re * (‖c‖ * (1 / s.re) ^ α) ^ k) using 1 <;> ring
  -- pointwise, the Laplace integrands of the terms sum to that of `t^(β-1) E_{α,β}(λ t^α)`
  have hseries : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), HasSum
      (fun k : ℕ ↦ cexp (-s * t) • (c ^ k / Gamma (α * k + β) * (t : ℂ) ^ (α * k + β - 1)))
        (cexp (-s * t) • ((t : ℂ) ^ (β - 1) * mittagLeffler α β (c * ((t ^ α : ℝ) : ℂ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine (((hasSum_mittagLeffler hα β _).mul_left ((t : ℂ) ^ (β - 1))).const_smul
      (cexp (-s * t))).congr_fun fun k ↦ ?_
    rw [cpow_mul_pow_div_Gamma β c ht k]
  refine HasLaplace.intro (integrable_of_hasSum_of_summable_integral_norm
    (fun k ↦ (hL k).integrable) hsum hseries) ?_
  rw [← integral_congr_ae (hseries.mono fun _ h ↦ h.tsum_eq)]
  refine (hasSum_integral_of_summable_integral_norm (fun k ↦ (hL k).integrable) hsum).unique ?_
  exact (hasSum_mul_cpow_neg hsα).congr_fun fun k ↦ (hL k).integral_eq

end TauCeti
