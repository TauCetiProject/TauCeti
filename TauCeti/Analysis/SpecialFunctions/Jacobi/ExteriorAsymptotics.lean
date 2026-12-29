/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import TauCeti.RingTheory.Polynomial.Jacobi.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Approximation.BernsteinWalsh
import TauCeti.Analysis.Complex.SingularityAnalysis.Transfer
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Sqrt.Sector
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Jacobi.GeneratingFunction
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Asymptotics of the Jacobi polynomials off the interval `[-1, 1]`

Every complex `x ∉ [-1, 1]` is `(ρ + ρ⁻¹) / 2` for some `ρ` with `0 < |ρ| < 1`, and for such `ρ` and
all complex `α`, `β`, as `n → ∞`,

  `Pₙ^{(α,β)}((ρ + ρ⁻¹) / 2) ∼
    ρ⁻ⁿ (π n)^{-1/2} 2^{α+β} (1 - ρ)^{-α} (1 + ρ)^{-β} (1 - ρ²)^{-1/2}`.

Here `ρ⁻¹ = x + √(x - 1) √(x + 1)` with principal roots, and the leading term takes Darboux's form
in terms of principal powers of `x - 1` and `x + 1`. This includes the real `x < -1`, where these
powers are the values on the branch cut.

## Main results

* `Polynomial.isEquivalent_eval_jacobi_joukowski`: the asymptotic equivalence in terms of `ρ`.
* `Polynomial.tendsto_jacobi_div_darboux`: for `x ∉ [-1, 1]`, the quotient of `Pₙ^{(α,β)}(x)` by
  Darboux's leading term tends to `1`.

## Proof

This is singularity analysis of the generating function
`2^{α+β} R⁻¹ (1 - t + R)^{-α} (1 + t + R)^{-β}`, `R² = 1 - 2xt + t² = (1 - t / ρ) (1 - t ρ)`. With
`p = √(1 - t / ρ)` and `q = √(1 - t ρ)`, near `t = 0` one has `R = p q` and

  `(1 + ρ) (1 - t + p q) = (p + q) q (1 + ρ p / q)`,
  `(1 - ρ) (1 + t + p q) = (p + q) q (1 - ρ p / q)`.

For `|t ρ| < 1` no factor on the right meets the branch cut `(-∞, 0]`, so their logarithms continue
the generating function to a Δ-domain at `ρ`, where its singularity is `C (1 - t / ρ)^{-1/2}`. The
transfer theorem `TauCeti.coeff_isEquivalent_of_isEquivalent` gives the coefficients.

## References

* G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications 23, Theorem 8.21.7.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Theorem 4.8.6.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VI.
-/

public section

open Asymptotics Complex Filter Metric Set TauCeti
open scoped Real Topology

namespace Polynomial

section Branch

variable {ρ t p q : ℂ}

/-- The logarithm of `1 - t + p q` read off from the factorization
`(1 + ρ) (1 - t + p q) = (p + q) q (1 + ρ p / q)`, where `p² = 1 - t / ρ` and `q² = 1 - t ρ`. -/
private noncomputable def branchLog (ρ p q : ℂ) : ℂ :=
  log (p + q) + log q + log (1 + ρ * p / q) - log (1 + ρ)

private theorem exp_branchLog (hp : ρ * p ^ 2 = ρ - t) (hq : q ^ 2 = 1 - t * ρ) (hq0 : q ≠ 0)
    (hpq : p + q ≠ 0) (hρ : 1 + ρ ≠ 0) : exp (branchLog ρ p q) = 1 - t + p * q := by
  have hv : 1 + ρ * p / q ≠ 0 := fun h ↦ by
    have h' : q + ρ * p = 0 := by linear_combination q * h - ρ * p * mul_inv_cancel₀ hq0
    have hρ1 : ρ = 1 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hρ)
      linear_combination hq - ρ * hp - (q - ρ * p) * h'
    exact hpq (by linear_combination h' - p * hρ1)
  rw [branchLog, exp_sub, exp_add, exp_add, exp_log hpq, exp_log hq0, exp_log hv, exp_log hρ,
    div_eq_iff hρ, mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ hq0]
  linear_combination hp + hq

/-- Neither factor `1 ± ρ p / q` meets the branch cut: their product `1 - (ρ p / q)²` is a quotient
of two numbers with positive real part. -/
private theorem one_sub_and_one_add_mul_div_mem_slitPlane (hρ : ‖ρ‖ < 1) (ht : ‖t * ρ‖ < 1)
    (hp : ρ * p ^ 2 = ρ - t) (hq : q ^ 2 = 1 - t * ρ) :
    1 - ρ * p / q ∈ slitPlane ∧ 1 + ρ * p / q ∈ slitPlane := by
  have h₁ : 0 < (1 - t * ρ).re := re_pos_of_norm_sub_one_lt_one (by simpa using ht)
  have h₂ : 0 < (1 - ρ * ρ).re :=
    re_pos_of_norm_sub_one_lt_one (by simpa using norm_mul_lt_one _ _ hρ hρ.le)
  have hq0 : q ^ 2 ≠ 0 := hq ▸ ne_zero_of_re_pos h₁
  have hsq : 1 - (ρ * p / q) ^ 2 = (1 - ρ * ρ) / (1 - t * ρ) := by
    rw [← hq, div_pow, eq_div_iff hq0, sub_mul, div_mul_cancel₀ _ hq0]
    linear_combination hq - ρ * hp
  exact one_sub_sq_mem_slitPlane_iff.1 (hsq ▸ div_mem_slitPlane_of_re_pos h₁ h₂)

/-- `branchLog ρ p q` is holomorphic in `(p, q)` off the branch cuts. -/
private theorem differentiableAt_branchLog {z : ℂ × ℂ} (hp : 0 ≤ z.1.re) (hq : 0 < z.2.re)
    (hv : 1 + ρ * z.1 / z.2 ∈ slitPlane) :
    DifferentiableAt ℂ (fun z : ℂ × ℂ ↦ branchLog ρ z.1 z.2) z := by
  have hpq : z.1 + z.2 ∈ slitPlane := .inl (add_pos_of_nonneg_of_pos hp hq)
  have hq' : z.2 ∈ slitPlane := .inl hq
  have hq0 := slitPlane_ne_zero hq'
  simp only [branchLog]
  fun_prop (disch := assumption)

/-- At `p = 0`, `q = √(1 - ρ²)`, the logarithm `branchLog` is a logarithm of `1 - ρ`. -/
private theorem exp_neg_mul_branchLog_zero (α : ℂ) (hρ : ‖ρ‖ < 1) :
    exp (-α * branchLog ρ 0 (sqrt (1 - ρ * ρ))) = (1 - ρ) ^ (-α) := by
  have h₁ : 0 < (1 - ρ).re := re_pos_of_norm_sub_one_lt_one (by simpa using hρ)
  have h₂ : 0 < (1 + ρ).re := re_pos_of_norm_sub_one_lt_one (by simpa using hρ)
  have hmul : (1 - ρ * ρ) = (1 - ρ) * (1 + ρ) := by ring
  have hq : sqrt (1 - ρ * ρ) ≠ 0 := sqrt_eq_zero_iff.not.2 <| by
    rw [hmul]
    exact mul_ne_zero (ne_zero_of_re_pos h₁) (ne_zero_of_re_pos h₂)
  have h₃ : (1 + ρ) ^ (-α) ≠ 0 := by simp [cpow_eq_zero_iff, ne_zero_of_re_pos h₂]
  have key : sqrt (1 - ρ * ρ) ^ (-α * 2) = (1 - ρ) ^ (-α) * (1 + ρ) ^ (-α) := by
    rw [sqrt_cpow, mul_div_cancel_right₀ _ two_ne_zero, hmul, mul_cpow_of_re_pos h₁ h₂]
  rw [← mul_div_cancel_right₀ ((1 - ρ) ^ (-α)) h₃, ← key, cpow_def_of_ne_zero hq,
    cpow_def_of_ne_zero (ne_zero_of_re_pos h₂), ← exp_sub, branchLog]
  congr 1
  simp only [zero_add, mul_zero, zero_div, add_zero, log_one]
  ring

/-- The roots `(p, q) = (√(1 - t / ρ), √(1 - t ρ))`. -/
private noncomputable def rootPair (ρ t : ℂ) : ℂ × ℂ :=
  (sqrt (1 - t / ρ), sqrt (1 - t * ρ))

private theorem mul_sq_rootPair_fst (hρ0 : ρ ≠ 0) (t : ℂ) : ρ * (rootPair ρ t).1 ^ 2 = ρ - t := by
  rw [rootPair, sq_sqrt, mul_sub, mul_one, mul_div_cancel₀ _ hρ0]

private theorem sq_rootPair_snd (ρ t : ℂ) : (rootPair ρ t).2 ^ 2 = 1 - t * ρ := by
  rw [rootPair, sq_sqrt]

private theorem rootPair_fst_re_nonneg (ρ t : ℂ) : 0 ≤ (rootPair ρ t).1.re := by
  rw [rootPair]
  exact sqrt_re_nonneg _

private theorem rootPair_snd_re_pos (ht : ‖t * ρ‖ < 1) : 0 < (rootPair ρ t).2.re := by
  rw [rootPair, sqrt_re_pos_iff]
  exact one_sub_mem_slitPlane_of_norm_lt_one ht

private theorem continuousAt_rootPair (ht : ‖t * ρ‖ < 1)
    (htρ : 0 ≤ (1 - t / ρ).re ∨ (1 - t / ρ).im ≠ 0) : ContinuousAt (rootPair ρ) t :=
  ((continuousAt_sqrt htρ).comp (f := fun s ↦ 1 - s / ρ) (by fun_prop)).prodMk
    ((differentiableAt_sqrt (one_sub_mem_slitPlane_of_norm_lt_one ht)).continuousAt.comp
      (f := fun s ↦ 1 - s * ρ) (by fun_prop))

private theorem differentiableAt_rootPair (ht : ‖t * ρ‖ < 1) (htρ : 1 - t / ρ ∈ slitPlane) :
    DifferentiableAt ℂ (rootPair ρ) t :=
  ((differentiableAt_sqrt htρ).comp (f := fun s ↦ 1 - s / ρ) t (by fun_prop)).prodMk
    ((differentiableAt_sqrt (one_sub_mem_slitPlane_of_norm_lt_one ht)).comp
      (f := fun s ↦ 1 - s * ρ) t (by fun_prop))

/-- The generating function of the Jacobi polynomials at `x = (ρ + ρ⁻¹) / 2`, in terms of the roots
`p` and `q`, with the singular factor `p⁻¹` removed. -/
private noncomputable def regularFactor (α β ρ : ℂ) (z : ℂ × ℂ) : ℂ :=
  2 ^ (α + β) * (exp (-α * branchLog ρ z.1 z.2) * exp (-β * branchLog (-ρ) z.1 z.2) / z.2)

private theorem differentiableAt_regularFactor (α β : ℂ) (hρ : ‖ρ‖ < 1) (ht : ‖t * ρ‖ < 1) :
    DifferentiableAt ℂ (regularFactor α β ρ) (rootPair ρ t) := by
  obtain ⟨h₁, h₂⟩ : 1 - ρ * (rootPair ρ t).1 / (rootPair ρ t).2 ∈ slitPlane ∧
      1 + ρ * (rootPair ρ t).1 / (rootPair ρ t).2 ∈ slitPlane := by
    rcases eq_or_ne ρ 0 with rfl | hρ0
    · simp
    · exact one_sub_and_one_add_mul_div_mem_slitPlane hρ ht (mul_sq_rootPair_fst hρ0 t)
        (sq_rootPair_snd ρ t)
  rw [sub_eq_add_neg, ← neg_div, ← neg_mul] at h₁
  have hq := rootPair_snd_re_pos ht
  have hq0 := ne_zero_of_re_pos hq
  have hA := differentiableAt_branchLog (rootPair_fst_re_nonneg ρ t) hq h₂
  have hB := differentiableAt_branchLog (rootPair_fst_re_nonneg ρ t) hq h₁
  unfold regularFactor
  fun_prop (disch := assumption)

/-- Near `t = 0`, principal powers of `1 - t + p q` are exponentials of multiples of
`branchLog`. -/
private theorem eventually_cpow_eq_exp_branchLog (α : ℂ) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    ∀ᶠ t in 𝓝 0, (1 - t + (rootPair ρ t).1 * (rootPair ρ t).2) ^ (-α) =
      exp (-α * branchLog ρ (rootPair ρ t).1 (rootPair ρ t).2) := by
  have hmem {t : ℂ} (ht : ‖t * ρ‖ < 1) := (one_sub_and_one_add_mul_div_mem_slitPlane hρ ht
    (mul_sq_rootPair_fst hρ0 t) (sq_rootPair_snd ρ t)).2
  have h0 : ‖(0 : ℂ) * ρ‖ < 1 := by simp
  have hc : ContinuousAt (fun t ↦ (branchLog ρ (rootPair ρ t).1 (rootPair ρ t).2).im) 0 :=
    continuous_im.continuousAt.comp ((differentiableAt_branchLog (rootPair_fst_re_nonneg ρ 0)
      (rootPair_snd_re_pos h0) (hmem h0)).continuousAt.comp (continuousAt_rootPair h0 (by simp)))
  have him : (branchLog ρ (rootPair ρ 0).1 (rootPair ρ 0).2).im = 0 := by
    simp [branchLog, rootPair, one_add_one_eq_two, log_im]
  have hnear : ∀ᶠ t : ℂ in 𝓝 0, ‖t * ρ‖ < 1 :=
    (by fun_prop : ContinuousAt (fun t : ℂ ↦ ‖t * ρ‖) 0).eventually_lt_const h0
  filter_upwards [hnear, hc.eventually_lt_const (him.trans_lt Real.pi_pos),
    hc.eventually_const_lt ((neg_lt_zero.2 Real.pi_pos).trans_eq him.symm)] with t ht h₁ h₂
  have hq := rootPair_snd_re_pos ht
  have hexp := exp_branchLog (mul_sq_rootPair_fst hρ0 t) (sq_rootPair_snd ρ t)
    (ne_zero_of_re_pos hq)
    (ne_zero_of_re_pos (add_pos_of_nonneg_of_pos (rootPair_fst_re_nonneg ρ t) hq))
    (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hρ))
  rw [← hexp, cpow_def_of_ne_zero (exp_ne_zero _), log_exp h₂ h₁.le, mul_comm]

/-- The extension of the generating function at `x = (ρ + ρ⁻¹) / 2` beyond the disc
`‖t‖ < ‖ρ‖`. -/
private noncomputable def extendedFunction (α β ρ t : ℂ) : ℂ :=
  (rootPair ρ t).1⁻¹ * regularFactor α β ρ (rootPair ρ t)

/-- Near `t = 0` the closed form of the generating function at `x = (ρ + ρ⁻¹) / 2` is
`extendedFunction`. -/
private theorem eventually_generatingFunction_eq (α β : ℂ) (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    ∀ᶠ t in 𝓝 0, (2 : ℂ) ^ (α + β) *
        ((1 - 2 * ((ρ + ρ⁻¹) / 2) * t + t ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
        (1 - t + (1 - 2 * ((ρ + ρ⁻¹) / 2) * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-α) *
        (1 + t + (1 - 2 * ((ρ + ρ⁻¹) / 2) * t + t ^ 2) ^ (1 / 2 : ℂ)) ^ (-β) =
      extendedFunction α β ρ t := by
  have hc : ContinuousAt (fun t ↦ ((rootPair ρ t).1 * (rootPair ρ t).2).re) 0 :=
    (by fun_prop : Continuous fun z : ℂ × ℂ ↦ (z.1 * z.2).re).continuousAt.comp
      (continuousAt_rootPair (by simp) (by simp))
  have hneg := (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually
    (eventually_cpow_eq_exp_branchLog β (neg_ne_zero.2 hρ0) (by rwa [norm_neg]))
  filter_upwards [hc.eventually_const_lt (by simp [rootPair] : (0 : ℝ) < _),
    eventually_cpow_eq_exp_branchLog α hρ0 hρ, hneg] with t hre hA hB
  have hroots : rootPair (-ρ) (-t) = rootPair ρ t := by
    rw [rootPair, rootPair, neg_div_neg_eq, neg_mul_neg]
  rw [hroots, sub_neg_eq_add] at hB
  have hR : (1 - 2 * ((ρ + ρ⁻¹) / 2) * t + t ^ 2) ^ (1 / 2 : ℂ) =
      (rootPair ρ t).1 * (rootPair ρ t).2 := by
    have hsq : ((rootPair ρ t).1 * (rootPair ρ t).2) ^ 2 = 1 - 2 * ((ρ + ρ⁻¹) / 2) * t + t ^ 2 := by
      rw [mul_pow, sq_rootPair_snd, rootPair, sq_sqrt, div_eq_mul_inv]
      linear_combination t ^ 2 * mul_inv_cancel₀ hρ0
    rw [← hsq, cpow_one_half_eq_sqrt, sqrt_sq_of_re_pos hre]
  rw [hR, hA, hB, extendedFunction, regularFactor, mul_inv]
  ring

private theorem differentiableAt_extendedFunction (α β : ℂ) (hρ : ‖ρ‖ < 1) (ht : ‖t * ρ‖ < 1)
    (htρ : 1 - t / ρ ∈ slitPlane) :
    DifferentiableAt ℂ (extendedFunction α β ρ) t := by
  have hr := differentiableAt_rootPair ht htρ
  have hp : (rootPair ρ t).1 ≠ 0 := sqrt_eq_zero_iff.not.2 (slitPlane_ne_zero htρ)
  exact (hr.fst.inv hp).mul ((differentiableAt_regularFactor α β hρ ht).comp t hr)

/-- The Jacobi polynomials are the Taylor coefficients of `extendedFunction` on the whole disc
`‖t‖ < ‖ρ‖`. -/
private theorem hasSum_extendedFunction (α β : ℂ) (hρ : ‖ρ‖ < 1) (ht : t ∈ ball 0 ‖ρ‖) :
    HasSum (fun n : ℕ ↦ (jacobi α β n).eval ((ρ + ρ⁻¹) / 2) * t ^ n)
      (extendedFunction α β ρ t) := by
  have hρ0 : ρ ≠ 0 := norm_pos_iff.1 (pos_of_mem_ball ht)
  obtain ⟨ε, hε, hsum⟩ := hasSum_jacobi_generatingFunction α β ((ρ + ρ⁻¹) / 2)
  obtain ⟨δ, hδ, heq⟩ := Metric.eventually_nhds_iff.1 (eventually_generatingFunction_eq α β hρ0 hρ)
  have hd : DifferentiableOn ℂ (extendedFunction α β ρ) (ball 0 ‖ρ‖) := fun s hs ↦ by
    rw [mem_ball_zero_iff] at hs
    have hsρ : ‖s / ρ‖ < 1 := by rwa [norm_div, div_lt_one (norm_pos_iff.2 hρ0)]
    exact (differentiableAt_extendedFunction α β hρ (norm_mul_lt_one _ _ (hs.trans hρ) hρ.le)
      (one_sub_mem_slitPlane_of_norm_lt_one hsρ)).differentiableWithinAt
  refine hd.hasSum_mul_pow_add_of_hasSum (m := 0) (lt_min hε hδ) (fun z hz ↦ ?_) ht
  rw [mem_ball_zero_iff, lt_min_iff] at hz
  have h := hsum z hz.1
  rwa [heq (by simpa using hz.2)] at h

/-- At `t = ρ` the extension has the algebraic singularity `C (1 - t / ρ) ^ (-1 / 2)`. -/
private theorem isEquivalent_extendedFunction (α β : ℂ) (hρ : ‖ρ‖ < 1) (S : Set ℂ) :
    extendedFunction α β ρ ~[𝓝[S] ρ] fun t ↦ (1 - t / ρ) ^ (-(1 / 2) : ℂ) •
      regularFactor α β ρ (rootPair ρ ρ) := by
  have hρ2 : ‖ρ * ρ‖ < 1 := norm_mul_lt_one _ _ hρ hρ.le
  have hne : regularFactor α β ρ (rootPair ρ ρ) ≠ 0 :=
    mul_ne_zero (by simp [cpow_eq_zero_iff]) (div_ne_zero (mul_ne_zero (exp_ne_zero _)
      (exp_ne_zero _)) (ne_zero_of_re_pos (rootPair_snd_re_pos hρ2)))
  have hc : ContinuousAt (fun t ↦ regularFactor α β ρ (rootPair ρ t)) ρ :=
    (differentiableAt_regularFactor α β hρ hρ2).continuousAt.comp
      (continuousAt_rootPair hρ2 (by by_cases h : ρ = 0 <;> simp [h]))
  have h := (IsEquivalent.refl (u := fun t : ℂ ↦ (rootPair ρ t).1⁻¹) (l := 𝓝[S] ρ)).mul
    ((isEquivalent_const_iff_tendsto hne).2 (hc.tendsto.mono_left nhdsWithin_le_nhds))
  refine h.congr_right (.of_forall fun t ↦ ?_)
  simp only [Pi.mul_apply, smul_eq_mul, cpow_neg, cpow_one_half_eq_sqrt, rootPair,
    Function.const_apply]

end Branch

/-- **Asymptotics of the Jacobi polynomials off `[-1, 1]`**, in terms of the Joukowski variable:
for all complex `α`, `β` and `0 < |ρ| < 1`, the values `Pₙ^{(α,β)}((ρ + ρ⁻¹) / 2)` are equivalent to
`ρ⁻ⁿ (π n)^{-1/2} 2^{α+β} (1 - ρ)^{-α} (1 + ρ)^{-β} (1 - ρ²)^{-1/2}` as `n → ∞`. All powers and
roots are principal, and `1 ± ρ`, `1 - ρ²` have positive real part. -/
theorem isEquivalent_eval_jacobi_joukowski (α β : ℂ) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ : ‖ρ‖ < 1) :
    (fun n : ℕ ↦ (jacobi α β n).eval ((ρ + ρ⁻¹) / 2)) ~[atTop] fun n ↦
      ρ⁻¹ ^ n / (√(π * n) : ℂ) *
        (2 ^ (α + β) * (1 - ρ) ^ (-α) * (1 + ρ) ^ (-β) / sqrt (1 - ρ ^ 2)) := by
  have hpos : 0 < ‖ρ * ρ‖ := norm_pos_iff.2 (mul_ne_zero hρ0 hρ0)
  have hρ2 : ‖ρ * ρ‖ < 1 := norm_mul_lt_one _ _ hρ hρ.le
  obtain ⟨R, hR1, hR⟩ := exists_between ((one_lt_inv₀ hpos).2 hρ2)
  have hd : DifferentiableOn ℂ (extendedFunction α β ρ) (deltaDomainAt ρ 0 R) := fun t ht ↦ by
    rw [mem_deltaDomainAt] at ht
    refine (differentiableAt_extendedFunction α β hρ ?_
      (one_sub_mem_slitPlane_of_mem_deltaDomain le_rfl ht)).differentiableWithinAt
    calc ‖t * ρ‖ = ‖t / ρ‖ * ‖ρ * ρ‖ := by rw [← norm_mul]; congr 1; field_simp
      _ < ‖ρ * ρ‖⁻¹ * ‖ρ * ρ‖ := by gcongr; exact (mem_deltaDomain.1 ht).1.trans hR
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hhalf (m : ℕ) : (1 / 2 : ℂ) ≠ -m := fun h ↦ by
    have h' := congrArg re h
    norm_num at h'
    linarith [m.cast_nonneg (α := ℝ)]
  have h := coeff_isEquivalent_of_isEquivalent (by positivity) hR1 hρ0 hhalf hd
    (fun t ht ↦ by
      simp only [smul_eq_mul, mul_comm (t ^ _)]
      exact hasSum_extendedFunction α β hρ ht)
    (isEquivalent_extendedFunction α β hρ _)
  have hself : regularFactor α β ρ (rootPair ρ ρ) =
      2 ^ (α + β) * (1 - ρ) ^ (-α) * (1 + ρ) ^ (-β) / sqrt (1 - ρ ^ 2) := by
    have h := exp_neg_mul_branchLog_zero (ρ := -ρ) β (by rwa [norm_neg])
    rw [neg_mul_neg, sub_neg_eq_add] at h
    simp only [regularFactor, rootPair, div_self hρ0, sub_self, sqrt_zero,
      exp_neg_mul_branchLog_zero α hρ, h, sq]
    ring
  refine h.congr_right (.of_forall fun n ↦ ?_)
  dsimp only
  have hn : (n : ℂ) ^ (1 / 2 - 1 : ℂ) * (Gamma (1 / 2))⁻¹ = (√(π * n) : ℂ)⁻¹ := by
    rw [Gamma_one_half_eq_sqrt, Real.sqrt_mul Real.pi_pos.le, ofReal_mul, mul_inv, mul_comm,
      ← natCast_cpow_one_half, ← cpow_neg]
    norm_num
  rw [smul_eq_mul, mul_assoc (_ ^ n), hn, hself, ← div_eq_mul_inv]

/-- Principal powers of `2 √z / s` for `s` with argument in `(-π/2, π/2]`. -/
private theorem two_mul_sqrt_div_cpow (z : ℂ) {s : ℂ} (hs : arg s ∈ Ioc (-(π / 2)) (π / 2))
    (e : ℂ) : (2 * sqrt z / s) ^ e = 2 ^ e * z ^ (e / 2) * s ^ (-e) := by
  rcases eq_or_ne e 0 with rfl | he
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp [he]
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [he]
  have hz0 : sqrt z ≠ 0 := sqrt_eq_zero_iff.not.2 hz
  have harg : arg (sqrt z) = arg z / 2 := by rw [← log_im, log_sqrt, div_ofNat_im, log_im]
  have hmem : arg (2 * sqrt z) - arg s ∈ Ioc (-π) π := by
    rw [arg_ofNat_mul, harg]
    constructor <;> linarith [neg_pi_lt_arg z, arg_le_pi z, hs.1, hs.2]
  have hlog2 : log (2 * sqrt z) = log 2 + log z / 2 := by
    have h := log_ofReal_mul two_pos hz0
    rwa [ofReal_log zero_le_two, ofReal_ofNat, log_sqrt] at h
  have hlog : log (2 * sqrt z / s) = log 2 + log z / 2 - log s := by
    rw [(log_div_eq_sub_log_iff (mul_ne_zero two_ne_zero hz0) hs0).2 hmem, hlog2]
  rw [cpow_def_of_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hz0) hs0), hlog,
    cpow_def_of_ne_zero two_ne_zero, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hs0, ← exp_add,
    ← exp_add]
  congr 1
  ring

/-- With `a = √(x + 1)`, `b = √(x - 1)` and `ρ = (x + b a)⁻¹`, the numbers `1 - ρ` and `1 + ρ` are
`2 b / (a + b)` and `2 a / (a + b)`, and `√(ρ⁻¹) = (a + b) / √2`. -/
private theorem one_sub_inv_joukowski (x : ℂ) :
    1 - (x + sqrt (x - 1) * sqrt (x + 1))⁻¹ =
        2 * sqrt (x - 1) / (sqrt (x + 1) + sqrt (x - 1)) ∧
      1 + (x + sqrt (x - 1) * sqrt (x + 1))⁻¹ =
        2 * sqrt (x + 1) / (sqrt (x + 1) + sqrt (x - 1)) ∧
      sqrt (x + sqrt (x - 1) * sqrt (x + 1)) = (sqrt (x + 1) + sqrt (x - 1)) / √2 := by
  have ha2 := sq_sqrt (x + 1)
  have hb2 := sq_sqrt (x - 1)
  have hs := arg_sqrt_add_sqrt_mem_Ioc (x + 1) (x - 1)
  set a := sqrt (x + 1)
  set b := sqrt (x - 1)
  have hw : x + b * a = (a + b) ^ 2 / 2 := by linear_combination -(ha2 + hb2) / 2
  have h2 : (a + b) * (a - b) = 2 := by linear_combination ha2 - hb2
  have hs0 : a + b ≠ 0 := left_ne_zero_of_mul (h2 ▸ two_ne_zero)
  have hinv : (x + b * a)⁻¹ = (a - b) / (a + b) := by
    rw [hw, inv_div, div_eq_div_iff (pow_ne_zero 2 hs0) hs0]
    linear_combination -(a + b) * h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, one_sub_div hs0]
    ring
  · rw [hinv, one_add_div hs0]
    ring
  · have h : sqrt ((a + b) ^ 2) = a + b := pow_cpow_ofNat_inv hs.1 hs.2
    rw [hw, ← ofReal_ofNat, sqrt_div_ofReal _ zero_le_two, h]

/-- The leading term of `isEquivalent_eval_jacobi_joukowski` at `ρ = w⁻¹`, where
`w = x + √(x - 1) √(x + 1)`, in terms of `x`. -/
private theorem leadingTerm_eq (α β x : ℂ) (n : ℕ) :
    (x + sqrt (x - 1) * sqrt (x + 1)) ^ n / (√(π * n) : ℂ) *
        (2 ^ (α + β) * (1 - (x + sqrt (x - 1) * sqrt (x + 1))⁻¹) ^ (-α) *
          (1 + (x + sqrt (x - 1) * sqrt (x + 1))⁻¹) ^ (-β) /
            sqrt (1 - (x + sqrt (x - 1) * sqrt (x + 1))⁻¹ ^ 2)) =
      (x - 1) ^ (-α / 2) * (x + 1) ^ (-β / 2) * (sqrt (x + 1) + sqrt (x - 1)) ^ (α + β) *
          (x - 1) ^ (-1 / 4 : ℂ) * (x + 1) ^ (-1 / 4 : ℂ) *
          (x + sqrt (x - 1) * sqrt (x + 1)) ^ ((n : ℂ) + 1 / 2) / (√(2 * π * n) : ℂ) := by
  have hw1 := one_le_norm_add_sqrt_mul_sqrt x
  have hs := arg_sqrt_add_sqrt_mem_Ioc (x + 1) (x - 1)
  obtain ⟨h₁, h₂, h₃⟩ := one_sub_inv_joukowski x
  have ha := two_mul_sqrt_div_cpow (x + 1) hs
  have hb := two_mul_sqrt_div_cpow (x - 1) hs
  have hw : x + sqrt (x - 1) * sqrt (x + 1) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hw1)
  have hs0 : sqrt (x + 1) + sqrt (x - 1) ≠ 0 := fun h ↦ hw (sqrt_eq_zero_iff.1 (by simp [h₃, h]))
  set w := x + sqrt (x - 1) * sqrt (x + 1)
  set s := sqrt (x + 1) + sqrt (x - 1)
  have hρ : ‖w⁻¹‖ ≤ 1 := norm_inv w ▸ inv_le_one_of_one_le₀ hw1
  have hroot : sqrt (1 - w⁻¹ ^ 2) = 2 * ((x - 1) ^ (1 / 4 : ℂ) * (x + 1) ^ (1 / 4 : ℂ)) / s := by
    have hmul : sqrt (1 - w⁻¹ ^ 2) = sqrt (1 - w⁻¹) * sqrt (1 + w⁻¹) := by
      rw [show 1 - w⁻¹ ^ 2 = (1 - w⁻¹) * (1 + w⁻¹) by ring]
      rcases eq_or_ne w⁻¹ 1 with h | h
      · simp [h]
      rcases eq_or_ne (-w⁻¹) 1 with h' | h'
      · simp [← h']
      exact sqrt_mul_of_re_pos (re_one_sub_pos hρ h)
        (by simpa using re_one_sub_pos ((norm_neg _).trans_le hρ) h')
    have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) * 2 ^ (1 / 2 : ℂ) = 2 := by
      rw [← cpow_add _ _ two_ne_zero, add_halves, cpow_one]
    have hs2 : s ^ (-(1 / 2) : ℂ) * s ^ (-(1 / 2) : ℂ) = s⁻¹ := by
      rw [← cpow_add _ _ hs0, ← neg_add, add_halves, cpow_neg_one]
    rw [hmul, ← cpow_one_half_eq_sqrt, ← cpow_one_half_eq_sqrt, h₁, h₂, ha, hb,
      show (1 / 2 / 2 : ℂ) = 1 / 4 by norm_num]
    linear_combination (x - 1) ^ (1 / 4 : ℂ) * (x + 1) ^ (1 / 4 : ℂ) *
      ((s ^ (-(1 / 2) : ℂ)) ^ 2 * h2 + 2 * hs2)
  have hpow : w ^ ((n : ℂ) + 1 / 2) = w ^ n * (s / √2) := by
    rw [cpow_add _ _ hw, cpow_natCast, cpow_one_half_eq_sqrt, h₃]
  have h2 : (2 : ℂ) ^ (α + β) * 2 ^ (-α) * 2 ^ (-β) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero, add_neg_cancel_comm,
      add_neg_cancel, cpow_zero]
  have hR := inv_ofReal_sqrt_mul_self (zero_le_two (α := ℝ))
  rw [ofReal_ofNat] at hR
  rw [hroot, div_div_eq_mul_div, hpow, h₁, h₂, ha, hb, neg_neg, neg_neg, cpow_add _ _ hs0,
    neg_div 4 1, cpow_neg (x - 1), cpow_neg (x + 1), mul_assoc 2 π, Real.sqrt_mul zero_le_two,
    ofReal_mul]
  linear_combination w ^ n * (√(π * n) : ℂ)⁻¹ * (x - 1) ^ (-α / 2) * (x + 1) ^ (-β / 2) *
    s ^ α * s ^ β * ((x - 1) ^ (1 / 4 : ℂ))⁻¹ * ((x + 1) ^ (1 / 4 : ℂ))⁻¹ * s * (h2 / 2 - hR)

/-- **Darboux's asymptotics of the Jacobi polynomials** for `x ∈ ℂ` off the interval `[-1, 1]`: for
all complex `α` and `β`, the quotient of `Pₙ^{(α,β)}(x)` by
`(x - 1)^{-α/2} (x + 1)^{-β/2} ((x + 1)^{1/2} + (x - 1)^{1/2})^{α+β} (x - 1)^{-1/4} (x + 1)^{-1/4}
w^{n + 1/2} (2πn)^{-1/2}`, where `w = x + (x - 1)^{1/2} (x + 1)^{1/2}`, tends to `1` as `n → ∞`. All
powers are principal; for `x < -1` the powers of `x - 1`, `x + 1` and `w` are the values on the
branch cut, with argument `π`. -/
theorem tendsto_jacobi_div_darboux (α β : ℂ) {x : ℂ} (hx : x ∉ ((↑) : ℝ → ℂ) '' Icc (-1) 1) :
    Tendsto (fun n : ℕ ↦ (jacobi α β n).eval x /
        ((x - 1) ^ (-α / 2) * (x + 1) ^ (-β / 2) *
          ((x + 1) ^ (1 / 2 : ℂ) + (x - 1) ^ (1 / 2 : ℂ)) ^ (α + β) *
          (x - 1) ^ (-1 / 4 : ℂ) * (x + 1) ^ (-1 / 4 : ℂ) *
          (x + (x - 1) ^ (1 / 2 : ℂ) * (x + 1) ^ (1 / 2 : ℂ)) ^ ((n : ℂ) + 1 / 2) /
          (√(2 * π * n) : ℂ)))
      atTop (𝓝 1) := by
  have hw1 : 1 < ‖x + sqrt (x - 1) * sqrt (x + 1)‖ :=
    (one_le_norm_add_sqrt_mul_sqrt x).lt_of_ne fun h ↦
      hx (norm_add_sqrt_mul_sqrt_eq_one_iff.1 h.symm)
  have hw : x + sqrt (x - 1) * sqrt (x + 1) ≠ 0 := norm_pos_iff.1 (one_pos.trans hw1)
  have hs : sqrt (x + 1) + sqrt (x - 1) ≠ 0 := fun h ↦
    hw (sqrt_eq_zero_iff.1 (by simp [(one_sub_inv_joukowski x).2.2, h]))
  have h₁ : x - 1 ≠ 0 := fun h ↦ hx ⟨1, by simp, by simp [sub_eq_zero.1 h]⟩
  have h₂ : x + 1 ≠ 0 := fun h ↦ hx ⟨-1, by simp, by simp [eq_neg_of_add_eq_zero_left h]⟩
  have h := isEquivalent_eval_jacobi_joukowski α β (inv_ne_zero hw)
    (norm_inv (x + _) ▸ inv_lt_one_of_one_lt₀ hw1)
  rw [inv_inv, add_comm _⁻¹, joukowski_add_sqrt_mul_sqrt] at h
  simp only [leadingTerm_eq] at h
  have hne {z : ℂ} (hz : z ≠ 0) (e : ℂ) : z ^ e ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  simp only [cpow_one_half_eq_sqrt]
  refine (isEquivalent_iff_tendsto_one ?_).1 h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (√(2 * π * n) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero (by positivity)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hne h₁ _)
    (hne h₂ _)) (hne hs _)) (hne h₁ _)) (hne h₂ _)) (hne hw _)) hn'

end Polynomial
