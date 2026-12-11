/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Gamma integrals on a product of copies of `ℂˣ`

Let `Φ` be a finite type, and give `(ℂˣ)^Φ` the product of the multiplicative Haar measures
`2 dx dy / (x² + y²)` of its factors (`TauCeti.complexUnitsMultHaar`). For `m : Φ → ℕ`, the
*gamma weight* is the Gaussian times a character of weight `m`,
`gammaWeight m a = exp (-∑_τ |a_τ|²) · ∏_τ |a_τ|^{2 m_τ}`, and the *gamma integral* at a real `x`
is `gammaIntegral m x = ∫ gammaWeight m a · |a| ^ x da`, where `|a| = ∏_τ |a_τ|²`. These are the
archimedean zeta integrals of the Gaussian test function at a CM field, with `Φ` its set of
infinite places.

The integral factors over `Φ`, and each factor is a classical Gamma integral. So for `x` with
`0 < m_τ + x` for every `τ`,
`gammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)` (`TauCeti.gammaIntegral_eq_prod`). In particular the
integrand is integrable there, the gamma integral is positive, and it is real-analytic in `x`.

## Main definitions

* `TauCeti.gammaWeight m a`: the Gaussian `exp (-∑_τ |a_τ|²)` times `∏_τ |a_τ|^{2 m_τ}`.
* `TauCeti.gammaIntegral m x`: the integral of `gammaWeight m a · |a| ^ x` over `(ℂˣ)^Φ`.

## Main results

* `TauCeti.integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar`: the one-variable integral
  `∫ exp (-|z|²) (|z|²) ^ c d×z` over `ℂˣ` is `2π · Γ(c)` for `0 < c`.
* `TauCeti.gammaIntegral_eq_prod`: `gammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)`.
* `TauCeti.integrable_gammaWeight_mul_rpow`, `TauCeti.gammaIntegral_pos`,
  `TauCeti.analyticOnNhd_gammaIntegral`: for `x > -k`, where `k ≤ m_τ` for every `τ`, the
  integrand is integrable, the gamma integral is positive, and it is real-analytic in `x`.

## Provenance

The definitions `gammaWeight`, `gammaIntegral` and the statements of
`integrable_gammaWeight_mul_rpow`, `gammaWeight_pos`, `gammaIntegral_pos` and
`analyticOnNhd_gammaIntegral` follow the declarations of
the same names in `src/Lib/SiegelWeil/Tower/FunctionalEquation.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There they are stated on the units of
`InfinitePlace E → ℂ` for a CM field `E`, with the Haar measure of that group, and proved by a
domination bound and a general Mellin-analyticity lemma; the closed form is only a remark there.
Here they are stated for any finite `Φ` with the product of the Haar measures of `ℂˣ`, and all of
them are derived from the closed form `gammaIntegral_eq_prod`, which is new.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

variable {Φ : Type*} [Fintype Φ]

/-- The **gamma weight** on `(ℂˣ)^Φ` for a weight `m : Φ → ℕ`: the Gaussian
`exp (-∑_τ |a_τ|²)` times `∏_τ |a_τ|^{2 m_τ}`. -/
noncomputable def gammaWeight (m : Φ → ℕ) (a : Φ → ℂˣ) : ℝ :=
  rexp (-∑ τ, ‖(a τ : ℂ)‖ ^ 2) * ∏ τ, Complex.normSq (a τ : ℂ) ^ m τ

/-- The **gamma integral** `∫ gammaWeight m a · |a| ^ x da` over `(ℂˣ)^Φ`, for the product of the
Haar measures `2 dx dy / (x² + y²)` of the factors, where `|a| = ∏_τ |a_τ|²`. By
`TauCeti.gammaIntegral_eq_prod` it is `∏_τ 2π · Γ(m_τ + x)` when every `m_τ + x` is positive. -/
noncomputable def gammaIntegral (m : Φ → ℕ) (x : ℝ) : ℝ :=
  ∫ a, gammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar

/-- **The Gamma integral on `ℂˣ`.** For `0 < c`, `∫ exp (-|z|²) (|z|²) ^ c d×z = 2π · Γ(c)` for
the Haar measure `2 dx dy / (x² + y²)`. -/
theorem integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar {c : ℝ} (hc : 0 < c) :
    ∫ z : ℂˣ, rexp (-‖(z : ℂ)‖ ^ 2) * (‖(z : ℂ)‖ ^ 2) ^ c ∂complexUnitsMultHaar =
      2 * π * Gamma c := by
  rw [integral_complexUnitsMultHaar (fun w ↦ rexp (-‖w‖ ^ 2) * (‖w‖ ^ 2) ^ c),
    integral_complexMultHaar_comp_norm (fun t ↦ rexp (-t ^ 2) * (t ^ 2) ^ c),
    integral_multHaar_eq_setIntegral]
  have h : ∫ t in Ioi (0 : ℝ), t⁻¹ • (rexp (-t ^ 2) * (t ^ 2) ^ c) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * c - 1) * rexp (-t ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [smul_eq_mul, rpow_two, ← rpow_natCast, ← rpow_mul ht.le, rpow_sub_one ht.ne']
    push_cast
    ring
  rw [h, integral_rpow_mul_exp_neg_rpow two_pos (by linarith), smul_eq_mul]
  ring_nf

/-- The integrand of the gamma integral is the product over `Φ` of the one-variable integrands
`exp (-|z|²) (|z|²) ^ (m_τ + x)`. -/
theorem gammaWeight_mul_rpow_eq_prod (m : Φ → ℕ) (x : ℝ) (a : Φ → ℂˣ) :
    gammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x =
      ∏ τ, rexp (-‖(a τ : ℂ)‖ ^ 2) * (‖(a τ : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x) := by
  have h_sq (τ : Φ) : 0 < ‖(a τ : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.2 (a τ).ne_zero) 2
  rw [gammaWeight, ← Real.finsetProd_rpow _ _ fun τ _ ↦ (h_sq τ).le, ← Finset.sum_neg_distrib,
    exp_sum, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq, rpow_add (h_sq τ), rpow_natCast]

/-- **The gamma integral in closed form.** If `0 < m_τ + x` for every `τ`, then
`gammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)`. -/
theorem gammaIntegral_eq_prod {m : Φ → ℕ} {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    gammaIntegral m x = ∏ τ, 2 * π * Gamma ((m τ : ℝ) + x) := by
  simp_rw [gammaIntegral, gammaWeight_mul_rpow_eq_prod]
  rw [integral_fintype_prod_eq_prod (fun τ (z : ℂˣ) ↦
    rexp (-‖(z : ℂ)‖ ^ 2) * (‖(z : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x))]
  exact Finset.prod_congr rfl fun τ _ ↦ integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar (hx τ)

variable {m : Φ → ℕ} {k : ℕ}

/-- The gamma integral is positive for `x > -k`, where `k ≤ m_τ` for every `τ`. -/
theorem gammaIntegral_pos (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) :
    0 < gammaIntegral m x := by
  have h (τ : Φ) : 0 < (m τ : ℝ) + x := by linarith [(Nat.cast_le (α := ℝ)).2 (hk τ)]
  rw [gammaIntegral_eq_prod h]
  exact Finset.prod_pos fun τ _ ↦ by have := Gamma_pos_of_pos (h τ); positivity

/-- The gamma weight is positive. -/
theorem gammaWeight_pos (a : Φ → ℂˣ) : 0 < gammaWeight m a :=
  mul_pos (exp_pos _) <| Finset.prod_pos fun τ _ ↦
    pow_pos (Complex.normSq_pos.2 (a τ).ne_zero) (m τ)

/-- The integrand `gammaWeight m a · |a| ^ x` of the gamma integral is integrable for `x > -k`,
where `k ≤ m_τ` for every `τ`. -/
theorem integrable_gammaWeight_mul_rpow (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) :
    Integrable (fun a : Φ → ℂˣ ↦ gammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  Integrable.of_integral_ne_zero (gammaIntegral_pos hk hx).ne'

/-- `Γ` is real-analytic at every positive real. -/
private theorem analyticAt_Gamma_of_pos {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ Gamma s := by
  have hC : AnalyticAt ℂ Complex.Gamma (s : ℂ) := by
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [(Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (s : ℂ) ∈ Complex.re ⁻¹' Ioi 0 by simpa using hs)] with z hz
    refine Complex.differentiableAt_Gamma z fun n h ↦ ?_
    have : (0 : ℝ) < -n := by simpa [h] using hz
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h : AnalyticAt ℝ (fun t : ℝ ↦ (Complex.Gamma t).re) s :=
    (Complex.reCLM.analyticAt _).comp (hC.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))
  exact h.congr (Filter.Eventually.of_forall fun t ↦ by simp [Complex.Gamma_ofReal])

/-- The gamma integral is real-analytic in `x > -k`, where `k ≤ m_τ` for every `τ`. -/
theorem analyticOnNhd_gammaIntegral (hk : ∀ τ, k ≤ m τ) :
    AnalyticOnNhd ℝ (gammaIntegral m) (Ioi (-(k : ℝ))) := by
  intro x (hx : -(k : ℝ) < x)
  have h (τ : Φ) (y : ℝ) (hy : -(k : ℝ) < y) : 0 < (m τ : ℝ) + y := by
    linarith [(Nat.cast_le (α := ℝ)).2 (hk τ)]
  have h_eq : gammaIntegral m =ᶠ[nhds x] fun y ↦ ∏ τ, 2 * π * Gamma ((m τ : ℝ) + y) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦
      gammaIntegral_eq_prod fun τ ↦ h τ y hy
  refine AnalyticAt.congr ?_ h_eq.symm
  exact Finset.analyticAt_fun_prod _ fun τ _ ↦ analyticAt_const.mul <|
    (analyticAt_Gamma_of_pos (h τ x hx)).comp (analyticAt_const.add analyticAt_id)

end TauCeti
