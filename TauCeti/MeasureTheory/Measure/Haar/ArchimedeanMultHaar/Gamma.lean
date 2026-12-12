/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar.PiUnits
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Gamma integrals on a product of copies of `ℂˣ`

Let `Φ` be a finite type, and give `(ℂˣ)^Φ` the product of the multiplicative Haar measures
`2 dx dy / (x² + y²)` of its factors (`TauCeti.complexUnitsMultHaar`). For `m : Φ → ℕ`, the *gamma
weight* is the Gaussian times a character of weight `m`,
`complexUnitsGammaWeight m a = exp (-∑_τ |a_τ|²) · ∏_τ |a_τ|^{2 m_τ}`, and the *gamma integral* at a
real `x` is `complexUnitsGammaIntegral m x = ∫ complexUnitsGammaWeight m a · |a| ^ x da`, where
`|a| = ∏_τ |a_τ|²`. These are the archimedean zeta integrals of the Gaussian test function at a CM
field, with `Φ` its set of infinite places.

The integral factors over `Φ`, and each factor is a classical Gamma integral. So for `x` with
`0 < m_τ + x` for every `τ`, `complexUnitsGammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)`
(`TauCeti.complexUnitsGammaIntegral_eq_prod`). In particular the integrand is integrable there, the
gamma integral is positive, and it is real-analytic in `x`.

## Main definitions

* `TauCeti.complexUnitsGammaWeight m a`: the Gaussian `exp (-∑_τ |a_τ|²)` times `∏_τ |a_τ|^{2 m_τ}`.
* `TauCeti.complexUnitsGammaIntegral m x`: the integral of `complexUnitsGammaWeight m a · |a| ^ x`
  over `(ℂˣ)^Φ`.

## Main results

* `TauCeti.integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar`: the one-variable integral
  `∫ exp (-|z|²) (|z|²) ^ c d×z` over `ℂˣ` is `2π · Γ(c)` for `0 < c`.
* `TauCeti.complexUnitsGammaIntegral_eq_prod`:
  `complexUnitsGammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)`.
* `TauCeti.complexUnitsGammaIntegral_pos`, `TauCeti.integrable_complexUnitsGammaWeight_mul_rpow`,
  `TauCeti.analyticOnNhd_complexUnitsGammaIntegral` and
  `TauCeti.analyticOnNhd_ofReal_complexUnitsGammaIntegral`: when `0 < m_τ + x` for every `τ`, the
  gamma integral is positive, its integrand is integrable, and it is real-analytic in `x`, as a
  real-valued and as a complex-valued function.
* `TauCeti.complexUnitsGammaIntegral_pos_of_le`,
  `TauCeti.integrable_complexUnitsGammaWeight_mul_rpow_of_le` and
  `TauCeti.analyticOnNhd_ofReal_complexUnitsGammaIntegral_of_le`: the same for `x > -k`, where
  `k ≤ m_τ` for every `τ`; the analyticity statement is the complex-valued one.
* `TauCeti.integral_unitsPiMultHaar_gamma`, `TauCeti.integral_units_pi_gamma` and
  `TauCeti.integrable_units_pi_gamma`: on the units of `Φ → ℂ` (through
  `ContinuousMulEquiv.piUnits`), the gamma integral against `TauCeti.unitsPiMultHaar Φ` is
  `complexUnitsGammaIntegral m x`; against any left-invariant measure `μ` finite on compacts it is
  `Measure.haarScalarFactor μ (unitsPiMultHaar Φ)` times that, and the integrand is integrable when
  `0 < m_τ + x` for every `τ`.

## Provenance

The definitions and the positivity, integrability and analyticity statements follow
`New.Exchange.gammaWeight`, `New.Exchange.gammaIntegral`,
`New.Exchange.integrable_gammaWeight_mul_rpow`, `New.Exchange.gammaWeight_pos`,
`New.Exchange.gammaIntegral_pos` and `New.Exchange.analyticOnNhd_gammaIntegral` in
`src/Lib/SiegelWeil/Tower/FunctionalEquation.lean` of grh-lean (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). There
they are stated on the units of `InfinitePlace E → ℂ` for a CM field `E`, with the Haar measure of
that group, and proved by a domination bound and a general Mellin-analyticity lemma; the closed form
is only a remark there. Here they are stated for any finite `Φ` with the product of the Haar
measures of `ℂˣ`, and all of them are derived from the closed form
`complexUnitsGammaIntegral_eq_prod`, which is new. The statements on the units of `Φ → ℂ` are in
the form of `New.Exchange.gammaIntegral` there, an integral against a Haar measure of that group;
their comparison with the product measure is new.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

variable {Φ : Type*} [Fintype Φ]

/-- The **gamma weight** on `(ℂˣ)^Φ` for a weight `m : Φ → ℕ`: the Gaussian
`exp (-∑_τ |a_τ|²)` times `∏_τ |a_τ|^{2 m_τ}`. -/
noncomputable def complexUnitsGammaWeight (m : Φ → ℕ) (a : Φ → ℂˣ) : ℝ :=
  rexp (-∑ τ, ‖(a τ : ℂ)‖ ^ 2) * ∏ τ, (‖(a τ : ℂ)‖ ^ 2) ^ m τ

/-- The **gamma integral** `∫ complexUnitsGammaWeight m a · |a| ^ x da` over `(ℂˣ)^Φ`, for the
product of the Haar measures `2 dx dy / (x² + y²)` of the factors, where `|a| = ∏_τ |a_τ|²`. By
`TauCeti.complexUnitsGammaIntegral_eq_prod` it is `∏_τ 2π · Γ(m_τ + x)` when every `m_τ + x` is
positive. -/
noncomputable def complexUnitsGammaIntegral (m : Φ → ℕ) (x : ℝ) : ℝ :=
  ∫ a, complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x
    ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar

theorem complexUnitsGammaWeight_def (m : Φ → ℕ) (a : Φ → ℂˣ) :
    complexUnitsGammaWeight m a = rexp (-∑ τ, ‖(a τ : ℂ)‖ ^ 2) * ∏ τ, (‖(a τ : ℂ)‖ ^ 2) ^ m τ :=
  (rfl)

theorem complexUnitsGammaIntegral_def (m : Φ → ℕ) (x : ℝ) :
    complexUnitsGammaIntegral m x = ∫ a, complexUnitsGammaWeight m a *
      (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x ∂Measure.pi fun _ : Φ ↦ complexUnitsMultHaar :=
  (rfl)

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
theorem complexUnitsGammaWeight_mul_rpow_eq_prod (m : Φ → ℕ) (x : ℝ) (a : Φ → ℂˣ) :
    complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x =
      ∏ τ, rexp (-‖(a τ : ℂ)‖ ^ 2) * (‖(a τ : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x) := by
  have h_sq (τ : Φ) : 0 < ‖(a τ : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.2 (a τ).ne_zero) 2
  rw [complexUnitsGammaWeight_def, ← Real.finsetProd_rpow _ _ fun τ _ ↦ (h_sq τ).le,
    ← Finset.sum_neg_distrib, exp_sum, mul_assoc, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [rpow_add (h_sq τ), rpow_natCast]

variable {m : Φ → ℕ}

/-- **The gamma integral in closed form.** If `0 < m_τ + x` for every `τ`, then
`complexUnitsGammaIntegral m x = ∏_τ 2π · Γ(m_τ + x)`. -/
theorem complexUnitsGammaIntegral_eq_prod {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    complexUnitsGammaIntegral m x = ∏ τ, 2 * π * Gamma ((m τ : ℝ) + x) := by
  simp_rw [complexUnitsGammaIntegral_def, complexUnitsGammaWeight_mul_rpow_eq_prod]
  rw [integral_fintype_prod_eq_prod (fun τ (z : ℂˣ) ↦
    rexp (-‖(z : ℂ)‖ ^ 2) * (‖(z : ℂ)‖ ^ 2) ^ ((m τ : ℝ) + x))]
  exact Finset.prod_congr rfl fun τ _ ↦ integral_exp_neg_sq_mul_rpow_complexUnitsMultHaar (hx τ)

/-- The gamma integral is positive when `0 < m_τ + x` for every `τ`. -/
theorem complexUnitsGammaIntegral_pos {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    0 < complexUnitsGammaIntegral m x := by
  rw [complexUnitsGammaIntegral_eq_prod hx]
  exact Finset.prod_pos fun τ _ ↦ by have := Gamma_pos_of_pos (hx τ); positivity

/-- The gamma weight is positive. -/
theorem complexUnitsGammaWeight_pos (a : Φ → ℂˣ) : 0 < complexUnitsGammaWeight m a :=
  mul_pos (exp_pos _) <| Finset.prod_pos fun τ _ ↦
    pow_pos (pow_pos (norm_pos_iff.2 (a τ).ne_zero) 2) (m τ)

/-- The integrand `complexUnitsGammaWeight m a · |a| ^ x` of the gamma integral is integrable
when `0 < m_τ + x` for every `τ`. -/
theorem integrable_complexUnitsGammaWeight_mul_rpow {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    Integrable (fun a : Φ → ℂˣ ↦ complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  Integrable.of_integral_ne_zero (complexUnitsGammaIntegral_pos hx).ne'

/-- The gamma integral is real-analytic on the open half-line of the `x` with `0 < m_τ + x` for
every `τ`. -/
theorem analyticOnNhd_complexUnitsGammaIntegral :
    AnalyticOnNhd ℝ (complexUnitsGammaIntegral m) {x | ∀ τ, 0 < (m τ : ℝ) + x} := by
  intro x hx
  have h_open : IsOpen {x : ℝ | ∀ τ, 0 < (m τ : ℝ) + x} := by
    have h : IsOpen (⋂ τ, {x : ℝ | 0 < (m τ : ℝ) + x}) := isOpen_iInter_of_finite fun τ ↦
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    convert h using 1
    ext
    simp
  have h_eq : complexUnitsGammaIntegral m =ᶠ[nhds x]
      fun y ↦ ∏ τ, 2 * π * Gamma ((m τ : ℝ) + y) :=
    Filter.eventually_of_mem (h_open.mem_nhds hx) fun y hy ↦ complexUnitsGammaIntegral_eq_prod hy
  refine AnalyticAt.congr ?_ h_eq.symm
  exact Finset.analyticAt_fun_prod _ fun τ _ ↦ analyticAt_const.mul <|
    (Real.analyticAt_Gamma fun n h ↦ by
      linarith [hx τ, (n.cast_nonneg : (0 : ℝ) ≤ n)]).comp (analyticAt_const.add analyticAt_id)

/-- The gamma integral, as a complex-valued function, is real-analytic on the open half-line of
the `x` with `0 < m_τ + x` for every `τ`. -/
theorem analyticOnNhd_ofReal_complexUnitsGammaIntegral :
    AnalyticOnNhd ℝ (fun x ↦ (complexUnitsGammaIntegral m x : ℂ)) {x | ∀ τ, 0 < (m τ : ℝ) + x} :=
  fun x hx ↦ (Complex.ofRealCLM.analyticAt _).comp (analyticOnNhd_complexUnitsGammaIntegral x hx)

/-! ### The forms with a lower bound `k ≤ m_τ` -/

variable {k : ℕ}

omit [Fintype Φ] in
private theorem pos_add_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) (τ : Φ) :
    0 < (m τ : ℝ) + x := by
  linarith [(Nat.cast_le (α := ℝ)).2 (hk τ)]

/-- The gamma integral is positive for `x > -k`, where `k ≤ m_τ` for every `τ`. -/
theorem complexUnitsGammaIntegral_pos_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ} (hx : -(k : ℝ) < x) :
    0 < complexUnitsGammaIntegral m x :=
  complexUnitsGammaIntegral_pos (pos_add_of_le hk hx)

/-- The integrand of the gamma integral is integrable for `x > -k`, where `k ≤ m_τ` for every
`τ`. -/
theorem integrable_complexUnitsGammaWeight_mul_rpow_of_le (hk : ∀ τ, k ≤ m τ) {x : ℝ}
    (hx : -(k : ℝ) < x) :
    Integrable (fun a : Φ → ℂˣ ↦ complexUnitsGammaWeight m a * (∏ τ, ‖(a τ : ℂ)‖ ^ 2) ^ x)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  integrable_complexUnitsGammaWeight_mul_rpow (pos_add_of_le hk hx)

/-- The gamma integral, as a complex-valued function, is real-analytic in `x > -k`, where
`k ≤ m_τ` for every `τ`. -/
theorem analyticOnNhd_ofReal_complexUnitsGammaIntegral_of_le (hk : ∀ τ, k ≤ m τ) :
    AnalyticOnNhd ℝ (fun x ↦ (complexUnitsGammaIntegral m x : ℂ)) (Ioi (-(k : ℝ))) :=
  analyticOnNhd_ofReal_complexUnitsGammaIntegral.mono fun _ hx ↦ pos_add_of_le hk hx

section PiUnits

/-! ### The gamma integral on `(Φ → ℂ)ˣ` -/

variable (Φ) (m : Φ → ℕ)

/-- **The gamma integral on `(Φ → ℂ)ˣ`.** For every weight `m` and every real `x`, the integral
over `(Φ → ℂ)ˣ` against `unitsPiMultHaar Φ` of the gamma integrand, read through
`ContinuousMulEquiv.piUnits`, is `complexUnitsGammaIntegral m x`. -/
theorem integral_unitsPiMultHaar_gamma (x : ℝ) :
    ∫ a : (Φ → ℂ)ˣ, complexUnitsGammaWeight m (ContinuousMulEquiv.piUnits a) *
      (∏ τ, ‖(ContinuousMulEquiv.piUnits a τ : ℂ)‖ ^ 2) ^ x ∂unitsPiMultHaar Φ =
        complexUnitsGammaIntegral m x := by
  have he : MeasurableEmbedding (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) := by
    simpa only [ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass] using
      (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).toHomeomorph.measurableEmbedding
  rw [complexUnitsGammaIntegral_def]
  exact (measurePreserving_piUnits Φ).integral_comp he
    (fun b ↦ complexUnitsGammaWeight m b * (∏ τ, ‖(b τ : ℂ)‖ ^ 2) ^ x)

/-- **The gamma integral on `(Φ → ℂ)ˣ` against any Haar measure.** For a left-invariant measure
`μ` on `(Φ → ℂ)ˣ` that is finite on compacts, the integral of the gamma integrand is
`complexUnitsGammaIntegral m x` times `Measure.haarScalarFactor μ (unitsPiMultHaar Φ)`, which
depends only on `μ` (and is positive when `μ` is a Haar measure). -/
theorem integral_units_pi_gamma (μ : Measure (Φ → ℂ)ˣ) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (x : ℝ) :
    ∫ a : (Φ → ℂ)ˣ, complexUnitsGammaWeight m (ContinuousMulEquiv.piUnits a) *
      (∏ τ, ‖(ContinuousMulEquiv.piUnits a τ : ℂ)‖ ^ 2) ^ x ∂μ =
        Measure.haarScalarFactor μ (unitsPiMultHaar Φ) * complexUnitsGammaIntegral m x := by
  conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μ (unitsPiMultHaar Φ)]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, integral_unitsPiMultHaar_gamma, smul_eq_mul]

/-- The gamma integrand on `(Φ → ℂ)ˣ` is integrable against every left-invariant measure that is
finite on compacts, when `0 < m_τ + x` for every `τ`. -/
theorem integrable_units_pi_gamma (μ : Measure (Φ → ℂ)ˣ) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] {x : ℝ} (hx : ∀ τ, 0 < (m τ : ℝ) + x) :
    Integrable (fun a : (Φ → ℂ)ˣ ↦ complexUnitsGammaWeight m (ContinuousMulEquiv.piUnits a) *
      (∏ τ, ‖(ContinuousMulEquiv.piUnits a τ : ℂ)‖ ^ 2) ^ x) μ := by
  rw [Measure.isMulLeftInvariant_eq_smul μ (unitsPiMultHaar Φ)]
  refine Integrable.smul_measure_nnreal ?_
  have he : MeasurableEmbedding (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)) := by
    simpa only [ContinuousMulEquiv.toHomeomorph_eq_ofClass, Homeomorph.coe_ofClass] using
      (ContinuousMulEquiv.piUnits (M := fun _ : Φ ↦ ℂ)).toHomeomorph.measurableEmbedding
  exact ((measurePreserving_piUnits Φ).integrable_comp_emb he).2
    (integrable_complexUnitsGammaWeight_mul_rpow hx)

end PiUnits

end TauCeti
