/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.Deriv.Integrable
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.Complex.VerticalStrip.Line.Integral
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Dini
import TauCeti.Analysis.SpecialFunctions.Gamma.Integral.ComplexRate
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Exp.Complex
import TauCeti.MeasureTheory.Integral.Exp.Damped

/-!
# Inverse Laplace transforms

Let `q : ℝ → ℂ` have `t ↦ e^{-ct} q(t)` integrable on `(0, ∞)`, and let
`Q(z) = ∫₀^∞ e^{-zt} q(t) dt` be its Laplace transform (DLMF 2.4.2; continuous on the closed
half-plane `Re z ≥ c` and holomorphic on the open one by
`TauCeti.continuousOn_setIntegral_cexp_neg_mul_smul` and
`TauCeti.differentiableOn_setIntegral_cexp_neg_mul_smul`). Then at every `t > 0` where `q` is
differentiable, for every `σ ≥ c`,

`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz`   (DLMF 2.4.3).

Conversely, let `Q` be holomorphic on a neighbourhood of a closed half-plane `Re z ≥ c`, with
`Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as `z → ∞` in
`Re z ≥ c`, where every `Re α_s` is positive. Then the improper Bromwich integral
`q(t) = lim_{η → ∞} (2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz` exists for every `t > 0` and does not
depend on `σ ≥ c`, and `q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`
(DLMF 2.4.4–2.4.5). No sign condition on `c` is needed.

The Bromwich integrals are written with the path `z = σ + iy`, `dz = i dy`, as
`(2πi)⁻¹ ∫_{-η}^{η} e^{t(σ+iy)} Q(σ+iy) i dy`.

## Main results

* `TauCeti.tendsto_inverseLaplace_of_differentiableAt`: the inversion formula DLMF 2.4.3.
* `TauCeti.tendsto_inverseLaplace_cpow_neg`: the Bromwich integral of `z^{-α}` is
  `t^{α-1}/Γ(α)` for `Re α > 0`.
* `MeasureTheory.Integrable.tendsto_inverseLaplace`: a Bromwich integral whose integrand is
  integrable on the line converges, to the integral over the whole line.
* `TauCeti.tendsto_inverseLaplace_sub`: Bromwich integrals of a function tending to `0` at
  infinity in a half-plane do not depend on the line.
* `Real.intervalIntegrable_bromwich_iff`: the Bromwich factor preserves interval integrability.
* `TauCeti.exists_inverseLaplace_isBigO_of_one_lt`,
  `TauCeti.exists_inverseLaplace_isBigO_of_deriv`: a function with power decay of order greater
  than `1`, or of positive order together with its derivative, has a Bromwich integral
  independent of the line, for every real `t` respectively every `t ≠ 0`, of order `t^{a-1}` as
  `t → 0+`.
* `Asymptotics.exists_inverseLaplace_hasExpansion_of_re_pos`,
  `Asymptotics.exists_inverseLaplace_hasExpansion`: DLMF 2.4.4–2.4.5.

## References

* NIST *Digital Library of Mathematical Functions*, Chapter 2 (F. W. J. Olver and R. Wong),
  §2.4(ii), <https://dlmf.nist.gov/2.4.ii>, equations 2.4.2–2.4.5.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>): the inversion
formula from `DLMF/AsymptoticApproximations/Integrals/Watson.lean` (`laplace_inversion`,
`tendsto_bromwichPartialIntegral_Gamma_cpow`), here derived from the two-sided inversion at a
Dini point; the power-decay inversion from `DLMFMathlib/Analysis/Complex/LaplaceInversion.lean`
(`exists_inverseLaplace_of_norm_le_rpow`, `tendsto_integral_exp_mul_vertical_of_deriv`,
`exists_inverseLaplace_of_deriv_norm_le_rpow`); and the expansion from
`DLMF/AsymptoticApproximations/Integrals/InverseLaplace.lean`
(`exists_inverseLaplace_hasExpansion'`), here without the condition `c > 0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Complex Asymptotics
open scoped Topology Real Interval

namespace TauCeti

/-- The Bromwich normalisation: `(2πi)⁻¹ ∫ F(y) i dy = (2π)⁻¹ ∫ F(y) dy`. -/
private theorem inv_two_pi_I_mul_intervalIntegral_mul_I (F : ℝ → ℂ) (a b : ℝ) :
    (2 * π * I)⁻¹ * ∫ y in a..b, F y * I = (2 * π : ℂ)⁻¹ * ∫ y in a..b, F y := by
  rw [intervalIntegral.integral_mul_const, mul_inv, mul_comm (∫ y in a..b, F y) I, ← mul_assoc,
    mul_assoc _ I⁻¹ I, inv_mul_cancel₀ I_ne_zero, mul_one]

/-- **The inversion formula for the Laplace transform** (DLMF 2.4.3). If `e^{-ct} q(t)` is
integrable on `(0, ∞)` and `q` is differentiable at `t > 0`, then for every `σ ≥ c` the
symmetric truncations of the Bromwich integral
`(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} Q(z) dz` of the Laplace transform `Q(z) = ∫₀^∞ e^{-zu} q(u) du`
tend to `q(t)` as `η → ∞`. -/
theorem tendsto_inverseLaplace_of_differentiableAt {q : ℝ → ℂ} {c σ t : ℝ}
    (hq : IntegrableOn (fun t => Real.exp (-c * t) • q t) (Ioi 0)) (hσ : c ≤ σ) (ht : 0 < t)
    (hqt : DifferentiableAt ℝ q t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ * ∫ y in -η..η,
        cexp (t * (σ + y * I)) * (∫ u in Ioi (0 : ℝ), cexp (-((σ + y * I) * u)) * q u) * I)
      atTop (𝓝 (q t)) := by
  have hσq : IntegrableOn (fun u => Real.exp (-σ * u) • q u) (Ioi 0) :=
    integrable_exp_neg_mul_smul_of_le hq
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => le_of_lt hu) hσ
  have heq : (fun u : ℝ => (Real.exp (-σ * u) : ℂ) * (Ioi 0).indicator q u) =
      (Ioi 0).indicator (fun u => Real.exp (-σ * u) • q u) := by
    funext u
    simp only [Complex.real_smul, indicator_mul_right]
  have hg : Integrable fun u : ℝ => (Real.exp (-σ * u) : ℂ) * (Ioi 0).indicator q u := by
    rw [heq, integrable_indicator_iff measurableSet_Ioi]
    exact hσq
  have hm : AEStronglyMeasurable ((Ioi 0).indicator q) volume :=
    (aestronglyMeasurable_fun_smul_iff₀
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).aestronglyMeasurable
      (.of_forall fun u => Real.exp_ne_zero _)).mp
      (by simpa only [Complex.real_smul] using hg.aestronglyMeasurable)
  -- the extension of `q` by `0` agrees with `q` near `t > 0`, so it is differentiable at `t`
  have hqt' : DifferentiableAt ℝ ((Ioi 0).indicator q) t :=
    hqt.congr_of_eventuallyEq (eqOn_indicator.eventuallyEq_of_mem (Ioi_mem_nhds ht))
  obtain ⟨δ, hδ, hdini⟩ := hqt'.exists_intervalIntegrable_inv_smul_sub hm
  have h := tendsto_truncated_laplaceInv_of_dini hg hδ.ne'
    (by simpa only [Complex.real_smul, ofReal_inv, ← div_eq_inv_mul] using hdini)
  rw [indicator_of_mem (mem_Ioi.mpr ht)] at h
  refine h.congr fun η => ?_
  rw [inv_two_pi_I_mul_intervalIntegral_mul_I, one_div]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hi : ∫ u : ℝ, cexp (-((σ + y * I) * u)) * (Ioi 0).indicator q u =
      ∫ u in Ioi (0 : ℝ), cexp (-((σ + y * I) * u)) * q u := by
    rw [← integral_indicator measurableSet_Ioi]
    simp only [indicator_mul_right]
  rw [hi, mul_comm, mul_comm (t : ℂ)]

/-- **The Bromwich integral of a complex power.** For `Re α > 0`, `σ > 0` and `t > 0`, the
symmetric truncations of `(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} z^{-α} dz` tend to `t^{α-1}/Γ(α)`. -/
theorem tendsto_inverseLaplace_cpow_neg {α : ℂ} (hα : 0 < α.re) {σ t : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
        ∫ y in -η..η, cexp (t * (σ + y * I)) * (σ + y * I) ^ (-α) * I)
      atTop (𝓝 ((t : ℂ) ^ (α - 1) / Gamma α)) := by
  have hΓ : Gamma α ≠ 0 := Gamma_ne_zero_of_re_pos hα
  have hq : IntegrableOn (fun u => Real.exp (-σ * u) • ((u : ℂ) ^ (α - 1) / Gamma α))
      (Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (α - 1) * cexp (-(σ * u)) / Gamma α)
        (Ioi 0) := (integrableOn_cpow_mul_exp_neg_mul_Ioi hα (w := σ) (by simpa using hσ)).div_const
          (Gamma α)
    refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [Complex.real_smul, ofReal_exp, ofReal_mul, ofReal_neg, neg_mul]
    ring
  have hqt : DifferentiableAt ℝ (fun u : ℝ => (u : ℂ) ^ (α - 1) / Gamma α) t :=
    ((((hasDerivAt_id (t : ℂ)).cpow_const (c := α - 1)
      (ofReal_mem_slitPlane.mpr ht)).comp_ofReal).div_const _).differentiableAt
  refine (tendsto_inverseLaplace_of_differentiableAt hq le_rfl ht hqt).congr fun η => ?_
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hint := integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα (z := σ + y * I) (by simpa using hσ)
  congr 2
  rw [← mul_div_cancel_left₀ ((σ + y * I : ℂ) ^ (-α)) hΓ, ← hint, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring

/-- **The Bromwich integral does not depend on the line.** If `R` is continuous on the closed
half-plane `c ≤ Re z`, holomorphic on the open one, and tends to `0` at infinity in the closed
half-plane, then for every real `t` the truncated Bromwich integrals of `R` on two lines
`Re z = d` and `Re z = e` with `c ≤ d, e` differ by a quantity that tends to `0`. -/
theorem tendsto_inverseLaplace_sub {R : ℂ → ℂ} {c d e : ℝ} (t : ℝ) (hd : c ≤ d) (he : c ≤ e)
    (hRc : ContinuousOn R {z | c ≤ z.re}) (hR : DifferentiableOn ℂ R {z | c < z.re})
    (hR0 : Tendsto R (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) (𝓝 0)) :
    Tendsto (fun η : ℝ =>
      (2 * π * I)⁻¹ * (∫ y in -η..η, cexp (t * (e + y * I)) * R (e + y * I) * I) -
        (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (d + y * I)) * R (d + y * I) * I)
      atTop (𝓝 0) := by
  have hS : re ⁻¹' [[d, e]] ⊆ {z | c ≤ z.re} := fun z hz => (le_min hd he).trans hz.1
  have hb : IsBoundedUnder (· ≤ ·) (Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' [[d, e]]))
      (fun z => ‖cexp (t * z)‖) :=
    isBoundedUnder_of_eventually_le (eventually_inf_principal.mpr (.of_forall fun z hz =>
      norm_exp_ofReal_mul_le_of_re_mem_uIcc hz))
  have hf := ((hR0.mono_left (inf_le_inf_left _ (principal_mono.mpr hS))).zero_mul_isBoundedUnder_le
    hb)
  have hSo : re ⁻¹' uIoo d e ⊆ {z | c < z.re} := fun z hz => (le_min hd he).trans_lt hz.1
  have hcont : ContinuousOn (fun z => R z * cexp (t * z)) (re ⁻¹' [[d, e]]) :=
    (hRc.mono hS).mul (by fun_prop : Continuous fun z : ℂ => cexp (t * z)).continuousOn
  have hdiff : DifferentiableOn ℂ (fun z => R z * cexp (t * z)) (re ⁻¹' uIoo d e) :=
    (hR.mono hSo).mul (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (t * z)).differentiableOn
  have h := (Contour.tendsto_intervalIntegral_vertical_sub_of_tendsto_zero hcont hdiff
    hf).const_mul (2 * π : ℂ)⁻¹
  simp only [mul_zero, mul_sub] at h
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I]
  simpa only [mul_comm (R _)] using h

/-- Multiplying `G y` by the Bromwich factor `e^{t(c+iy)} i` preserves interval integrability
between `a` and `b`. -/
@[simp] theorem _root_.Real.intervalIntegrable_bromwich_iff (t : ℝ) {c : ℝ} {G : ℝ → ℂ}
    (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ cexp (t * (c + y * I)) * G y * I) volume a b ↔
      IntervalIntegrable G volume a b := by
  have he (y : ℝ) : cexp (t * (c + y * I)) * G y * I =
      (cexp (t * c) * I) • (cexp (-(-(t * I)) * y) • G y) := by
    rw [neg_neg, smul_eq_mul, smul_eq_mul, mul_add, Complex.exp_add]
    rw [show (t : ℂ) * (y * I) = t * I * y by ring]
    ring
  simp only [he, intervalIntegrable_fun_smul_iff, intervalIntegrable_cexp_neg_mul_smul_iff,
    mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero, false_or]

/-- **Absolutely convergent Bromwich integrals.** If the Bromwich integrand
`y ↦ e^{t(σ+iy)} R(σ+iy)` is integrable on `ℝ`, then the symmetric truncations of
`(2πi)⁻¹ ∫_{σ-iη}^{σ+iη} e^{tz} R(z) dz` tend to `(2π)⁻¹ ∫ e^{t(σ+iy)} R(σ+iy) dy` as `η → ∞`. -/
theorem _root_.MeasureTheory.Integrable.tendsto_inverseLaplace {R : ℂ → ℂ} {σ t : ℝ}
    (h : Integrable fun y : ℝ => cexp (t * (σ + y * I)) * R (σ + y * I)) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
        ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I)
      atTop (𝓝 ((2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (σ + y * I)) * R (σ + y * I))) := by
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I]
  exact (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id).const_mul _

/-- A bound `‖R(σ + iy)‖ ≤ C ‖σ + iy‖^{-a}` with `a > 1` and `σ > 0` makes the Bromwich integrand
integrable on the line, with the integral bounded by `e^{tσ} C σ^{1-a} ∫ ‖1 + iy‖^{-a} dy`. -/
private theorem integrable_and_norm_integral_le {R : ℂ → ℂ} {σ C t a : ℝ} (hσ : 0 < σ)
    (ha : 1 < a) (hR : Continuous fun y : ℝ => R (σ + y * I))
    (hb : ∀ y : ℝ, ‖R (σ + y * I)‖ ≤ C * ‖(σ : ℂ) + y * I‖ ^ (-a)) :
    Integrable (fun y : ℝ => cexp (t * (σ + y * I)) * R (σ + y * I)) ∧
      ‖∫ y : ℝ, cexp (t * (σ + y * I)) * R (σ + y * I)‖ ≤
        Real.exp (t * σ) * C * (σ ^ (1 - a) * ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a)) := by
  have hi := (integrable_norm_add_mul_I_rpow_neg ha hσ.ne').const_mul (Real.exp (t * σ) * C)
  have hb' (y : ℝ) : ‖cexp (t * (σ + y * I)) * R (σ + y * I)‖ ≤
      Real.exp (t * σ) * C * ‖(σ : ℂ) + y * I‖ ^ (-a) := by
    rw [norm_mul, norm_exp, mul_assoc]
    have : (t * ((σ : ℂ) + y * I)).re = t * σ := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (hb y) (Real.exp_pos _).le
  refine ⟨hi.mono' ((by fun_prop : Continuous fun y : ℝ =>
    cexp (t * (σ + y * I))).mul hR).aestronglyMeasurable (.of_forall hb'), ?_⟩
  refine (norm_integral_le_of_norm_le hi (.of_forall hb')).trans_eq ?_
  rw [integral_const_mul, integral_norm_add_mul_I_rpow_neg, abs_of_pos hσ]

/-- **Inverse Laplace transforms of absolutely integrable decay.** Let `R` be continuous on the
closed half-plane `c ≤ Re z` and holomorphic on the open one, with `R(z) = O(‖z‖^{-a})` at
infinity in the closed half-plane, for some `a > 1`. Then the Bromwich integral `q(t)` of `R`
exists for every real `t` and does not depend on the line `Re z = σ ≥ c`, and
`q(t) = O(t^{a-1})` as `t → 0+`. -/
theorem exists_inverseLaplace_isBigO_of_one_lt {R : ℂ → ℂ} {c a : ℝ} (ha : 1 < a)
    (hRc : ContinuousOn R {z | c ≤ z.re}) (hR : DifferentiableOn ℂ R {z | c < z.re})
    (hRa : R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-a)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      q =O[𝓝[>] 0] fun t => t ^ (a - 1) := by
  obtain ⟨C, -, hC⟩ := hRa.exists_pos
  have hb := hC.bound
  rw [eventually_inf_principal, hasBasis_cobounded_norm.eventually_iff] at hb
  obtain ⟨K, -, hK⟩ := hb
  set S := max c (max K 1)
  have hcS : c ≤ S := le_max_left _ _
  have hKS : K ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS : 0 < S := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hlarge (σ : ℝ) (hσ : S ≤ σ) (t : ℝ) :
      Integrable (fun y : ℝ => cexp (t * (σ + y * I)) * R (σ + y * I)) ∧
        ‖∫ y : ℝ, cexp (t * (σ + y * I)) * R (σ + y * I)‖ ≤
          Real.exp (t * σ) * C * (σ ^ (1 - a) * ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a)) := by
    refine integrable_and_norm_integral_le (C := C) (t := t) (hS.trans_le hσ) ha
      (hRc.comp_continuous (by fun_prop) fun y => by simpa using hcS.trans hσ)
      fun y => ?_
    have hn : σ ≤ ‖(σ : ℂ) + y * I‖ := by
      simpa [abs_of_pos (hS.trans_le hσ)] using abs_re_le_norm ((σ : ℂ) + y * I)
    have hre : c ≤ ((σ : ℂ) + y * I).re := by simpa using hcS.trans hσ
    have h := hK (hKS.trans (hσ.trans hn)) hre
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h
  have hR0 := hRa.trans_tendsto
    ((tendsto_norm_rpow_cobounded (by linarith)).mono_left inf_le_left)
  let q : ℝ → ℂ := fun t => (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (S + y * I)) * R (S + y * I)
  have hspec (t : ℝ) (σ : ℝ) (hσ : c ≤ σ) : Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t)) := by
    have h := (hlarge S le_rfl t).1.tendsto_inverseLaplace.add
      (tendsto_inverseLaplace_sub t hcS hσ hRc hR hR0)
    rw [add_zero] at h
    exact h.congr fun η => add_sub_cancel _ _
  refine ⟨q, hspec, IsBigO.of_bound (‖(2 * π : ℂ)⁻¹‖ * Real.exp 1 * C *
    ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a)) ?_⟩
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_ge_atTop S] with t
    (ht : 0 < t) hSt
  have hqt : q t = (2 * π : ℂ)⁻¹ * ∫ y : ℝ, cexp (t * (t⁻¹ + y * I)) * R (t⁻¹ + y * I) :=
    tendsto_nhds_unique (hspec t t⁻¹ (hcS.trans hSt))
      (hlarge t⁻¹ hSt t).1.tendsto_inverseLaplace
  rw [hqt, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  calc _ ≤ ‖(2 * π : ℂ)⁻¹‖ * (Real.exp (t * t⁻¹) * C * ((t⁻¹) ^ (1 - a) *
        ∫ y : ℝ, ‖(1 : ℂ) + y * I‖ ^ (-a))) :=
        mul_le_mul_of_nonneg_left (hlarge t⁻¹ hSt t).2 (norm_nonneg _)
    _ = _ := by
      rw [mul_inv_cancel₀ ht.ne', Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
      ring

/-- **Integration by parts in the Bromwich integral.** Let `R` be holomorphic at every point of
the line `Re z = σ` and tend to `0` along it, and let `t ≠ 0`. If the truncated Bromwich
integrals of `R′` tend to `L`, then those of `R` tend to `-L / t`. -/
theorem tendsto_inverseLaplace_of_deriv {R : ℂ → ℂ} {σ t : ℝ} {L : ℂ} (ht : t ≠ 0)
    (hR : ∀ y : ℝ, AnalyticAt ℂ R (σ + y * I))
    (hzero : Tendsto (fun y : ℝ => R (σ + y * I)) (cocompact ℝ) (𝓝 0))
    (hlim : Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * deriv R (σ + y * I) * I) atTop (𝓝 L)) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (-L / t)) := by
  simp only [inv_two_pi_I_mul_intervalIntegral_mul_I] at hlim ⊢
  set c : ℂ := (2 * π : ℂ)⁻¹
  set u : ℝ → ℂ := fun y => cexp (t * (σ + y * I)) with hu_def
  set v : ℝ → ℂ := fun y => R (σ + y * I)
  have hu (y : ℝ) : HasDerivAt u (t * I * u y) y := by
    have h := (((((hasDerivAt_id (y : ℂ)).mul_const I).const_add (σ : ℂ)).const_mul
      (t : ℂ)).comp_ofReal).cexp
    simp only [id] at h
    convert h using 1
    simp only [hu_def]
    ring
  have hv (y : ℝ) : HasDerivAt v (I * deriv R (σ + y * I)) y := by
    have h := ((hR y).differentiableAt.hasDerivAt.comp (y : ℂ)
      (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (σ : ℂ))).comp_ofReal
    simp only [id, Function.comp_def] at h
    convert h using 1
    ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun y => (hu y).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
  have hdc : Continuous fun y : ℝ => deriv R (σ + y * I) :=
    continuous_comp_ofReal_add_mul_I fun y => (hR y).deriv.continuousAt
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have he (T : ℝ) : c * ∫ y in -T..T, u y * v y =
      (c * (u T * v T - u (-T) * v (-T)) / I - c * ∫ y in -T..T, u y * deriv R (σ + y * I)) /
        t := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := -T) (b := T)
      huc.continuousOn hvc.continuousOn (fun y _ => hu y) (fun y _ => hv y)
      ((continuous_const.mul huc).intervalIntegrable _ _)
      ((continuous_const.mul hdc).intervalIntegrable _ _)
    have h₁ : (fun y : ℝ => u y * (I * deriv R (σ + y * I))) =
        fun y : ℝ => I * (u y * deriv R (σ + y * I)) := by
      funext y
      ring
    have h₂ : (fun y : ℝ => t * I * u y * v y) = fun y : ℝ => (t * I) * (u y * v y) := by
      funext y
      ring
    rw [h₁, h₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    rw [eq_div_iff htc, div_eq_mul_inv, inv_I]
    linear_combination (-c * I) * h + (c * (∫ y in -T..T, u y * deriv R (σ + y * I)) +
      c * t * ∫ y in -T..T, u y * v y) * I_sq
  have hzero' : Tendsto (fun y => u y * v y) (cocompact ℝ) (𝓝 0) := by
    refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of_eventually_le
      (a := Real.exp (t * σ)) (.of_forall fun y => ?_)) hzero
    simp [u, norm_exp]
  have hb := (hzero'.mono_left atTop_le_cocompact).sub
    ((hzero'.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot)
  have h := (((hb.const_mul c).div_const I).sub hlim).div_const (t : ℂ)
  simp only [sub_self, mul_zero, zero_div, zero_sub] at h
  exact h.congr fun T => (he T).symm

/-- **Inverse Laplace transforms of power decay.** Let `R` be holomorphic on a neighbourhood of
the closed half-plane `c ≤ Re z`, with `R(z) = O(‖z‖^{-a})` and `R′(z) = O(‖z‖^{-a-1})` at
infinity there, for some `a > 0`. Then the Bromwich integral `q(t)` of `R` exists for every
`t ≠ 0` and does not depend on the line `Re z = σ ≥ c`, and `q(t) = O(t^{a-1})` as `t → 0+`. -/
theorem exists_inverseLaplace_isBigO_of_deriv {R : ℂ → ℂ} {c a : ℝ} (ha : 0 < a)
    (hR : AnalyticOnNhd ℂ R {z | c ≤ z.re})
    (hRa : R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-a))
    (hRd : deriv R =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(a + 1))) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, t ≠ 0 → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * R (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      q =O[𝓝[>] 0] fun t => t ^ (a - 1) := by
  have hsub : {z : ℂ | c < z.re} ⊆ {z | c ≤ z.re} := ofPred_subset_ofPred.mpr fun _ => le_of_lt
  obtain ⟨qD, hqD, hbD⟩ := exists_inverseLaplace_isBigO_of_one_lt (by linarith : 1 < a + 1)
    hR.deriv.continuousOn (hR.deriv.differentiableOn.mono hsub) hRd
  have hR0 := hRa.trans_tendsto
    ((tendsto_norm_rpow_cobounded (neg_neg_of_pos ha)).mono_left inf_le_left)
  refine ⟨fun t => -qD t / t, fun t ht σ hσ => ?_, ?_⟩
  · exact tendsto_inverseLaplace_of_deriv ht (fun y => hR _ (by simpa using hσ))
      (hR0.comp (tendsto_ofReal_add_mul_I_cocompact hσ)) (hqD t σ hσ)
  · obtain ⟨B, -, hB⟩ := hbD.exists_pos
    refine IsBigO.of_bound B ?_
    filter_upwards [self_mem_nhdsWithin, hB.bound] with t (ht : 0 < t) hbt
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), add_sub_cancel_right] at hbt
    rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), div_le_iff₀ ht,
      mul_assoc, ← Real.rpow_add_one ht.ne', sub_add_cancel]
    exact hbt

/-- Truncated Bromwich integrals are linear: subtracting a finite sum of functions continuous on
the line commutes with the truncated integral. -/
private theorem inverseLaplace_sub_sum {Q : ℂ → ℂ} {P : ℕ → ℂ → ℂ} {σ t : ℝ}
    (hQ : Continuous fun y : ℝ => Q (σ + y * I))
    (hP : ∀ s, Continuous fun y : ℝ => P s (σ + y * I)) (N : ℕ) (η : ℝ) :
    (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (σ + y * I)) *
        (Q (σ + y * I) - ∑ s ∈ Finset.range N, P s (σ + y * I)) * I =
      (2 * π * I)⁻¹ * (∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) -
        ∑ s ∈ Finset.range N,
          (2 * π * I)⁻¹ * ∫ y in -η..η, cexp (t * (σ + y * I)) * P s (σ + y * I) * I := by
  have hc (f : ℝ → ℂ) (hf : Continuous f) :
      Continuous fun y : ℝ => cexp (t * (σ + y * I)) * f y * I :=
    ((by fun_prop : Continuous fun y : ℝ => cexp (t * (σ + y * I))).mul hf).mul continuous_const
  simp only [mul_sub, Finset.mul_sum, sub_mul, Finset.sum_mul]
  rw [intervalIntegral.integral_sub ((hc _ hQ).intervalIntegrable _ _)
    ((continuous_finsetSum _ fun s _ => hc _ (hP s)).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun s _ => (hc _ (hP s)).intervalIntegrable _ _,
    mul_sub, Finset.mul_sum]

/-- The Bromwich integral of `Γ(α) b z^{-α}` is `b t^{α-1}` for `Re α > 0`, `σ > 0`, `t > 0`. -/
private theorem tendsto_inverseLaplace_cpow_neg_mul {α b : ℂ} (hα : 0 < α.re) {σ t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
      ∫ y in -η..η, cexp (t * (σ + y * I)) * ((σ + y * I) ^ (-α) * (Gamma α * b)) * I)
      atTop (𝓝 (b * (t : ℂ) ^ (α - 1))) := by
  have h := (tendsto_inverseLaplace_cpow_neg hα hσ ht).const_mul (Gamma α * b)
  have hΓ := Gamma_ne_zero_of_re_pos hα
  have hcancel : Gamma α * b * ((t : ℂ) ^ (α - 1) / Gamma α) = b * (t : ℂ) ^ (α - 1) := by
    field_simp
  rw [hcancel] at h
  refine h.congr fun η => ?_
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2
  funext y
  ring

/-- The remainder after `N` terms of an expansion `∑ Γ(α_s) a_s z^{-α_s}`, on a half-plane
`c ≤ Re z` with `c > 0`, has a Bromwich integral of order `t^{Re α_N - 1}` as `t → 0+`. -/
private theorem exists_inverseLaplace_sub_sum {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ} {N : ℕ}
    (hc : 0 < c) (hQ : AnalyticOnNhd ℂ Q {z | c ≤ z.re}) (hαN : 0 < (α N).re)
    (hexp : (fun z => Q z - ∑ s ∈ Finset.range N, z ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => z ^ (-α N))
    (hexp' : (fun z => deriv Q z -
        ∑ s ∈ Finset.range N, z ^ (-α s - 1) * -(α s * Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => z ^ (-α N - 1)) :
    ∃ qN : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * (Q (σ + y * I) - ∑ s ∈ Finset.range N,
            (σ + y * I) ^ (-α s) * (Gamma (α s) * a s)) * I) atTop (𝓝 (qN t))) ∧
      qN =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) := by
  have hslit {z : ℂ} (hz : c ≤ z.re) : z ∈ slitPlane := Or.inl (hc.trans_le hz)
  have hRd {z : ℂ} (hz : c ≤ z.re) :
      deriv (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s)) z =
        deriv Q z - ∑ s ∈ Finset.range N, z ^ (-α s - 1) * -(α s * Gamma (α s) * a s) := by
    refine ((hQ z hz).differentiableAt.hasDerivAt.sub
      (HasDerivAt.fun_sum fun s _ => ?_)).deriv
    convert ((hasDerivAt_id' z).cpow_const (c := -α s) (hslit hz)).mul_const
      (Gamma (α s) * a s) using 1
    ring
  have hRa : AnalyticOnNhd ℂ
      (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s)) {z | c ≤ z.re} :=
    hQ.fun_sub fun z hz => Finset.analyticAt_fun_sum _ fun s _ =>
      (analyticAt_id.cpow analyticAt_const (hslit hz)).mul analyticAt_const
  have h1 : (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(α N).re) :=
    hexp.trans_cpow_rpow (by simp)
  have h2 : deriv (fun w => Q w - ∑ s ∈ Finset.range N, w ^ (-α s) * (Gamma (α s) * a s))
      =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-((α N).re + 1)) := by
    refine (hexp'.trans_cpow_rpow (a := -((α N).re + 1))
      (by simp [sub_eq_add_neg, add_comm])).congr'
        ?_ EventuallyEq.rfl
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    exact (hRd hz).symm
  obtain ⟨qN, h3, h4⟩ := exists_inverseLaplace_isBigO_of_deriv hαN hRa h1 h2
  exact ⟨qN, fun t ht => h3 t ht.ne', h4⟩

end TauCeti

namespace Asymptotics

open TauCeti

/-- **Inverse Laplace transforms of asymptotic expansions** (DLMF 2.4.4–2.4.5), for exponents
with positive real parts. Let `Q` be holomorphic on a neighbourhood of the closed half-plane
`c ≤ Re z`, with `Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as
`z → ∞` in that half-plane, in the sense of `Asymptotics.HasAsymptoticExpansion`, where every
`Re α_s` is positive. Then the Bromwich integral `q(t)` of `Q` exists for every `t > 0`, does not
depend on the line `Re z = σ ≥ c`, and `q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as
`t → 0+`, for every `N`. -/
theorem exists_inverseLaplace_hasExpansion_of_re_pos {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ}
    (hQ : ∃ U : Set ℂ, IsOpen U ∧ {z | c ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ Q U)
    (hα : ∀ s, 0 < (α s).re)
    (hexp : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * a s) Q)
    (hexp' : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s - 1)) (fun s => -(α s * Gamma (α s) * a s)) (deriv Q)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      ∀ N, (fun t : ℝ => q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1))
        =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) := by
  obtain ⟨U, hU, hcU, hQU⟩ := hQ
  rw [hasAsymptoticExpansion_iff] at hexp hexp'
  simp only [smul_eq_mul] at hexp hexp'
  have hQa (c' : ℝ) (hc' : c ≤ c') : AnalyticOnNhd ℂ Q {z | c' ≤ z.re} :=
    fun z hz => hQU.analyticOnNhd hU z (hcU (hc'.trans hz))
  have h10 : Q =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}] fun z => ‖z‖ ^ (-(α 0).re) := by
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using
      (hexp 0).trans_cpow_rpow (a := -(α 0).re) (by simp)
  have h20 : deriv Q =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}]
      fun z => ‖z‖ ^ (-((α 0).re + 1)) := by
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using
      (hexp' 0).trans_cpow_rpow (a := -((α 0).re + 1)) (by simp [sub_eq_add_neg, add_comm])
  obtain ⟨q, hq, -⟩ := exists_inverseLaplace_isBigO_of_deriv (hα 0) (hQa c le_rfl) h10 h20
  refine ⟨q, fun t ht => hq t ht.ne', fun N => ?_⟩
  -- the remainder after `N` terms is treated on the half-plane `c' ≤ Re z`, with `c' = max c 1`
  obtain ⟨c', hcc', hc'0⟩ : ∃ c' : ℝ, c ≤ c' ∧ 0 < c' :=
    ⟨max c 1, le_max_left _ _, zero_lt_one.trans_le (le_max_right _ _)⟩
  have hl : Bornology.cobounded ℂ ⊓ 𝓟 {z | c' ≤ z.re} ≤
      Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re} :=
    inf_le_inf_left _ (principal_mono.mpr fun z hz => hcc'.trans hz)
  obtain ⟨qN, hqN, hbN⟩ := exists_inverseLaplace_sub_sum hc'0 (hQa c' hcc') (hα N)
    ((hexp N).mono hl) ((hexp' N).mono hl)
  have hslit (y : ℝ) : (c' : ℂ) + y * I ∈ slitPlane := Or.inl (by simpa using hc'0)
  have he (t : ℝ) (ht : 0 < t) :
      q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1) = qN t := by
    refine tendsto_nhds_unique ?_ (hqN t ht c' le_rfl)
    refine ((hq t ht.ne' c' hcc').sub (tendsto_finsetSum _ fun s _ =>
      tendsto_inverseLaplace_cpow_neg_mul (hα s) hc'0 ht)).congr fun η => ?_
    exact (inverseLaplace_sub_sum (P := fun s z => z ^ (-α s) * (Gamma (α s) * a s))
      (continuous_comp_ofReal_add_mul_I fun y => (hQa c' hcc' _ (by simp)).continuousAt)
      (fun s => continuous_comp_ofReal_add_mul_I (F := fun z => z ^ (-α s) * (Gamma (α s) * a s))
        fun y => (continuousAt_id.cpow continuousAt_const (hslit y)).mul continuousAt_const)
      N η).symm
  exact hbN.congr' (eventually_nhdsWithin_of_forall fun t ht => (he t ht).symm)
    EventuallyEq.rfl

/-- **Inverse Laplace transforms of asymptotic expansions** (DLMF 2.4.4–2.4.5). Let `Q` be
holomorphic on a neighbourhood of the closed half-plane `c ≤ Re z`, with
`Q(z) ∼ ∑ Γ(α_s) a_s z^{-α_s}` and `Q′(z) ∼ -∑ α_s Γ(α_s) a_s z^{-α_s-1}` as `z → ∞` in that
half-plane, where `Re α_0 > 0` and the real parts `Re α_s` strictly increase. Then the Bromwich
integral `q(t)` of `Q` exists for every `t > 0`, does not depend on the line `Re z = σ ≥ c`, and
`q(t) - ∑_{s<N} a_s t^{α_s - 1} = O(t^{Re α_N - 1})` as `t → 0+`, for every `N`. -/
theorem exists_inverseLaplace_hasExpansion {Q : ℂ → ℂ} {c : ℝ} {α a : ℕ → ℂ}
    (hQ : ∃ U : Set ℂ, IsOpen U ∧ {z | c ≤ z.re} ⊆ U ∧ DifferentiableOn ℂ Q U)
    (hα0 : 0 < (α 0).re) (hα : StrictMono fun s => (α s).re)
    (hexp : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * a s) Q)
    (hexp' : HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re})
      (fun s z => z ^ (-α s - 1)) (fun s => -(α s * Gamma (α s) * a s)) (deriv Q)) :
    ∃ q : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → ∀ σ : ℝ, c ≤ σ → Tendsto (fun η : ℝ => (2 * π * I)⁻¹ *
          ∫ y in -η..η, cexp (t * (σ + y * I)) * Q (σ + y * I) * I) atTop (𝓝 (q t))) ∧
      ∀ N, (fun t : ℝ => q t - ∑ s ∈ Finset.range N, a s * (t : ℂ) ^ (α s - 1))
        =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1) :=
  exists_inverseLaplace_hasExpansion_of_re_pos hQ
    (fun s => hα0.trans_le (hα.monotone (Nat.zero_le s))) hexp hexp'

end Asymptotics
