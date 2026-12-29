/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Generalized
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Transforms

/-!
# Integrals of the generalized exponential integral

The integrals DLMF 8.19.23–8.19.27 of `E_p`, and their cases DLMF 6.14.1 and 6.14.4 for `E₁`. Each
formula over `(0, ∞)` comes with the integrability of its integrand, so that none of them rests on
the value `0` which Lean assigns to a divergent integral.

The Laplace–Mellin transform DLMF 8.19.25 is that of `Γ(1 − p, ·)`, since
`E_p(t) = t^{p−1} Γ(1 − p, t)`. DLMF states it without the condition `Re b > 0`, which is necessary
for `Re p > 1`: there `E_p(t) → 1/(p − 1) ≠ 0` as `t → 0+`, so that the integrand has size
`t^{Re b − 1}` near `0`.

The other formulas integrate a derivative. For `Re p > 0` and `Re a > −1`, from
`E_{p+1}′ = −E_p` and `E_{p+1}(0+) = 1/p`,

```text
a ∫₀^∞ e^{−at} E_{p+1}(t) dt + ∫₀^∞ e^{−at} E_p(t) dt = 1/p,
```

which gives `∫₀^∞ E_p(t) dt = 1/p` for `Re p > 0` at `a = 0`, and the Laplace transforms of
`E₁, E₂, …` one after the other. From `(p − 1) E_p(t) + t E_{p−1}(t) = e^{−t}`,

```text
(t E_p(t) E_q(t))′ = (p + q − 1) E_p(t) E_q(t) − e^{−t} (E_p(t) + E_q(t)),
```

which gives the integral of `E_p E_q`.

## Main results

* `TauCeti.integral_expIntegralE_sub_one_add_ofReal`: DLMF 8.19.23, `∫_z^∞ E_{p−1}(t) dt = E_p(z)`.
* `TauCeti.integral_cpow_mul_exp_neg_mul_mul_expIntegralE`: DLMF 8.19.25 for `Re a > −1`, with the
  principal branch of the Gauss function, and
  `TauCeti.integral_cpow_mul_exp_neg_mul_mul_expIntegralE_eq_ordinaryHypergeometric`, its form with
  Mathlib's Gauss series for `Re a > −1/2`.
* `TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE_iff`: for `Re p > 1` and
  `Re a > −1` the integral of DLMF 8.19.25 converges absolutely if and only if `Re b > 0`.
* `TauCeti.integral_exp_neg_mul_mul_expIntegralE_natCast_add_one`: DLMF 8.19.24, with the case
  `TauCeti.integral_exp_neg_mul_mul_expIntegralE_one` of `E₁` (DLMF 6.14.1), and
  `TauCeti.integral_expIntegralE` for the value `1/p` at `a = 0`, for `Re p > 0`.
* `TauCeti.integral_expIntegralE_mul_expIntegralE` and `TauCeti.integral_exp_neg_mul_expIntegralE`:
  DLMF 8.19.26 and 8.19.27.
* `TauCeti.integral_expIntegralE_one_sq`: DLMF 6.14.4, `∫₀^∞ E₁(t)² dt = 2 ln 2`.

## References

* NIST *Digital Library of Mathematical Functions*, §8.19(x), <https://dlmf.nist.gov/8.19>, and
  §6.14, <https://dlmf.nist.gov/6.14>.
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {a b p q z : ℂ}

/-! ### The integral along a horizontal ray -/

private theorem hasDerivAt_expIntegralE_add_ofReal (p : ℂ) {t : ℝ} (hz : z + t ∈ slitPlane) :
    HasDerivAt (fun t : ℝ ↦ expIntegralE p (z + t)) (-expIntegralE (p - 1) (z + t)) t :=
  ((hasDerivAt_expIntegralE p hz).comp_const_add z (t : ℂ)).comp_ofReal

/-- `E_p` is integrable along the horizontal ray from any point `z` of `slitPlane`. -/
theorem integrableOn_expIntegralE_add_ofReal (p : ℂ) (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ expIntegralE p (z + t)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ expIntegralE p (z + t)) (Ici 0) := fun t ht ↦
    (hasDerivAt_expIntegralE_add_ofReal p
      (add_ofReal_mem_slitPlane hz ht)).continuousAt.continuousWithinAt
  exact ((hcont.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (isBigO_expIntegralE_add_ofReal p z)
    ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 one_half_pos⟩).mono_set Ioi_subset_Ici_self

/-- **DLMF 8.19.23**: `∫_z^∞ E_{p−1}(t) dt = E_p(z)` for `z ∈ slitPlane` and every `p`, the integral
taken along the horizontal ray `z + t`, `t > 0`. -/
theorem integral_expIntegralE_sub_one_add_ofReal (p : ℂ) (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), expIntegralE (p - 1) (z + t) = expIntegralE p z := by
  have hlim : Tendsto (fun t : ℝ ↦ expIntegralE p (z + t)) atTop (𝓝 0) :=
    (isBigO_expIntegralE_add_ofReal p z).trans_tendsto <|
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht ↦ hasDerivAt_expIntegralE_add_ofReal p (add_ofReal_mem_slitPlane hz ht))
    (integrableOn_expIntegralE_add_ofReal (p - 1) hz).neg hlim
  rw [integral_neg, ofReal_zero, add_zero, zero_sub] at h
  exact neg_injective h

/-! ### The Laplace–Mellin transform -/

/-- For `t > 0`, `t^{b−1} e^{−at} E_p(t) = t^{(p+b−1)−1} e^{−at} Γ(1 − p, t)`. -/
private theorem cpow_mul_exp_neg_mul_mul_expIntegralE (a b p : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (b - 1) * cexp (-(a * t)) * expIntegralE p t =
      (t : ℂ) ^ (p + b - 1 - 1) * cexp (-(a * t)) * upperIncompleteGamma (1 - p) t := by
  rw [expIntegralE_def, show p + b - 1 - 1 = b - 1 + (p - 1) by ring,
    cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  ring

/-- `t ↦ t^{b−1} e^{−at} E_p(t)` is integrable on `(0, ∞)` for `Re a > −1`, `Re b > 0` and
`Re (p + b) > 1`. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE (ha : -1 < a.re) (hb : 0 < b.re)
    (hpb : 1 < (p + b).re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * cexp (-(a * t)) * expIntegralE p t) (Ioi 0) :=
  (integrableOn_congr_fun (fun _ ht ↦ cpow_mul_exp_neg_mul_mul_expIntegralE a b p ht)
    measurableSet_Ioi).2 <|
    integrableOn_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi ha
      (by rw [sub_re, one_re]; linarith) (by rwa [show p + b - 1 + (1 - p) = b by ring])

/-- **The Laplace–Mellin transform of `E_p`** on the half-plane `Re a > −1`: for `Re a > −1`,
`Re b > 0` and `Re (p + b) > 1`,
`∫₀^∞ t^{b−1} e^{−at} E_p(t) dt = Γ(b) (1 + a)^{−b} / (p + b − 1) F(1, b; p + b; a/(1 + a))`,
where `F` is the principal branch `Complex.gaussHypergeometric` on the cut plane. For
`Re a > −1/2` it is the sum of the Gauss series
(`TauCeti.integral_cpow_mul_exp_neg_mul_mul_expIntegralE_eq_ordinaryHypergeometric`). -/
theorem integral_cpow_mul_exp_neg_mul_mul_expIntegralE (ha : -1 < a.re) (hb : 0 < b.re)
    (hpb : 1 < (p + b).re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * cexp (-(a * t)) * expIntegralE p t =
      Gamma b * (1 + a) ^ (-b) / (p + b - 1) *
        gaussHypergeometric 1 b (p + b) (a / (1 + a)) := by
  have hab : p + b - 1 + (1 - p) = b := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi
      fun _ ht ↦ cpow_mul_exp_neg_mul_mul_expIntegralE a b p ht,
    integral_cpow_mul_exp_neg_mul_mul_upperIncompleteGamma_Ioi ha
      (by rw [sub_re, one_re]; linarith) (by rwa [hab]), hab, add_sub_cancel, cpow_neg,
    mul_comm (p + b - 1), ← div_div, ← div_eq_mul_inv]

/-- **DLMF 8.19.25**: for `Re a > −1/2`, `Re b > 0` and `Re (p + b) > 1`,
`∫₀^∞ t^{b−1} e^{−at} E_p(t) dt = Γ(b) (1 + a)^{−b} / (p + b − 1) F(1, b; p + b; a/(1 + a))`.
Here `a/(1 + a)` lies in the open unit disk, which is equivalent to `Re a > −1/2`. The condition
`Re b > 0` is missing in DLMF; it is necessary for `Re p > 1`, by
`TauCeti.integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE_iff`. -/
theorem integral_cpow_mul_exp_neg_mul_mul_expIntegralE_eq_ordinaryHypergeometric
    (ha : -(1 / 2) < a.re) (hb : 0 < b.re) (hpb : 1 < (p + b).re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * cexp (-(a * t)) * expIntegralE p t =
      Gamma b * (1 + a) ^ (-b) / (p + b - 1) * ₂F₁ 1 b (p + b) (a / (1 + a)) := by
  have hz : ‖a / (1 + a)‖ < 1 := by
    simpa only [show -a - 1 = -(1 + a) by ring, neg_div_neg_eq] using
      norm_div_sub_one_lt_one_of_re_lt_half (z := -a) (by rw [neg_re]; linarith)
  rw [integral_cpow_mul_exp_neg_mul_mul_expIntegralE (by linarith) hb hpb,
    gaussHypergeometric_eq_ordinaryHypergeometric _ _ (ne_neg_natCast_of_re_pos (by linarith)) hz]

/-- `E_p(t) → 1/(p − 1)` as `t → 0+`, for `Re p > 1`. -/
private theorem tendsto_expIntegralE_ofReal_nhdsGT_zero (hp : 1 < p.re) :
    Tendsto (fun t : ℝ ↦ expIntegralE p t) (𝓝[>] 0) (𝓝 (p - 1)⁻¹) := by
  refine (tendsto_expIntegralE_zero hp).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ofReal_mem_slitPlane.2 ht

/-- For `Re p > 1` and `Re a > −1`, the integral `∫₀^∞ t^{b−1} e^{−at} E_p(t) dt` of DLMF 8.19.25
converges absolutely if and only if `Re b > 0`. In particular it diverges at `p = 3`, `b = −1/2`,
`a = 0`, although these satisfy the conditions `Re a > −1/2` and `Re (p + b) > 1` stated in DLMF. -/
theorem integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE_iff (hp : 1 < p.re) (ha : -1 < a.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * cexp (-(a * t)) * expIntegralE p t) (Ioi 0) ↔
      0 < b.re := by
  refine ⟨fun h ↦ ?_, fun hb ↦ integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE ha hb
    (by rw [add_re]; linarith)⟩
  -- near `0` the factor `e^{−at} E_p(t)` is bounded below by `r = ‖(p − 1)⁻¹‖/2 > 0`
  have hp1 : (p - 1)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (by rintro rfl; simp at hp))
  set r : ℝ := ‖(p - 1)⁻¹‖ / 2
  have hr : 0 < r := half_pos (norm_pos_iff.2 hp1)
  have hlim : Tendsto (fun t : ℝ ↦ cexp (-(a * t)) * expIntegralE p t) (𝓝[>] 0)
      (𝓝 (p - 1)⁻¹) := by
    have he : Tendsto (fun t : ℝ ↦ cexp (-(a * t))) (𝓝[>] 0) (𝓝 1) :=
      (Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using he.mul (tendsto_expIntegralE_ofReal_nhdsGT_zero hp)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hp1)))
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (b - 1)) (Ioo 0 δ) := by
    refine ((h.mono_set Ioo_subset_Ioi_self).norm.const_mul r⁻¹).mono'
      (measurable_ofReal.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' : r < ‖cexp (-(a * t)) * expIntegralE p t‖ := hsub ht
    rw [mul_assoc, norm_mul _ (cexp _ * _), mul_left_comm]
    exact le_mul_of_one_le_right (norm_nonneg _) (by
      rw [← div_eq_inv_mul, one_le_div hr]; exact ht'.le)
  simpa using (intervalIntegral.integrableOn_Ioo_cpow_iff hδ).1 hint

/-! ### The Laplace transform -/

/-- `t ↦ e^{−at} E_p(t)` is integrable on `(0, ∞)` for `Re p > 0` and `Re a > −1`. -/
theorem integrableOn_exp_neg_mul_mul_expIntegralE (hp : 0 < p.re) (ha : -1 < a.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(a * t)) * expIntegralE p t) (Ioi 0) := by
  simpa using integrableOn_cpow_mul_exp_neg_mul_mul_expIntegralE (b := 1) ha (by simp)
    (by rw [add_re, one_re]; linarith)

/-- `E_p` is integrable on `(0, ∞)` for `Re p > 0`. -/
theorem integrableOn_expIntegralE (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ ↦ expIntegralE p t) (Ioi 0) := by
  simpa using integrableOn_exp_neg_mul_mul_expIntegralE (a := 0) hp (by simp)

private theorem hasDerivAt_expIntegralE_ofReal (p : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ expIntegralE p t) (-expIntegralE (p - 1) t) t :=
  (hasDerivAt_expIntegralE p (ofReal_mem_slitPlane.2 ht)).comp_ofReal

/-- **The recurrence of the Laplace transforms of `E_p`**: for `Re p > 0` and `Re a > −1`,
`a ∫₀^∞ e^{−at} E_{p+1}(t) dt + ∫₀^∞ e^{−at} E_p(t) dt = 1/p`. -/
theorem mul_integral_exp_neg_mul_mul_expIntegralE_add_one (hp : 0 < p.re) (ha : -1 < a.re) :
    a * (∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE (p + 1) t) +
      ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE p t = p⁻¹ := by
  have hint := integrableOn_exp_neg_mul_mul_expIntegralE hp ha
  have hint' := integrableOn_exp_neg_mul_mul_expIntegralE (p := p + 1)
    (by rw [add_re, one_re]; linarith) ha
  -- extend `E_{p+1}` to `0` by its limit `1/p` there
  set f : ℝ → ℂ := Function.update (fun t : ℝ ↦ expIntegralE (p + 1) t) 0 p⁻¹
  have hf0 : ContinuousWithinAt f (Ici 0) 0 := by
    rw [continuousWithinAt_update_same, Ici_sdiff_left]
    simpa using tendsto_expIntegralE_ofReal_nhdsGT_zero (p := p + 1)
      (by rw [add_re, one_re]; linarith)
  have hfE : EqOn f (fun t : ℝ ↦ expIntegralE (p + 1) t) (Ioi 0) := fun t ht ↦
    Function.update_of_ne (ne_of_gt ht) _ _
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt f (-expIntegralE p t) t := by
    have hE := hasDerivAt_expIntegralE_ofReal (p + 1) ht
    rw [add_sub_cancel_right] at hE
    exact hE.congr_of_eventuallyEq (hfE.eventuallyEq_of_mem (Ioi_mem_nhds ht))
  have h := (hasLaplace_deriv (s := a) hf0 hderiv
    ((hasLaplace_congr_Ioi hfE).2 (.intro (by simpa [IntegrableOn] using hint') rfl))
    (by simpa [IntegrableOn] using hint)).integral_eq
  simp only [f, Function.update_self, neg_mul, smul_eq_mul, mul_neg, integral_neg] at h
  linear_combination -h

/-- `∫₀^∞ E_p(t) dt = 1/p` for `Re p > 0`. For `p = 1, 2, …` this is the limiting case `a = 0` of
DLMF 8.19.24, and for `p = 1` that of DLMF 6.14.1. -/
theorem integral_expIntegralE (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), expIntegralE p t = p⁻¹ := by
  simpa using mul_integral_exp_neg_mul_mul_expIntegralE_add_one (a := 0) hp (by simp)

/-- The Laplace transform of `E_p` tends to `1/p` as `a → 0`, for `Re p > 0`. -/
theorem tendsto_integral_exp_neg_mul_mul_expIntegralE_nhds_zero (hp : 0 < p.re) :
    Tendsto (fun a : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE p t) (𝓝 0)
      (𝓝 p⁻¹) := by
  have hd : DifferentiableOn ℂ
      (fun a : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE p t) {a | -1 < a.re} :=
    differentiableOn_of_hasLaplace_re_gt (f := fun t : ℝ ↦ expIntegralE p t) fun a ha ↦
      .intro (by simpa [IntegrableOn] using integrableOn_exp_neg_mul_mul_expIntegralE hp ha)
        (by simp)
  have h0 : {a : ℂ | -1 < a.re} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  simpa [integral_expIntegralE hp] using (hd.differentiableAt h0).continuousAt.tendsto

/-- **DLMF 6.14.1**: `∫₀^∞ e^{−at} E₁(t) dt = ln(1 + a)/a` for `Re a > −1` and `a ≠ 0`, with the
principal logarithm. At `a = 0` the integral is `1`, by `TauCeti.integral_expIntegralE`. -/
theorem integral_exp_neg_mul_mul_expIntegralE_one (ha : -1 < a.re) (ha0 : a ≠ 0) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE 1 t = log (1 + a) / a := by
  simpa only [expIntegralE_one_left] using
    integral_exp_neg_mul_mul_upperIncompleteGamma_zero_Ioi ha ha0

/-- **DLMF 8.19.24**: for `n = 0, 1, 2, …`, `Re a > −1` and `a ≠ 0`,
`∫₀^∞ e^{−at} E_{n+1}(t) dt = (−1)ⁿ a^{−(n+1)} (ln(1 + a) + ∑_{k=1}^n (−1)^k a^k/k)`, with the
principal logarithm. At `a = 0` the integral is `1/(n + 1)`, by `TauCeti.integral_expIntegralE`. -/
theorem integral_exp_neg_mul_mul_expIntegralE_natCast_add_one (n : ℕ) (ha : -1 < a.re)
    (ha0 : a ≠ 0) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * expIntegralE (n + 1) t =
      (-1) ^ n / a ^ (n + 1) *
        (log (1 + a) + ∑ k ∈ Finset.range n, (-1) ^ (k + 1) * a ^ (k + 1) / (k + 1)) := by
  induction n with
  | zero => simpa [div_eq_inv_mul] using integral_exp_neg_mul_mul_expIntegralE_one ha ha0
  | succ n ih =>
    have h := mul_integral_exp_neg_mul_mul_expIntegralE_add_one (p := n + 1) (a := a)
      (by norm_cast; positivity) ha
    have hn : (n : ℂ) + 1 ≠ 0 := n.cast_add_one_ne_zero
    refine mul_left_cancel₀ ha0 ?_
    push_cast
    rw [eq_sub_of_add_eq h, ih, Finset.sum_range_succ, pow_succ (-1 : ℂ) n]
    rcases neg_one_pow_eq_or ℂ n with hs | hs <;> rw [hs] <;> field_simp <;> ring

/-! ### The integral of a product -/

/-- For `Re p > 0`, `Re q > 0` and `Re (p + q) > 1` there are `C` and `c < 1` with
`‖E_p(t) E_q(t)‖ ≤ C t^{−c} e^{−t}` for `t > 0`. -/
private theorem exists_norm_expIntegralE_mul_expIntegralE_le (hp : 0 < p.re) (hq : 0 < q.re)
    (hpq : 1 < (p + q).re) :
    ∃ C c : ℝ, c < 1 ∧ ∀ t : ℝ, 0 < t →
      ‖expIntegralE p t * expIntegralE q t‖ ≤ C * (t ^ (-c) * Real.exp (-t)) := by
  rw [add_re] at hpq
  -- exponents `c > 1 − Re p` and `d > 1 − Re q` with `c + d < 1`
  obtain ⟨c, hc, hcd⟩ := exists_between
    (show max 0 (1 - p.re) < 1 - max 0 (1 - q.re) by grind)
  obtain ⟨d, hd, hdc⟩ := exists_between (lt_sub_comm.1 hcd)
  rw [max_lt_iff] at hc hd
  obtain ⟨C, hC0, hC⟩ := exists_norm_expIntegralE_le hc.1.le hc.2
  obtain ⟨D, -, hD⟩ := exists_norm_expIntegralE_le hd.1.le hd.2
  refine ⟨C * D, c + d, by linarith, fun t ht ↦ ?_⟩
  have h1 := hC t (by simpa using ht)
  have h2 := hD t (by simpa using ht)
  rw [ofReal_re] at h1 h2
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [neg_add, Real.rpow_add ht, show -t = -(t / 2) + -(t / 2) by ring, Real.exp_add]
  ring

/-- `E_p E_q` is integrable on `(0, ∞)` for `Re p > 0`, `Re q > 0` and `Re (p + q) > 1`. -/
theorem integrableOn_expIntegralE_mul_expIntegralE (hp : 0 < p.re) (hq : 0 < q.re)
    (hpq : 1 < (p + q).re) :
    IntegrableOn (fun t : ℝ ↦ expIntegralE p t * expIntegralE q t) (Ioi 0) := by
  obtain ⟨C, c, hc, h⟩ := exists_norm_expIntegralE_mul_expIntegralE_le hp hq hpq
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-c) * Real.exp (-t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := -c) (p := 1) (b := 1)
      (by linarith) one_pos one_pos
  refine (hdom.const_mul C).mono' ((integrableOn_expIntegralE hp).aestronglyMeasurable.mul
    (integrableOn_expIntegralE hq).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using h t ht

/-- `t E_p(t) E_q(t)` tends to `0` as `t → 0+` and as `t → +∞`, for `Re p > 0`, `Re q > 0` and
`Re (p + q) > 1`. -/
private theorem tendsto_mul_expIntegralE_mul_expIntegralE (hp : 0 < p.re) (hq : 0 < q.re)
    (hpq : 1 < (p + q).re) :
    Tendsto (fun t : ℝ ↦ t * expIntegralE p t * expIntegralE q t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t * expIntegralE p t * expIntegralE q t) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, h⟩ := exists_norm_expIntegralE_mul_expIntegralE_le hp hq hpq
  have hc1 : 0 < 1 - c := sub_pos.2 hc
  have hbd (t : ℝ) (ht : 0 < t) :
      ‖t * expIntegralE p t * expIntegralE q t‖ ≤ C * (t ^ (1 - c) * Real.exp (-1 * t)) := by
    rw [mul_assoc, norm_mul, norm_real, Real.norm_of_nonneg ht.le, sub_eq_add_neg,
      Real.rpow_add ht, Real.rpow_one, neg_one_mul]
    exact (mul_le_mul_of_nonneg_left (h t ht) ht.le).trans_eq (by ring)
  constructor
  · refine squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with t ht using hbd t ht) ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ C * (t ^ (1 - c) * Real.exp (-1 * t))) 0 :=
      ((Real.continuousAt_rpow_const 0 (1 - c) (Or.inr hc1.le)).mul (by fun_prop)).const_mul C
    simpa [Real.zero_rpow hc1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · refine squeeze_zero_norm'
      (by filter_upwards [eventually_gt_atTop 0] with t ht using hbd t ht) ?_
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 - c) 1 one_pos).const_mul C

/-- **DLMF 8.19.26**: for `Re p > 0`, `Re q > 0` and `Re (p + q) > 1`,
`∫₀^∞ E_p(t) E_q(t) dt = (L(p) + L(q)) / (p + q − 1)` with `L(p) = ∫₀^∞ e^{−t} E_p(t) dt`. The
values of `L` in terms of the Gauss function are `TauCeti.integral_exp_neg_mul_expIntegralE`. -/
theorem integral_expIntegralE_mul_expIntegralE (hp : 0 < p.re) (hq : 0 < q.re)
    (hpq : 1 < (p + q).re) :
    ∫ t in Ioi (0 : ℝ), expIntegralE p t * expIntegralE q t =
      ((∫ t in Ioi (0 : ℝ), cexp (-t) * expIntegralE p t) +
        ∫ t in Ioi (0 : ℝ), cexp (-t) * expIntegralE q t) / (p + q - 1) := by
  have hpq1 : p + q - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hpq
  have hint := integrableOn_expIntegralE_mul_expIntegralE hp hq hpq
  have hlim := tendsto_mul_expIntegralE_mul_expIntegralE hp hq hpq
  have hL {r : ℂ} (hr : 0 < r.re) :
      IntegrableOn (fun t : ℝ ↦ cexp (-t) * expIntegralE r t) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_mul_expIntegralE (a := 1) hr (by simp)
  -- `r ↦ (r − 1) E_r(t) + t E_{r−1}(t) = e^{−t}` rewrites the derivative of `t E_p(t) E_q(t)`
  have hrec (r : ℂ) {t : ℝ} (ht : 0 < t) :
      (r - 1) * expIntegralE r t + t * expIntegralE (r - 1) t = cexp (-t) := by
    simpa using expIntegralE_add_one (r - 1) (ofReal_mem_slitPlane.2 ht)
  have hu (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t : ℝ ↦ t * expIntegralE p t) (p * expIntegralE p t - cexp (-t)) t := by
    refine (((hasDerivAt_id (t : ℂ)).comp_ofReal).mul
      (hasDerivAt_expIntegralE_ofReal p ht)).congr_deriv ?_
    simp only [id]
    linear_combination -hrec p ht
  have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      (p * expIntegralE p t - cexp (-t)) * expIntegralE q t +
          t * expIntegralE p t * -expIntegralE (q - 1) t =
        (p + q - 1) * (expIntegralE p t * expIntegralE q t) -
          (cexp (-t) * expIntegralE p t + cexp (-t) * expIntegralE q t) := by
    linear_combination -expIntegralE p t * hrec q ht
  have h := integral_Ioi_deriv_mul_eq_sub hu (fun t ht ↦ hasDerivAt_expIntegralE_ofReal q ht)
    ((integrableOn_congr_fun heq measurableSet_Ioi).2
      (IntegrableOn.fun_sub (hint.const_mul _) ((hL hp).fun_add (hL hq))))
    hlim.1 hlim.2
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_sub (hint.const_mul _) ((hL hp).fun_add (hL hq)), integral_const_mul,
    integral_add (hL hp) (hL hq)] at h
  rw [eq_div_iff hpq1]
  linear_combination h

/-- **DLMF 8.19.27**: `∫₀^∞ e^{−t} E_p(t) dt = (2p)⁻¹ F(1, 1; 1 + p; 1/2)` for `Re p > 0`. This is
the function `L(p)` of DLMF 8.19.26, `TauCeti.integral_expIntegralE_mul_expIntegralE`. -/
theorem integral_exp_neg_mul_expIntegralE (hp : 0 < p.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-t) * expIntegralE p t = (2 * p)⁻¹ * ₂F₁ 1 1 (1 + p) (1 / 2 : ℂ) := by
  have h := integral_cpow_mul_exp_neg_mul_mul_expIntegralE_eq_ordinaryHypergeometric (a := 1)
    (b := 1) (p := p) (by norm_num) (by simp) (by rw [add_re, one_re]; linarith)
  norm_num [cpow_neg_one] at h
  rw [h, add_comm p 1]
  ring

/-- `E₁²` is integrable on `(0, ∞)`. -/
theorem integrableOn_expIntegralE_one_sq :
    IntegrableOn (fun t : ℝ ↦ expIntegralE 1 t ^ 2) (Ioi 0) := by
  simpa only [sq] using
    integrableOn_expIntegralE_mul_expIntegralE (p := 1) (q := 1) (by simp) (by simp) (by simp)

/-- **DLMF 6.14.4**: `∫₀^∞ E₁(t)² dt = 2 ln 2`. -/
theorem integral_expIntegralE_one_sq :
    ∫ t in Ioi (0 : ℝ), expIntegralE 1 t ^ 2 = 2 * Real.log 2 := by
  have hL : ∫ t in Ioi (0 : ℝ), cexp (-t) * expIntegralE 1 t = Real.log 2 := by
    have h := integral_exp_neg_mul_mul_expIntegralE_one (a := 1) (by simp) one_ne_zero
    simp only [one_mul, div_one, one_add_one_eq_two] at h
    rw [h, ofReal_log zero_le_two, ofReal_ofNat]
  simp only [sq]
  rw [integral_expIntegralE_mul_expIntegralE (by simp) (by simp) (by simp), hL]
  ring

end TauCeti
