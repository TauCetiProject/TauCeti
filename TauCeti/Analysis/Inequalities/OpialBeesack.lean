/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.Order.IntermediateValue

/-!
# Beesack's weighted Opial inequality

Let `f` be absolutely continuous on `[a, b]` with `f a = 0`, and let `p` be a weight that is
positive almost everywhere on `(a, b]`. **Beesack's inequality** is

`∫ₐᵇ |f f'| ≤ (1 / 2) (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²)`.

The integrals are lower Lebesgue integrals over `(a, b]`, so no integrability hypothesis on `1 / p`
or on `p f'²` is needed; for `b ≤ a` both sides vanish. For `p = 1` on `[0, a]` it is Opial's
inequality with one endpoint (`AbsolutelyContinuousOnInterval.opial_half`).

If moreover `1 / p` is integrable on `[a, b]`, equality holds exactly when
`f x = c ∫ₐˣ 1 / p` on `[a, b]` for some real `c`.

## Main results

* `AbsolutelyContinuousOnInterval.lintegral_enorm_mul_deriv_le`: Mallows' bound
  `∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`.
* `AbsolutelyContinuousOnInterval.opial_beesack`: Beesack's inequality.
* `AbsolutelyContinuousOnInterval.opial_beesack_eq_iff`: its equality case.

## Proof route

Mallows' proof, as for `opial_half`. With `H x = ∫ₐˣ |f'|`, `|f| ≤ H` on `[a, b]`, so
`∫ₐᵇ |f f'| ≤ ∫ₐᵇ H |f'| = H(b)² / 2`, and `H(b)² ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²)` by the
Cauchy–Schwarz inequality for `|f'| = p^(-1/2) (p^(1/2) |f'|)`
(`MeasureTheory.sq_lintegral_le`).

For the equality case, write `L = ∫ₐᵇ 1 / p`, `P x = ∫ₐˣ 1 / p` and `k = H(b) / L`. Equality in
the Cauchy–Schwarz step gives `∫ₐᵇ (p |f'| - k)² / p = ∫ₐᵇ p f'² - H(b)² / L = 0`, so `p |f'| = k`
almost everywhere and `H = k P`. If `k = 0`, then `f = 0`. Otherwise `|f'| = k / p` does not
vanish, so equality in the first step gives `|f| = H = k P` almost everywhere, hence everywhere on
`[a, b]` by continuity, and `f = ± k P` since `|f|` is monotone. Conversely `f = c P` has
`f' = c / p` almost everywhere (`IntervalIntegrable.ae_hasDerivAt_integral`), and both sides are
`c² L² / 2`.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren 165, Springer, Berlin, 1970, §2.23.2,
  Theorem 3, p. 155; Mallows' proof, p. 155.
* P. R. Beesack, *On an integral inequality of Z. Opial*, Trans. Amer. Math. Soc. 104 (1962),
  470–475.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace AbsolutelyContinuousOnInterval

variable {f p : ℝ → ℝ} {a b : ℝ}

/- Mallows' majorant: `|f x| ≤ ∫ₐˣ |f'|` on `[a, b]` for `f` absolutely continuous on `[a, b]`
with `f a = 0`. -/
private theorem abs_le_integral_abs_deriv_of_eq_zero (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) : |f x| ≤ ∫ t in a..x, |deriv f t| := by
  have h := (hf.mono (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le (hx.1.trans hx.2)]; exact hx))).norm_sub_le_integral_norm_deriv_sub
      (γ := fun _ ↦ 0) (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      hfa ⟨hx.1, le_rfl⟩
  simpa only [Real.norm_eq_abs, deriv_const', sub_zero] using h

/- The first step of Mallows' proof, pointwise: `|f f'| ≤ H |f'|` on `[a, b]`. -/
private theorem enorm_mul_deriv_le_of_eq_zero (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x * deriv f x‖ₑ ≤ ENNReal.ofReal ((∫ t in a..x, |deriv f t|) * |deriv f x|) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (abs_le_integral_abs_deriv_of_eq_zero hf hfa hx) (abs_nonneg _))

/- The second step of Mallows' proof: `∫ₐᵇ H |f'| = H(b)² / 2`. -/
private theorem lintegral_ofReal_integral_mul_abs_deriv_eq (hab : a ≤ b)
    (hf : IntervalIntegrable (deriv f) volume a b) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal ((∫ t in a..x, |deriv f t|) * |deriv f x|) =
      ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) := by
  have hint : IntervalIntegrable (fun t ↦ |deriv f t|) volume a b := hf.abs
  have hHH : ∫ x in a..b, (∫ t in a..x, |deriv f t|) * |deriv f x| =
      (∫ t in a..b, |deriv f t|) ^ 2 / 2 := by
    have h := hint.integral_mul_pow_integral 1
    norm_num only [pow_one] at h
    simp_rw [mul_comm _ |deriv f _|, h]
  have hHi : IntervalIntegrable (fun x ↦ (∫ t in a..x, |deriv f t|) * |deriv f x|) volume a b :=
    hint.continuousOn_mul (hint.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  rw [← hHH, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hHi)]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_
  exact mul_nonneg (intervalIntegral.integral_nonneg hx.1.le fun t _ ↦ abs_nonneg _)
    (abs_nonneg _)

/-- **Mallows' bound.** If `f` is absolutely continuous on `[a, b]` and `f a = 0`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`, the left side being a lower integral over `(a, b]`. -/
theorem lintegral_enorm_mul_deriv_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤
      ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  exact (setLIntegral_mono' measurableSet_Ioc fun _ hx ↦
    enorm_mul_deriv_le_of_eq_zero hf hfa (Ioc_subset_Icc_self hx)).trans_eq
      (lintegral_ofReal_integral_mul_abs_deriv_eq hab hf.intervalIntegrable_deriv)

/- The weighted Cauchy–Schwarz step: `(∫ₐᵇ |f'|)² / 2 ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²) / 2`. -/
private theorem ofReal_sq_integral_abs_deriv_div_two_le (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) ≤
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  gcongr
  have hH : ENNReal.ofReal (∫ t in a..b, |deriv f t|) = ∫⁻ x in Ioc a b, ‖deriv f x‖ₑ := by
    rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf.intervalIntegrable_deriv.abs)
      (Eventually.of_forall fun x ↦ abs_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs]
  rw [ENNReal.ofReal_pow (intervalIntegral.integral_nonneg hab fun t _ ↦ abs_nonneg _), hH]
  refine sq_lintegral_le hpm.inv.ennreal_ofReal
    (hpm.ennreal_ofReal.mul (by fun_prop)) (hp.mono fun x hx ↦ ?_)
  -- `‖f'‖² = (1 / p) (p ‖f'‖²)` where `p > 0`.
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le), inv_mul_cancel₀ hx.ne',
    ENNReal.ofReal_one, one_mul]

/-- **Beesack's weighted Opial inequality.** If `f` is absolutely continuous on `[a, b]` with
`f a = 0`, and `p` is almost everywhere measurable and almost everywhere positive on `(a, b]`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²) / 2`, the integrals being lower integrals over `(a, b]`. -/
theorem opial_beesack (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  exact (lintegral_enorm_mul_deriv_le hf hfa).trans
    (ofReal_sq_integral_abs_deriv_div_two_le hab hf hp hpm)

/- Under the hypotheses of the equality case, `∫ₐᵇ 1 / p` is the lower integral of `1 / p` and is
positive. -/
private theorem lintegral_ofReal_inv_eq_and_pos (hab : a < b)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹ = ENNReal.ofReal (∫ t in a..b, (p t)⁻¹) ∧
      0 < ∫ t in a..b, (p t)⁻¹ := by
  have hpi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hpi
  have h0 : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x ↦ (p x)⁻¹ := hp.mono fun x hx ↦ (inv_pos.2 hx).le
  rw [intervalIntegral.integral_of_le hab.le, ofReal_integral_eq_lintegral_ofReal hpi' h0,
    setIntegral_pos_iff_support_of_nonneg_ae h0 hpi']
  refine ⟨rfl, (measure_mono_ae ?_).trans_lt'
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab))⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hp] with x hx hxI
  exact ⟨(inv_pos.2 (hx hxI)).ne', hxI⟩

/- Equality in the weighted Cauchy–Schwarz step makes `∫ₐᵇ p f'²` finite, with real value `B`,
and `(∫ₐᵇ |f'|)² = (∫ₐᵇ 1 / p) B`. -/
private theorem integrableOn_mul_sq_deriv_and_sq_eq_of_eq (hab : a < b)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b)
    (heq : ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2) :
    IntegrableOn (fun x ↦ p x * deriv f x ^ 2) (Ioc a b) ∧
      (∫ t in a..b, |deriv f t|) ^ 2 =
        (∫ t in a..b, (p t)⁻¹) * ∫ x in Ioc a b, p x * deriv f x ^ 2 := by
  obtain ⟨hL, hLpos⟩ := lintegral_ofReal_inv_eq_and_pos hab hp hpi
  have hg : AEMeasurable (fun x ↦ ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2)
      (volume.restrict (Ioc a b)) := by
    have hpm : AEMeasurable p (volume.restrict (Ioc a b)) := by
      simpa only [Pi.inv_def, inv_inv] using
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hpi).aemeasurable.inv
    exact hpm.ennreal_ofReal.mul (by fun_prop)
  have hBfin : ∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2 ≠ ⊤ := fun htop ↦
    ENNReal.ofReal_ne_top <| by
      rwa [htop, hL, ENNReal.mul_top (ENNReal.ofReal_pos.2 hLpos).ne',
        ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at heq
  have htoReal : ∀ᵐ x ∂volume.restrict (Ioc a b),
      (ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2).toReal = p x * deriv f x ^ 2 :=
    hp.mono fun x hx ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le, ENNReal.toReal_pow, toReal_eNorm,
        Real.norm_eq_abs, sq_abs]
  refine ⟨(integrable_toReal_of_lintegral_ne_top hg hBfin).congr htoReal, ?_⟩
  have h := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_div, ENNReal.toReal_mul, hL,
    ENNReal.toReal_ofReal hLpos.le, ← integral_toReal hg (ae_of_all _ fun x ↦ by finiteness),
    integral_congr_ae htoReal, ENNReal.toReal_ofNat] at h
  linarith

/- Equality in the weighted Cauchy–Schwarz step: `p |f'|` is almost everywhere equal to the
constant `(∫ₐᵇ |f'|) / (∫ₐᵇ 1 / p)` on `(a, b]`. -/
private theorem ae_mul_abs_deriv_eq_of_eq (hab : a < b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b)
    (heq : ENNReal.ofReal ((∫ t in a..b, |deriv f t|) ^ 2 / 2) =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2) :
    ∀ᵐ x ∂volume.restrict (Ioc a b),
      p x * |deriv f x| = (∫ t in a..b, |deriv f t|) / ∫ t in a..b, (p t)⁻¹ := by
  have hLpos := (lintegral_ofReal_inv_eq_and_pos hab hp hpi).2
  obtain ⟨hBi, hHLB⟩ := integrableOn_mul_sq_deriv_and_sq_eq_of_eq hab hp hpi heq
  set H := ∫ t in a..b, |deriv f t|
  set L := ∫ t in a..b, (p t)⁻¹
  have hpi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hpi
  have hfi : IntegrableOn (fun x ↦ |deriv f x|) (Ioc a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hf.intervalIntegrable_deriv).abs
  -- `∫ₐᵇ (p |f'| - k)² / p = B - 2 k H + k² L = 0` for `k = H / L`.
  have hexp : (fun x ↦ (p x * |deriv f x| - H / L) ^ 2 / p x) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ p x * deriv f x ^ 2 - 2 * (H / L) * |deriv f x| + (H / L) ^ 2 * (p x)⁻¹ :=
    hp.mono fun x hx ↦ by
      have := hx.ne'
      have := hLpos.ne'
      dsimp only
      rw [← sq_abs (deriv f x)]
      field_simp
      ring
  have hint₁ : IntegrableOn (fun x ↦ p x * deriv f x ^ 2 - 2 * (H / L) * |deriv f x|) (Ioc a b) :=
    hBi.sub (hfi.const_mul _)
  have hint : IntegrableOn
      (fun x ↦ p x * deriv f x ^ 2 - 2 * (H / L) * |deriv f x| + (H / L) ^ 2 * (p x)⁻¹)
      (Ioc a b) := hint₁.add (hpi'.const_mul _)
  have hzero : ∫ x in Ioc a b, (p x * |deriv f x| - H / L) ^ 2 / p x = 0 := by
    rw [integral_congr_ae hexp, integral_add hint₁ (hpi'.const_mul _),
      integral_sub hBi (hfi.const_mul _), integral_const_mul, integral_const_mul,
      ← intervalIntegral.integral_of_le hab.le (f := fun x ↦ |deriv f x|),
      ← intervalIntegral.integral_of_le hab.le (f := fun x ↦ (p x)⁻¹)]
    have e₁ : (H / L) ^ 2 * L = H / L * H := by
      rw [sq, mul_assoc, div_mul_cancel₀ H hLpos.ne', mul_comm]
    have e₂ : H / L * H = ∫ x in Ioc a b, p x * deriv f x ^ 2 := by
      rw [div_mul_eq_mul_div, ← sq, hHLB, mul_div_cancel_left₀ _ hLpos.ne']
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (hp.mono fun x hx ↦ div_nonneg (sq_nonneg _) hx.le) (hint.congr hexp.symm)).1 hzero
  filter_upwards [hae, hp] with x hx hpx
  rw [Pi.zero_apply, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero] at hx
  exact hx.resolve_right hpx.ne'

/- If `p |f'| = k` almost everywhere on `(a, b]`, then `∫ₐˣ |f'| = k ∫ₐˣ 1 / p` on `[a, b]`. -/
private theorem integral_abs_deriv_eq_mul {k : ℝ} (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hu : ∀ᵐ x ∂volume.restrict (Ioc a b), p x * |deriv f x| = k) {x : ℝ} (hx : x ∈ Icc a b) :
    ∫ t in a..x, |deriv f t| = k * ∫ t in a..x, (p t)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 (hp.and hu)] with t ht htx
  rw [uIoc_of_le hx.1] at htx
  obtain ⟨hpt, hkt⟩ := ht ⟨htx.1, htx.2.trans hx.2⟩
  rw [← hkt, mul_comm (p t), mul_assoc, mul_inv_cancel₀ hpt.ne', mul_one]

/- `x ↦ ∫ₐˣ 1 / p` is continuous and monotone on `[a, b]`. -/
private theorem continuousOn_and_monotoneOn_integral_inv
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b) :
    ContinuousOn (fun x ↦ ∫ t in a..x, (p t)⁻¹) (Icc a b) ∧
      MonotoneOn (fun x ↦ ∫ t in a..x, (p t)⁻¹) (Icc a b) := by
  refine ⟨(hpi.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn.mono
    Icc_subset_uIcc, fun x hx y hy hxy ↦ ?_⟩
  have hsub (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      IntervalIntegrable (fun t ↦ (p t)⁻¹) volume u v :=
    hpi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hsub a x (left_mem_Icc.2 (hx.1.trans
    hx.2)) hx) (hsub x y hx hy), le_add_iff_nonneg_right]
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun t ↦ (p t)⁻¹ := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hp, Measure.ae_ne volume a]
      with t ht hta hti
    exact (inv_pos.2 (ht ⟨lt_of_le_of_ne hti.1 (Ne.symm hta), hti.2⟩)).le
  exact intervalIntegral.integral_nonneg_of_ae_restrict hxy
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hy.2) hnn)

/- Equality in `opial_beesack` forces `|f x| = k ∫ₐˣ 1 / p` on `[a, b]` for some `k ≥ 0`: equality
in the Cauchy–Schwarz step makes `p |f'|` a.e. equal to `k`, and equality in the first step then
gives `|f| = ∫ₐˣ |f'| = k ∫ₐˣ 1 / p` a.e., hence everywhere by continuity. -/
private theorem exists_abs_eq_mul_of_opial_beesack_eq (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b)
    (heq : ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2) :
    ∃ k, 0 ≤ k ∧ ∀ x ∈ Icc a b, |f x| = k * ∫ t in a..x, (p t)⁻¹ := by
  rcases le_or_gt b a with hab | hab
  · exact ⟨0, le_rfl, fun x hx ↦ by
      rw [le_antisymm (hx.2.trans hab) hx.1, hfa, abs_zero, zero_mul]⟩
  have hpm : AEMeasurable p (volume.restrict (Ioc a b)) := by
    simpa only [Pi.inv_def, inv_inv] using
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hpi).aemeasurable.inv
  have hLM := lintegral_enorm_mul_deriv_le hf hfa
  have hMR := le_antisymm (ofReal_sq_integral_abs_deriv_div_two_le hab.le hf hp hpm) (heq ▸ hLM)
  have hu := ae_mul_abs_deriv_eq_of_eq hab hf hp hpi hMR
  obtain ⟨hPc, hPm⟩ := continuousOn_and_monotoneOn_integral_inv hp hpi
  have hk0 : 0 ≤ (∫ t in a..b, |deriv f t|) / ∫ t in a..b, (p t)⁻¹ :=
    div_nonneg (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ abs_nonneg _)
      (by simpa using hPm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le)
  set k := (∫ t in a..b, |deriv f t|) / ∫ t in a..b, (p t)⁻¹
  have hH (x : ℝ) (hx : x ∈ Icc a b) := integral_abs_deriv_eq_mul hp hu hx
  refine ⟨k, hk0, fun x hx ↦ ?_⟩
  rcases hk0.eq_or_lt with hk | hk
  · have h := (abs_le_integral_abs_deriv_of_eq_zero hf hfa hx).trans_eq (hH x hx)
    rw [← hk, zero_mul] at h ⊢
    exact le_antisymm h (abs_nonneg _)
  -- Equality in the first step: `|f f'| = H |f'|` a.e., and `|f'| = k / p ≠ 0`.
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal ((∫ t in a..x, |deriv f t|) * |deriv f x|))
      (volume.restrict (Ioc a b)) :=
    ((((hf.intervalIntegrable_deriv.abs.absolutelyContinuousOnInterval_intervalIntegral'
      left_mem_uIcc).continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).aemeasurable
        measurableSet_Ioc).mul (by fun_prop)).ennreal_ofReal
  have hae := ae_eq_of_ae_le_of_lintegral_le ((ae_restrict_mem measurableSet_Ioc).mono
    fun x hx ↦ enorm_mul_deriv_le_of_eq_zero hf hfa (Ioc_subset_Icc_self hx))
    (hLM.trans_lt ENNReal.ofReal_lt_top).ne hmeas
    (by rw [lintegral_ofReal_integral_mul_abs_deriv_eq hab.le hf.intervalIntegrable_deriv, hMR,
      heq])
  have hP0 (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ ∫ t in a..y, (p t)⁻¹ := by
    simpa using hPm (left_mem_Icc.2 hab.le) hy hy.1
  have habs : (fun x ↦ |f x|) =ᵐ[volume.restrict (Icc a b)]
      fun x ↦ k * ∫ t in a..x, (p t)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [hae, hu, hp, ae_restrict_mem measurableSet_Ioc] with y h1 h2 h3 hy
    have hd : 0 < |deriv f y| := pos_of_mul_pos_right (h2 ▸ hk) h3.le
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, hH y (Ioc_subset_Icc_self hy),
      ENNReal.ofReal_eq_ofReal_iff (by positivity)
        (mul_nonneg (mul_nonneg hk0 (hP0 y (Ioc_subset_Icc_self hy))) hd.le)] at h1
    exact mul_right_cancel₀ hd.ne' h1
  refine Measure.eqOn_of_ae_eq habs (hf.continuousOn.mono Icc_subset_uIcc).abs
    (continuousOn_const.mul hPc) ?_ hx
  rw [interior_Icc, closure_Ioo hab.ne]

/- For `f x = c ∫ₐˣ 1 / p` on `[a, b]`, the two sides of `opial_beesack` are equal: both are
`c² (∫ₐᵇ 1 / p)² / 2`. -/
private theorem opial_beesack_eq_of_eq_mul {c : ℝ} (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b)
    (hfc : ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, (p t)⁻¹) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 := by
  rcases le_or_gt b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab)]
  obtain ⟨hL, hLpos⟩ := lintegral_ofReal_inv_eq_and_pos hab hp hpi
  obtain ⟨hPc, hPm⟩ := continuousOn_and_monotoneOn_integral_inv hp hpi
  -- `f' = c / p` almost everywhere on `(a, b)`.
  have hd : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioo a b ∧ deriv f x = c * (p x)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_of_ae hpi.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hfe : f =ᶠ[𝓝 x] fun y ↦ c * ∫ t in a..y, (p t)⁻¹ :=
      Filter.mem_of_superset (Icc_mem_nhds hxI.1 hxI.2) hfc
    exact ⟨hxI, by rw [hfe.deriv_eq, ((hx (Icc_subset_uIcc (Ioo_subset_Icc_self hxI)) a
      left_mem_uIcc).const_mul c).deriv]⟩
  have hP0 (y : ℝ) (hy : y ∈ Icc a b) : 0 ≤ ∫ t in a..y, (p t)⁻¹ := by
    simpa using hPm (left_mem_Icc.2 hab.le) hy hy.1
  -- Both integrands, pointwise.
  have hleft : ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ = ∫⁻ x in Ioc a b,
      ENNReal.ofReal (c ^ 2 * ((p x)⁻¹ * ∫ t in a..x, (p t)⁻¹)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hd, hp] with x ⟨hxI, hx⟩ hpx
    rw [hfc x (Ioo_subset_Icc_self hxI), hx, Real.eNorm_eq_ofReal_abs]
    have := hP0 x (Ioo_subset_Icc_self hxI)
    rw [show c * (∫ t in a..x, (p t)⁻¹) * (c * (p x)⁻¹) =
      c ^ 2 * ((p x)⁻¹ * ∫ t in a..x, (p t)⁻¹) by ring, abs_of_nonneg (by positivity)]
  have hright : ∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2 =
      ENNReal.ofReal (c ^ 2) * ∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hd, hp] with x ⟨_, hx⟩ hpx
    rw [hx, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul hpx.le, ← ENNReal.ofReal_mul (sq_nonneg _), sq_abs]
    congr 1
    field_simp
  -- `∫ₐᵇ (1 / p) (∫ₐˣ 1 / p) = L² / 2`.
  have hint := (hpi.mul_continuousOn (hPc.mono (uIcc_of_le hab.le).subset)).const_mul (c ^ 2)
  have hLL := hpi.integral_mul_pow_integral 1
  simp only [pow_one] at hLL
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ c ^ 2 * ((p x)⁻¹ * ∫ t in a..x, (p t)⁻¹) := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with x hpx hx
    have := hP0 x (Ioc_subset_Icc_self hx)
    positivity
  rw [hleft, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hint) hnn,
    ← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const_mul, hLL, hright,
    hL, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hLpos.le,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]
  congr 1
  push_cast
  ring

/-- **Equality in Beesack's weighted Opial inequality.** If `f` is absolutely continuous on
`[a, b]` with `f a = 0`, and `p` is almost everywhere positive on `(a, b]` with `1 / p` integrable
there, then equality holds in `opial_beesack` exactly when `f x = c ∫ₐˣ 1 / p` on `[a, b]` for
some constant `c`. -/
theorem opial_beesack_eq_iff (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
          (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, (p t)⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ opial_beesack_eq_of_eq_mul hp hpi hc⟩
  obtain ⟨k, hk, habs⟩ := exists_abs_eq_mul_of_opial_beesack_eq hf hfa hp hpi heq
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn.mono Icc_subset_uIcc
  have hm : MonotoneOn (fun x ↦ |f x|) (Icc a b) := fun x hx y hy hxy ↦ by
    simp only [habs x hx, habs y hy]
    exact mul_le_mul_of_nonneg_left
      ((continuousOn_and_monotoneOn_integral_inv hp hpi).2 hx hy hxy) hk
  rcases hfc.nonneg_or_nonpos_of_monotoneOn_abs isPreconnected_Icc hm with h | h
  · exact ⟨k, fun x hx ↦ by rw [← habs x hx, abs_of_nonneg (h x hx)]⟩
  · exact ⟨-k, fun x hx ↦ by rw [neg_mul, ← habs x hx, abs_of_nonpos (h x hx), neg_neg]⟩

end AbsolutelyContinuousOnInterval
