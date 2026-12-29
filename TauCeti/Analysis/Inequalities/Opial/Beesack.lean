/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.WeightedCauchySchwarz
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Topology.Order.IntermediateValue

/-!
# Beesack's weighted Opial inequality

Let `f` be absolutely continuous on `[a, b]` with `f a = 0`, and let `p` be an a.e. measurable
weight that is positive almost everywhere on `(a, b]`. **Beesack's inequality** is

`∫ₐᵇ |f f'| ≤ (1 / 2) (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²)`.

The integrals are lower Lebesgue integrals over `(a, b]`, so no integrability hypothesis on `1 / p`
or on `p f'²` is needed; for `b ≤ a` both sides vanish. Equality holds exactly when
`f x = c ∫ₐˣ 1 / p` on `[a, b]` for some real `c`. If `1 / p` is not integrable on `[a, b]`, only
`f = 0` gives equality; it is then also the only function of this form, although the Bochner
integral `∫ₐˣ 1 / p` has the value `0` where it diverges.

For `p = 1` on `[0, a]` this is Opial's inequality with one endpoint, stated in
`TauCeti.Analysis.Inequalities.Opial.Basic`.

## Main results

* `AbsolutelyContinuousOnInterval.lintegral_eNorm_mul_deriv_le`: Mallows' bound
  `∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`.
* `AbsolutelyContinuousOnInterval.opial_beesack`: Beesack's inequality.
* `AbsolutelyContinuousOnInterval.opial_beesack_eq_iff`: its equality case.

## Proof route

Mallows' proof. With `H x = ∫ₐˣ |f'|`, `|f| ≤ H` on `[a, b]`
(`AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv_sub`), so
`∫ₐᵇ |f f'| ≤ ∫ₐᵇ H |f'| = H(b)² / 2` (`IntervalIntegrable.integral_mul_pow_integral`), and
`H(b)² ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²)` by the Cauchy–Schwarz inequality
(`MeasureTheory.sq_lintegral_le`).

For the equality case, equality in the weighted Cauchy–Schwarz inequality makes `|f'|` a.e. equal
to `c / p` for a constant `c ≥ 0` (`TauCeti.sq_lintegral_eq_mul_lintegral_sq_div_iff`), so
`H x = c ∫ₐˣ 1 / p`. Equality in the first step gives `|f| = H` a.e. where `f' ≠ 0`, and hence
everywhere on `[a, b]`, since `f` and `H` are constant on an interval on which `f' = 0` a.e. Since
`H` is monotone, `f` has constant sign.

## References

* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren 165, Springer, Berlin, 1970, §2.23.2,
  Theorem 3 and Mallows' proof, p. 155.
* P. R. Beesack, *On an integral inequality of Z. Opial*, Trans. Amer. Math. Soc. 104 (1962),
  470–475.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace AbsolutelyContinuousOnInterval

variable {f p : ℝ → ℝ} {a b : ℝ}

/- Mallows' majorant: `|f x| ≤ ∫ₐˣ |f'|` on `[a, b]` for `f` absolutely continuous on `[a, b]`
with `f a = 0`. -/
private theorem abs_le_integral_abs_deriv (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) {x : ℝ} (hx : x ∈ Icc a b) : |f x| ≤ ∫ t in a..x, |deriv f t| := by
  have hfx := hf.mono (uIcc_subset_uIcc_left (mem_uIcc_of_le hx.1 hx.2))
  have h := hfx.norm_sub_le_integral_norm_deriv_sub (γ := fun _ ↦ 0)
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval hfa
    (right_mem_Icc.2 hx.1)
  simpa only [Real.norm_eq_abs, deriv_const', sub_zero] using h

/- The first step of Mallows' proof, pointwise: `|f f'| ≤ H |f'|` on `[a, b]`. -/
private theorem eNorm_mul_deriv_le (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x * deriv f x‖ₑ ≤ ENNReal.ofReal (∫ t in a..x, |deriv f t|) * ‖deriv f x‖ₑ := by
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (f x)]
  gcongr
  exact abs_le_integral_abs_deriv hf hfa hx

/- The second step of Mallows' proof: `∫ₐᵇ H |f'| = (∫ₐᵇ |f'|)² / 2`. -/
private theorem lintegral_ofReal_integral_mul_eNorm_deriv
    (hf : IntervalIntegrable (deriv f) volume a b) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (∫ t in a..x, |deriv f t|) * ‖deriv f x‖ₑ =
      (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 / 2 := by
  rcases lt_or_ge b a with hab | hab
  · simp [Ioc_eq_empty (not_lt.2 hab.le)]
  have hint : IntervalIntegrable (fun t ↦ |deriv f t|) volume a b := hf.abs
  have hHi : IntervalIntegrable (fun x ↦ |deriv f x| * ∫ t in a..x, |deriv f t|) volume a b :=
    hint.mul_continuousOn (hint.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc).continuousOn
  have hH0 (x : ℝ) (hx : a ≤ x) : 0 ≤ ∫ t in a..x, |deriv f t| :=
    intervalIntegral.integral_nonneg hx fun t _ ↦ abs_nonneg _
  have hD : ∫⁻ x in Ioc a b, ‖deriv f x‖ₑ = ENNReal.ofReal (∫ t in a..b, |deriv f t|) := by
    rw [intervalIntegral.integral_of_le hab]
    exact (ofReal_integral_norm_eq_lintegral_eNorm hf.1).symm
  have hHH := hint.integral_mul_pow_integral 1
  norm_num only [pow_one] at hHH
  rw [hD, ← ENNReal.ofReal_pow (hH0 b hab), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos two_pos, ← hHH, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal hHi.1]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (abs_nonneg _) (hH0 x hx.1.le)

/-- **Mallows' bound.** If `f` is absolutely continuous on `[a, b]` and `f a = 0`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ |f'|)² / 2`, the integrals being lower integrals over `(a, b]`. -/
theorem lintegral_eNorm_mul_deriv_le (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤ (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 / 2 :=
  (setLIntegral_mono' measurableSet_Ioc fun _ hx ↦
    eNorm_mul_deriv_le hf hfa (Ioc_subset_Icc_self hx)).trans_eq
      (lintegral_ofReal_integral_mul_eNorm_deriv hf.intervalIntegrable_deriv)

/- The weighted Cauchy–Schwarz step: `(∫ₐᵇ |f'|)² ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²)`. -/
private theorem sq_lintegral_eNorm_deriv_le (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 ≤ (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
      ∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2 := by
  refine sq_lintegral_le hpm.inv.ennreal_ofReal
    (hpm.ennreal_ofReal.mul (by fun_prop)) (hp.mono fun x hx ↦ ?_)
  rw [← mul_assoc, ENNReal.ofReal_inv_of_pos hx,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top, one_mul]

/- Equality in the weighted Cauchy–Schwarz step holds exactly when `|f'|` is almost everywhere a
constant multiple of `1 / p`. -/
private theorem sq_lintegral_eNorm_deriv_eq_iff (hf : IntegrableOn (deriv f) (Ioc a b))
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 = (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        ∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2 ↔
      ∃ c : ℝ≥0, ∀ᵐ x ∂volume.restrict (Ioc a b), |deriv f x| = c * (p x)⁻¹ := by
  -- The energy density `p f'²` is `f'² / (1 / p)` where `p > 0`.
  have hdiv : (fun x ↦ ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) =ᵐ[volume.restrict (Ioc a b)]
      fun x ↦ ‖deriv f x‖ₑ ^ 2 / ENNReal.ofReal (p x)⁻¹ :=
    hp.mono fun x hx ↦ by
      simp only [ENNReal.ofReal_inv_of_pos hx, div_eq_mul_inv, inv_inv, mul_comm]
  have hpm' : AEMeasurable (fun x ↦ ENNReal.ofReal (p x)⁻¹) (volume.restrict (Ioc a b)) :=
    hpm.inv.ennreal_ofReal
  rw [lintegral_congr_ae hdiv,
    TauCeti.sq_lintegral_eq_mul_lintegral_sq_div_iff hpm' hf.aemeasurable.eNorm hf.2.ne]
  refine exists_congr fun c ↦ eventually_congr (hp.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
    ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (mul_nonneg c.coe_nonneg (inv_nonneg.2 hx.le))]

/-- **Beesack's weighted Opial inequality.** If `f` is absolutely continuous on `[a, b]` with
`f a = 0`, and `p` is almost everywhere measurable and almost everywhere positive on `(a, b]`, then
`∫ₐᵇ |f f'| ≤ (∫ₐᵇ 1 / p) (∫ₐᵇ p f'²) / 2`, the integrals being lower integrals over `(a, b]`. -/
theorem opial_beesack (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ ≤
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 := by
  refine (lintegral_eNorm_mul_deriv_le hf hfa).trans ?_
  gcongr
  exact sq_lintegral_eNorm_deriv_le hp hpm

/- If `|f'| = c / p` almost everywhere on `(a, b]`, then `∫ₐˣ |f'| = c ∫ₐˣ 1 / p` on `[a, b]`. -/
private theorem integral_abs_deriv_eq_mul {c : ℝ}
    (hd : ∀ᵐ x ∂volume.restrict (Ioc a b), |deriv f x| = c * (p x)⁻¹) {x : ℝ} (hx : x ∈ Icc a b) :
    ∫ t in a..x, |deriv f t| = c * ∫ t in a..x, (p t)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hx.1,
    intervalIntegral.integral_of_le hx.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) hd)

/- Equality in the first step of Mallows' proof gives `|f| = ∫ₐˣ |f'|` on `[a, b]`. -/
private theorem abs_eq_integral_abs_deriv_of_eq (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0)
    (heq : ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ = (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 / 2)
    {x : ℝ} (hx : x ∈ Icc a b) : |f x| = ∫ t in a..x, |deriv f t| := by
  have hfi := hf.intervalIntegrable_deriv
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn.mono Icc_subset_uIcc
  have hHc : ContinuousOn (fun x ↦ ∫ t in a..x, |deriv f t|) (Icc a b) :=
    (hfi.abs.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn.mono
      Icc_subset_uIcc
  have hne : (∫⁻ x in Ioc a b, ‖deriv f x‖ₑ) ^ 2 / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.pow_ne_top hfi.1.2.ne) two_ne_zero
  -- Almost everywhere on `(a, b]`, `|f f'| = H |f'|`.
  have hae := ae_eq_of_ae_le_of_lintegral_le ((ae_restrict_mem measurableSet_Ioc).mono
    fun x hx ↦ eNorm_mul_deriv_le hf hfa (Ioc_subset_Icc_self hx)) (heq ▸ hne)
    (((hHc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc).ennreal_ofReal.mul
      (by fun_prop)) (by rw [lintegral_ofReal_integral_mul_eNorm_deriv hfi, heq])
  -- Let `y` be the last point of `[a, x]` with `|f y| = H y`. Then `f' = 0` a.e. on `(y, x]`.
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
  obtain ⟨y, ⟨hy, hfy⟩, hmax⟩ :=
    (((hfc.mono hsub).abs.prodMk (hHc.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_diagonal |> isCompact_Icc.of_isClosed_subset <| inter_subset_left).exists_isGreatest
      ⟨a, left_mem_Icc.2 hx.1, by simp [hfa]⟩
  have hyx : IntervalIntegrable (deriv f) volume y x :=
    hfi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc (hsub hy)) (Icc_subset_uIcc hx))
  have hd : ∀ᵐ t, t ∈ uIoc y x → deriv f t = 0 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hae] with t ht htx
    rw [uIoc_of_le hy.2] at htx
    have hta : a < t := hy.1.trans_lt htx.1
    by_contra h0
    have h1 := ht ⟨hta, htx.2.trans hx.2⟩
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (f t),
      ENNReal.mul_left_inj (eNorm_ne_zero.2 h0) eNorm_ne_top,
      ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _)
        (intervalIntegral.integral_nonneg hta.le fun _ _ ↦ abs_nonneg _)] at h1
    exact (hmax ⟨⟨hta.le, htx.2⟩, h1⟩).not_gt htx.1
  have hfx : f x = f y := by
    rw [← sub_eq_zero, ← (hf.mono (uIcc_subset_uIcc (Icc_subset_uIcc (hsub hy))
      (Icc_subset_uIcc hx))).integral_deriv_eq_sub]
    exact intervalIntegral.integral_zero_ae hd
  have hHx : ∫ t in y..x, |deriv f t| = 0 :=
    intervalIntegral.integral_zero_ae (hd.mono fun t ht htx ↦ by rw [ht htx, abs_zero])
  rw [hfx, ← intervalIntegral.integral_add_adjacent_intervals (b := y)
    (hfi.abs.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (hsub hy)))) hyx.abs, hHx, add_zero]
  exact hfy

/- Equality in `opial_beesack` forces `|f x| = ∫ₐˣ |f'| = c ∫ₐˣ 1 / p` on `[a, b]` for some `c`. -/
private theorem exists_abs_eq_of_opial_beesack_eq (hf : AbsolutelyContinuousOnInterval f a b)
    (hfa : f a = 0) (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b)))
    (heq : ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, |f x| = ∫ t in a..x, |deriv f t| ∧
      |f x| = c * ∫ t in a..x, (p t)⁻¹ := by
  -- Both steps of Mallows' proof are equalities.
  have hMR := sq_lintegral_eNorm_deriv_le (f := f) hp hpm
  have hfirst := (lintegral_eNorm_mul_deriv_le hf hfa).antisymm
    (heq ▸ ENNReal.div_le_div_right hMR 2)
  have hsecond := (ENNReal.mul_left_inj (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    (ENNReal.inv_ne_top.2 two_ne_zero)).1 (hfirst.symm.trans heq)
  obtain ⟨c, hd⟩ :=
    (sq_lintegral_eNorm_deriv_eq_iff hf.intervalIntegrable_deriv.1 hp hpm).1 hsecond
  refine ⟨c, fun x hx ↦ ?_⟩
  rw [← integral_abs_deriv_eq_mul hd hx, and_self]
  exact abs_eq_integral_abs_deriv_of_eq hf hfa hfirst hx

/- If `1 / p` is not integrable on `[a, b]`, the only continuous function `c ∫ₐˣ 1 / p` is `0`:
the integral is monotone up to any point where it is not `0`, and it has the value `0` at `b`. -/
private theorem eq_zero_of_eq_mul_of_not_intervalIntegrable {c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpi : ¬ IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b)
    (hfc : ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, (p t)⁻¹) {x : ℝ} (hx : x ∈ Icc a b) :
    f x = 0 := by
  by_contra hfx
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
  have hfb : f b = 0 := by
    rw [hfc b (right_mem_Icc.2 (hx.1.trans hx.2)), intervalIntegral.integral_undef hpi, mul_zero]
  -- `f` takes the value `f x / 2 ≠ 0` at some `y ∈ [x, b]`.
  obtain ⟨y, hy, hfy⟩ : f x / 2 ∈ f '' uIcc x b :=
    intermediate_value_uIcc ((uIcc_of_le hx.2).symm ▸ hf.mono hsub) (by
      rw [hfb, mem_uIcc]
      rcases le_total 0 (f x) with h | h
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩)
  rw [uIcc_of_le hx.2] at hy
  rw [hfc y (hsub hy), hfc x hx, mul_div_assoc] at hfy
  rw [hfc x hx] at hfx
  have hPx := right_ne_zero_of_mul hfx
  have hPy : ∫ t in a..y, (p t)⁻¹ = (∫ t in a..x, (p t)⁻¹) / 2 :=
    mul_left_cancel₀ (left_ne_zero_of_mul hfx) hfy
  have hm := TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy.2)
      (hp.mono fun t ht ↦ (inv_pos.2 ht).le))
    (not_imp_comm.1 intervalIntegral.integral_undef (hPy ▸ div_ne_zero hPx two_ne_zero))
  have h0 := hm (left_mem_Icc.2 (hx.1.trans hy.1)) ⟨hx.1, hy.1⟩ hx.1
  have h1 := hm ⟨hx.1, hy.1⟩ (right_mem_Icc.2 (hx.1.trans hy.1)) hy.1
  simp only [intervalIntegral.integral_same] at h0
  simp only [hPy] at h1
  exact hPx (by linarith)

/- For `f x = c ∫ₐˣ 1 / p` on `[a, b]`, the two sides of `opial_beesack` are equal. -/
private theorem opial_beesack_eq_of_eq_mul {c : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hfc : ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, (p t)⁻¹) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
      (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 := by
  by_cases hpi : IntervalIntegrable (fun x ↦ (p x)⁻¹) volume a b
  swap
  · -- Both sides vanish, since `f = 0` on `[a, b]`.
    have hd : ∀ᵐ x ∂volume.restrict (Ioc a b), deriv f x = 0 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hfe : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2)
        fun _ ↦ eq_zero_of_eq_mul_of_not_intervalIntegrable
          (hf.continuousOn.mono Icc_subset_uIcc) hp hpi hfc
      rw [hfe.deriv_eq, deriv_const]
    rw [lintegral_eq_zero_of_ae_eq_zero (f := fun x ↦ ‖f x * deriv f x‖ₑ)
        (hd.mono fun x hx ↦ by simp [hx]),
      lintegral_eq_zero_of_ae_eq_zero (f := fun x ↦ ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2)
        (hd.mono fun x hx ↦ by simp [hx]), mul_zero, ENNReal.zero_div]
  have hpm : AEMeasurable p (volume.restrict (Ioc a b)) := by
    simpa only [Pi.inv_def, inv_inv] using hpi.1.aemeasurable.inv
  have hd : ∀ᵐ x ∂volume.restrict (Ioc a b), |deriv f x| = |c| * (p x)⁻¹ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hp ⊢
    filter_upwards [ae_restrict_of_ae hpi.ae_hasDerivAt_integral, hp,
      ae_restrict_mem measurableSet_Ioo] with x hx hpx hxI
    have hfe : f =ᶠ[𝓝 x] fun y ↦ c * ∫ t in a..y, (p t)⁻¹ :=
      Filter.mem_of_superset (Icc_mem_nhds hxI.1 hxI.2) hfc
    rw [hfe.deriv_eq, ((hx (Icc_subset_uIcc (Ioo_subset_Icc_self hxI)) a
      left_mem_uIcc).const_mul c).deriv, abs_mul, abs_of_pos (inv_pos.2 hpx)]
  rw [← (sq_lintegral_eNorm_deriv_eq_iff hf.intervalIntegrable_deriv.1 hp hpm).2
      ⟨⟨|c|, abs_nonneg c⟩, hd⟩,
    ← lintegral_ofReal_integral_mul_eNorm_deriv hf.intervalIntegrable_deriv]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  have hx' := Ioc_subset_Icc_self hx
  have hP : 0 ≤ ∫ t in a..x, (p t)⁻¹ := by
    rw [intervalIntegral.integral_of_le hx'.1]
    exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx'.2)
      (hp.mono fun t ht ↦ (inv_pos.2 ht).le))
  rw [integral_abs_deriv_eq_mul hd hx', eNorm_mul, Real.eNorm_eq_ofReal_abs (f x), hfc x hx',
    abs_mul, abs_of_nonneg hP]

/-- **Equality in Beesack's weighted Opial inequality.** If `f` is absolutely continuous on
`[a, b]` with `f a = 0`, and `p` is almost everywhere measurable and almost everywhere positive on
`(a, b]`, then equality holds in `opial_beesack` exactly when `f x = c ∫ₐˣ 1 / p` on `[a, b]` for
some constant `c`. If `1 / p` is not integrable on `[a, b]`, both sides of the equivalence say that
`f = 0` on `[a, b]`; for `b ≤ a` both hold. -/
theorem opial_beesack_eq_iff (hf : AbsolutelyContinuousOnInterval f a b) (hfa : f a = 0)
    (hp : ∀ᵐ x ∂volume.restrict (Ioc a b), 0 < p x)
    (hpm : AEMeasurable p (volume.restrict (Ioc a b))) :
    ∫⁻ x in Ioc a b, ‖f x * deriv f x‖ₑ =
        (∫⁻ x in Ioc a b, ENNReal.ofReal (p x)⁻¹) *
          (∫⁻ x in Ioc a b, ENNReal.ofReal (p x) * ‖deriv f x‖ₑ ^ 2) / 2 ↔
      ∃ c : ℝ, ∀ x ∈ Icc a b, f x = c * ∫ t in a..x, (p t)⁻¹ := by
  refine ⟨fun heq ↦ ?_, fun ⟨c, hc⟩ ↦ opial_beesack_eq_of_eq_mul hf hp hc⟩
  obtain ⟨c, hc⟩ := exists_abs_eq_of_opial_beesack_eq hf hfa hp hpm heq
  have hm : MonotoneOn (fun x ↦ |f x|) (Icc a b) := fun x hx y hy hxy ↦ by
    simp only [(hc x hx).1, (hc y hy).1]
    exact TauCeti.intervalIntegral.monotoneOn_primitive_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) hf.intervalIntegrable_deriv.abs hx hy hxy
  rcases (hf.continuousOn.mono Icc_subset_uIcc).nonneg_or_nonpos_of_monotoneOn_abs
    isPreconnected_Icc hm with h | h
  · exact ⟨c, fun x hx ↦ by rw [← (hc x hx).2, abs_of_nonneg (h x hx)]⟩
  · exact ⟨-c, fun x hx ↦ by rw [neg_mul, ← (hc x hx).2, abs_of_nonpos (h x hx), neg_neg]⟩

end AbsolutelyContinuousOnInterval
