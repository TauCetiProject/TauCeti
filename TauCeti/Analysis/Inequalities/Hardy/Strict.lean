/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Strict Hardy inequalities with power weights

For `p > 1`, a real `ε` and `f ≥ 0` on `(0, ∞)` with `0 < ∫₀^∞ f^p x^(εp) dx < ∞`, Hardy's
inequalities with power weights are strict:

* if `ε < 1 - 1/p`,
  `∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx < (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`;
* if `ε > 1 - 1/p`,
  `∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx < (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`.

The constants cannot be lowered (`TauCeti.hardy_rpow_weight_sharp` and
`TauCeti.hardy_tail_rpow_weight_sharp`), so they are best possible and never attained. The
non-strict inequalities, which hold for every almost everywhere measurable `f` (with no finiteness
hypothesis) and also for `p = 1`, are `TauCeti.hardy_rpow_weight_le` and
`TauCeti.hardy_tail_rpow_weight_le`. At `p = 1` both non-strict inequalities are equalities by
Tonelli's theorem, so `p > 1` is needed here.

## Main results

* `TauCeti.hardy_rpow_weight_lt`: the strict inequality for the integrals `∫₀ˣ f`.
* `TauCeti.hardy_lt`: its unweighted case `ε = 0`, with the constant `(p / (p - 1))^p`.
* `TauCeti.hardy_tail_rpow_weight_lt`: the strict inequality for the tails `∫ₓ^∞ f`.

## Method

With `h(x) = x^ε f(x)`, both left-hand sides are `∫₀^∞ (∫₀^∞ K(x, y) h(x) dx)^p dy` for a kernel
`K(x, y) = y^(ε - 1) x^(-ε) 1_S(x / y)`, where `S = (-∞, 1]` for the first inequality and
`S = [1, ∞)` for the second. The kernel is homogeneous of degree `-1` with constant
`∫_{S ∩ (0, ∞)} x^(-ε - 1/p) dx`, and the operator inequality for such a kernel is strict
(`TauCeti.lintegral_rpow_lintegral_kernel_lt`).

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorems 319, 327, 328 and 330, pp. 229–230 and 240–246.
* A. A. Balinsky, W. D. Evans and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Universitext, Springer, 2015, Theorem 1.2.1, p. 3.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The kernel `K(x, y) = y^(ε - 1) x^(-ε) 1_S(x / y)` of the weighted Hardy operators. -/
private noncomputable def powerKernel (S : Set ℝ) (ε x y : ℝ) : ℝ≥0∞ :=
  S.indicator (fun _ ↦ ENNReal.ofReal (y ^ (ε - 1)) * ENNReal.ofReal (x ^ (-ε))) (x / y)

private theorem measurable_uncurry_powerKernel {S : Set ℝ} (hS : MeasurableSet S) (ε : ℝ) :
    Measurable (Function.uncurry (powerKernel S ε)) := by
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 / z.2 ∈ S} := (measurable_fst.div measurable_snd) hS
  have hker : Function.uncurry (powerKernel S ε) = {z : ℝ × ℝ | z.1 / z.2 ∈ S}.indicator
      fun z ↦ ENNReal.ofReal (z.2 ^ (ε - 1)) * ENNReal.ofReal (z.1 ^ (-ε)) := by
    ext z
    by_cases h : z.1 / z.2 ∈ S <;> simp [Function.uncurry_def, powerKernel, h]
  rw [hker]
  exact ((measurable_snd.pow_const _).ennreal_ofReal.mul
    (measurable_fst.pow_const _).ennreal_ofReal).indicator hset

private theorem powerKernel_mul_mul (S : Set ℝ) (ε : ℝ) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hy : 0 < y) :
    powerKernel S ε (c * x) (c * y) = (ENNReal.ofReal c)⁻¹ * powerKernel S ε x y := by
  have hpow : ENNReal.ofReal (c ^ (ε - 1)) * ENNReal.ofReal (c ^ (-ε)) = (ENNReal.ofReal c)⁻¹ := by
    rw [← ENNReal.ofReal_rpow_add hc, show ε - 1 + -ε = -1 by ring, Real.rpow_neg_one,
      ENNReal.ofReal_inv_of_pos hc]
  simp only [powerKernel, mul_div_mul_left x y hc.ne']
  by_cases h : x / y ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, Real.mul_rpow hc.le hy.le,
      Real.mul_rpow hc.le hx.le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ← hpow]
    ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

/-- The constant of `powerKernel S ε` is `∫_{S ∩ (0, ∞)} x^(-ε - 1/p) dx`. -/
private theorem kernelConstant_powerKernel {S : Set ℝ} (hS : MeasurableSet S) (ε p : ℝ) :
    kernelConstant (powerKernel S ε) p =
      ∫⁻ x in S ∩ Ioi 0, ENNReal.ofReal (x ^ (-ε - p⁻¹)) := by
  rw [kernelConstant_def, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  by_cases h : x ∈ S
  · simp only [powerKernel, div_one, indicator_of_mem h, Real.one_rpow, ENNReal.ofReal_one, one_mul]
    rw [← ENNReal.ofReal_rpow_add hx, sub_eq_add_neg]
  · simp only [powerKernel, div_one, indicator_of_notMem h, zero_mul]

/-- The operator with kernel `powerKernel S ε`, applied to `h(x) = x^ε f(x)`, is `y^(ε - 1)` times
the integral of `f` over `{x > 0 | x / y ∈ S}`. -/
private theorem setLIntegral_powerKernel_mul {S : Set ℝ} (hS : MeasurableSet S) (ε y : ℝ)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, powerKernel S ε x y * (ENNReal.ofReal (x ^ ε) * f x) =
      ENNReal.ofReal (y ^ (ε - 1)) * ∫⁻ x in (· / y) ⁻¹' S ∩ Ioi 0, f x := by
  have hSy : MeasurableSet ((· / y) ⁻¹' S) := measurable_id.div_const y hS
  rw [← Measure.restrict_restrict hSy, ← lintegral_indicator hSy,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hxx : ENNReal.ofReal (x ^ (-ε)) * ENNReal.ofReal (x ^ ε) = 1 := by
    rw [← ENNReal.ofReal_rpow_add hx, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  by_cases h : x / y ∈ S
  · have h' : x ∈ (· / y) ⁻¹' S := h
    rw [powerKernel, indicator_of_mem h, indicator_of_mem h']
    calc _ = ENNReal.ofReal (y ^ (ε - 1)) *
          ((ENNReal.ofReal (x ^ (-ε)) * ENNReal.ofReal (x ^ ε)) * f x) := by ring
      _ = _ := by rw [hxx, one_mul]
  · have h' : x ∉ (· / y) ⁻¹' S := h
    rw [powerKernel, indicator_of_notMem h, indicator_of_notMem h', zero_mul, mul_zero]

/-- Both strict weighted Hardy inequalities: `S` selects the part `{x > 0 | x / y ∈ S}` of `(0, ∞)`
over which `f` is integrated, and `C = ∫_{S ∩ (0, ∞)} x^(-ε - 1/p) dx`. -/
private theorem setLIntegral_ratio_rpow_weight_lt {S : Set ℝ} (hS : MeasurableSet S) {p ε C : ℝ}
    (hp : 1 < p) (hC : 0 < C)
    (hSC : ∫⁻ x in S ∩ Ioi 0, ENNReal.ofReal (x ^ (-ε - p⁻¹)) = ENNReal.ofReal C)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ 0)
    (hf1 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤) :
    ∫⁻ y in Ioi 0, (∫⁻ x in (· / y) ⁻¹' S ∩ Ioi 0, f x) ^ p * ENNReal.ofReal (y ^ (p * (ε - 1))) <
      ENNReal.ofReal (C ^ p) * ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hk : kernelConstant (powerKernel S ε) p = ENNReal.ofReal C :=
    (kernelConstant_powerKernel hS ε p).trans hSC
  -- The substitution `h(x) = x^ε f(x)`.
  have hh : ∫⁻ x in Ioi 0, (ENNReal.ofReal (x ^ ε) * f x) ^ p =
      ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_mul hx.le, mul_comm]
  have hop : ∀ y ∈ Ioi (0 : ℝ),
      (∫⁻ x in (· / y) ⁻¹' S ∩ Ioi 0, f x) ^ p * ENNReal.ofReal (y ^ (p * (ε - 1))) =
        (∫⁻ x in Ioi 0, powerKernel S ε x y * (ENNReal.ofReal (x ^ ε) * f x)) ^ p := by
    intro y (hy : 0 < y)
    rw [setLIntegral_powerKernel_mul hS, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hy.le, mul_comm, mul_comm (ε - 1)]
  have h := lintegral_rpow_lintegral_kernel_lt (measurable_uncurry_powerKernel hS ε)
    (fun c x y hc hx hy ↦ powerKernel_mul_mul S ε hc hx hy) hp
    (hk ▸ (ENNReal.ofReal_pos.2 hC).ne') (hk ▸ ENNReal.ofReal_ne_top)
    (f := fun x ↦ ENNReal.ofReal (x ^ ε) * f x)
    ((measurable_id.pow_const ε).ennreal_ofReal.aemeasurable.mul hf) (hh ▸ hf0) (hh ▸ hf1)
  rwa [hh, hk, ENNReal.ofReal_rpow_of_pos hC, ← setLIntegral_congr_fun measurableSet_Ioi hop] at h

/-- **Hardy's inequality with a power weight is strict** (Hardy–Littlewood–Pólya, Theorem 330;
Balinsky–Evans–Lewis, Theorem 1.2.1, (1.2.1)): for `p > 1`, `ε < 1 - 1/p` and
`0 < ∫₀^∞ f^p x^(εp) dx < ∞`,
`∫₀^∞ (∫₀ˣ f)^p x^(p(ε - 1)) dx < (1 - 1/p - ε)^(-p) ∫₀^∞ f^p x^(εp) dx`. -/
theorem hardy_rpow_weight_lt {p ε : ℝ} (hp : 1 < p) (hε : ε < 1 - p⁻¹) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ 0)
    (hf1 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ioc 0 x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) <
      ENNReal.ofReal ((1 - p⁻¹ - ε) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < 1 - p⁻¹ - ε := by linarith
  have hC : ∫⁻ x in Iic 1 ∩ Ioi 0, ENNReal.ofReal (x ^ (-ε - p⁻¹)) =
      ENNReal.ofReal (1 - p⁻¹ - ε)⁻¹ := by
    rw [Iic_inter_Ioi, ← setLIntegral_congr Ioo_ae_eq_Ioc,
      lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one, Real.one_rpow, one_div,
      show -ε - p⁻¹ + 1 = 1 - p⁻¹ - ε by ring]
  rw [Real.rpow_neg_eq_inv_rpow]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_)
    (setLIntegral_ratio_rpow_weight_lt measurableSet_Iic hp (inv_pos.2 hc) hC hf hf0 hf1)
  have hset : (· / y) ⁻¹' Iic 1 ∩ Ioi 0 = Ioc 0 y := by
    ext x
    simp [div_le_one hy, and_comm]
  rw [hset]

/-- **Hardy's inequality is strict** (Hardy–Littlewood–Pólya, Theorem 327): for `p > 1` and
`0 < ∫₀^∞ f^p < ∞`, `∫₀^∞ ((∫₀ˣ f) / x)^p dx < (p / (p - 1))^p ∫₀^∞ f^p dx`. This is the case
`ε = 0` of `TauCeti.hardy_rpow_weight_lt`. -/
theorem hardy_lt {p : ℝ} (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioc 0 x, f t) / ENNReal.ofReal x) ^ p <
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi 0, f x ^ p := by
  have h := hardy_rpow_weight_lt hp (ε := 0) (by linarith [inv_lt_one_of_one_lt₀ hp]) hf
    (by simpa using hf0) (by simpa using hf1)
  simp only [sub_zero, Real.one_sub_inv_rpow_neg, zero_mul, Real.rpow_zero, ENNReal.ofReal_one,
    mul_one, zero_sub, mul_neg] at h
  exact lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
    ENNReal.div_ofReal_rpow_of_pos hx _) h

/-- **The tail form of Hardy's inequality with a power weight is strict** (Balinsky–Evans–Lewis,
Theorem 1.2.1, (1.2.2); Hardy–Littlewood–Pólya, Theorem 330): for `p > 1`, `ε > 1 - 1/p` and
`0 < ∫₀^∞ f^p x^(εp) dx < ∞`,
`∫₀^∞ (∫ₓ^∞ f)^p x^(p(ε - 1)) dx < (ε - 1 + 1/p)^(-p) ∫₀^∞ f^p x^(εp) dx`. The case `ε = 1` is
`∫₀^∞ (∫ₓ^∞ f)^p dx < p^p ∫₀^∞ (x f)^p dx` (Hardy–Littlewood–Pólya, Theorem 328). -/
theorem hardy_tail_rpow_weight_lt {p ε : ℝ} (hp : 1 < p) (hε : 1 - p⁻¹ < ε) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ 0)
    (hf1 : ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) ≠ ⊤) :
    ∫⁻ x in Ioi 0, (∫⁻ t in Ici x, f t) ^ p * ENNReal.ofReal (x ^ (p * (ε - 1))) <
      ENNReal.ofReal ((ε - 1 + p⁻¹) ^ (-p)) *
        ∫⁻ x in Ioi 0, f x ^ p * ENNReal.ofReal (x ^ (ε * p)) := by
  have hc : 0 < ε - 1 + p⁻¹ := by linarith
  have hC : ∫⁻ x in Ici 1 ∩ Ioi 0, ENNReal.ofReal (x ^ (-ε - p⁻¹)) =
      ENNReal.ofReal (ε - 1 + p⁻¹)⁻¹ := by
    rw [inter_eq_left.2 (Ici_subset_Ioi.2 one_pos), ← setLIntegral_congr Ioi_ae_eq_Ici,
      lintegral_ofReal_rpow_Ioi_of_lt (by linarith) one_pos, Real.one_rpow,
      show -ε - p⁻¹ + 1 = -(ε - 1 + p⁻¹) by ring, neg_div_neg_eq, one_div]
  rw [Real.rpow_neg_eq_inv_rpow]
  refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_)
    (setLIntegral_ratio_rpow_weight_lt measurableSet_Ici hp (inv_pos.2 hc) hC hf hf0 hf1)
  have hset : (· / y) ⁻¹' Ici 1 ∩ Ioi 0 = Ici y := by
    ext x
    simpa [one_le_div hy] using fun h : y ≤ x ↦ hy.trans_le h
  rw [hset]

end TauCeti
