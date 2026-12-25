/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Hardy's inequality for Riemann–Liouville integrals

For `r > 0` and `f ≥ 0` on `(0, ∞)`, the Riemann–Liouville integral of order `r` is
`f_r(x) = Γ(r)⁻¹ ∫₀ˣ (x - t)^(r - 1) f(t) dt`. For `p > 1`,

`∫₀^∞ (x^(-r) f_r(x))^p dx ≤ (Γ(1 - 1/p) / Γ(r + 1 - 1/p))^p ∫₀^∞ f^p dx`,

and the inequality is strict when `0 < ∫₀^∞ f^p < ∞`. The case `r = 1`, where `f_1(x) = ∫₀ˣ f` and
the constant is `(p / (p - 1))^p`, is Hardy's inequality. The values are in `ℝ≥0∞`, so the
non-strict inequality needs no integrability hypothesis.

## Main results

* `TauCeti.hardy_riemannLiouville_le`: the inequality for every almost everywhere measurable `f`.
* `TauCeti.hardy_riemannLiouville_lt`: the strict inequality when `0 < ∫₀^∞ f^p < ∞`.

## Method

The operator `f ↦ x^(-r) f_r` has the kernel `y^(-r) Γ(r)⁻¹ (y - x)^(r - 1) 1_{x < y}`, which is
homogeneous of degree `-1`. Its constant is a beta integral,
`Γ(r)⁻¹ ∫₀¹ (1 - x)^(r - 1) x^(-1/p) dx = Γ(r)⁻¹ Β(1 - 1/p, r) = Γ(1 - 1/p) / Γ(r + 1 - 1/p)`, so
both statements are cases of the operator inequality for homogeneous kernels.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 329, p. 245.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The kernel `K(x, y) = y^(-r) Γ(r)⁻¹ (y - x)^(r - 1) 1_{x < y}` of the operator
`f ↦ y^(-r) f_r(y)`. -/
private noncomputable def riemannLiouvilleKernel (r x y : ℝ) : ℝ≥0∞ :=
  if x < y then (ENNReal.ofReal (y ^ r))⁻¹ * (ENNReal.ofReal (Real.Gamma r))⁻¹ *
    ENNReal.ofReal ((y - x) ^ (r - 1)) else 0

private theorem measurable_uncurry_riemannLiouvilleKernel (r : ℝ) :
    Measurable (Function.uncurry (riemannLiouvilleKernel r)) := by
  simp only [Function.uncurry_def, riemannLiouvilleKernel]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    (((measurable_snd.pow_const r).ennreal_ofReal.inv.mul_const _).mul
      ((measurable_snd.sub measurable_fst).pow_const _).ennreal_ofReal) measurable_const

private theorem riemannLiouvilleKernel_mul_mul (r : ℝ) {c x y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    riemannLiouvilleKernel r (c * x) (c * y) =
      (ENNReal.ofReal c)⁻¹ * riemannLiouvilleKernel r x y := by
  have hpow : (ENNReal.ofReal (c ^ r))⁻¹ * ENNReal.ofReal (c ^ (r - 1)) = (ENNReal.ofReal c)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← Real.rpow_neg hc.le,
      ← ENNReal.ofReal_rpow_add hc, show -r + (r - 1) = -1 by ring, Real.rpow_neg_one,
      ENNReal.ofReal_inv_of_pos hc]
  simp only [riemannLiouvilleKernel, mul_lt_mul_iff_right₀ hc]
  split_ifs with h
  · rw [← mul_sub, Real.mul_rpow hc.le hy.le, Real.mul_rpow hc.le (sub_nonneg.2 h.le),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl ENNReal.ofReal_ne_top), ← hpow]
    ring
  · rw [mul_zero]

/-- The constant of the Riemann–Liouville kernel is `Γ(1 - 1/p) / Γ(r + 1 - 1/p)`. -/
private theorem kernelConstant_riemannLiouvilleKernel {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    kernelConstant (riemannLiouvilleKernel r) p =
      ENNReal.ofReal (Real.Gamma (1 - p⁻¹) / Real.Gamma (r + 1 - p⁻¹)) := by
  have ha : 0 < 1 - p⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hΓ : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hbeta := integral_Ioo_sub_rpow_mul_sub_rpow ha hr one_pos
  have hint := integrableOn_Ioo_sub_rpow_mul_sub_rpow ha hr 0 1
  simp only [sub_zero, Real.one_rpow, mul_one] at hbeta hint
  -- The kernel vanishes for `x ≥ 1`, and the two powers of `x` combine.
  have hexp : 1 - p⁻¹ - 1 = -p⁻¹ := by ring
  have hind : ∀ x ∈ Ioi (0 : ℝ), riemannLiouvilleKernel r x 1 * ENNReal.ofReal (x ^ (-p⁻¹)) =
      (Iio 1).indicator (fun x ↦ (ENNReal.ofReal (Real.Gamma r))⁻¹ *
        ENNReal.ofReal (x ^ (1 - p⁻¹ - 1) * (1 - x) ^ (r - 1))) x := by
    intro x _
    by_cases h : x < 1
    · simp only [indicator_of_mem (mem_Iio.2 h), riemannLiouvilleKernel, ite_eq_left h,
        Real.one_rpow, ENNReal.ofReal_one, inv_one, one_mul, hexp]
      rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.2 h).le _), mul_comm (x ^ _)]
    · rw [indicator_of_notMem (by simpa using h), riemannLiouvilleKernel, ite_eq_right h, zero_mul]
  -- So the constant is `Γ(r)⁻¹` times an integral over `(0, 1)`.
  have hconst : kernelConstant (riemannLiouvilleKernel r) p = (ENNReal.ofReal (Real.Gamma r))⁻¹ *
      ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x ^ (1 - p⁻¹ - 1) * (1 - x) ^ (r - 1)) := by
    rw [kernelConstant_def, setLIntegral_congr_fun measurableSet_Ioi hind,
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hΓ).ne')]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 1)]
      fun x : ℝ ↦ x ^ (1 - p⁻¹ - 1) * (1 - x) ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.2 hx.2).le _)
  -- That integral is `Β(1 - 1/p, r)`.
  have hint_eq : ∫⁻ x in Ioo 0 1, ENNReal.ofReal (x ^ (1 - p⁻¹ - 1) * (1 - x) ^ (r - 1)) =
      ENNReal.ofReal (ProbabilityTheory.beta (1 - p⁻¹) r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hbeta]
  have harg : 1 - p⁻¹ + r = r + 1 - p⁻¹ := by ring
  rw [hconst, hint_eq, ← ENNReal.ofReal_inv_of_pos hΓ, ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le),
    ProbabilityTheory.beta, harg]
  congr 1
  field_simp

/-- The operator with kernel `riemannLiouvilleKernel r` is `f ↦ y^(-r) f_r(y)`. -/
private theorem setLIntegral_riemannLiouvilleKernel_mul {r y : ℝ} (hr : 0 < r) (hy : 0 < y)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, riemannLiouvilleKernel r x y * f x =
      (ENNReal.ofReal (y ^ r))⁻¹ * (ENNReal.ofReal (Real.Gamma r))⁻¹ *
        ∫⁻ t in Ioo 0 y, ENNReal.ofReal ((y - t) ^ (r - 1)) * f t := by
  have htop : (ENNReal.ofReal (y ^ r))⁻¹ * (ENNReal.ofReal (Real.Gamma r))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.Gamma_pos_of_pos hr)).ne')
  rw [← lintegral_const_mul' _ _ htop, ← Iio_inter_Ioi,
    ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun x ↦ ?_
  by_cases h : x < y
  · rw [indicator_of_mem (mem_Iio.2 h), riemannLiouvilleKernel, ite_eq_left h, mul_assoc]
  · rw [indicator_of_notMem (by simpa using h), riemannLiouvilleKernel, ite_eq_right h, zero_mul]

/-- **Hardy's inequality for Riemann–Liouville integrals** (Hardy–Littlewood–Pólya, Theorem 329):
for `p > 1`, `r > 0` and `f_r(x) = Γ(r)⁻¹ ∫₀ˣ (x - t)^(r - 1) f(t) dt`,
`∫₀^∞ (x^(-r) f_r(x))^p dx ≤ (Γ(1 - 1/p) / Γ(r + 1 - 1/p))^p ∫₀^∞ f^p`. -/
theorem hardy_riemannLiouville_le {p r : ℝ} (hp : 1 < p) (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ((ENNReal.ofReal (x ^ r))⁻¹ * (ENNReal.ofReal (Real.Gamma r))⁻¹ *
        ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (r - 1)) * f t) ^ p ≤
      ENNReal.ofReal ((Real.Gamma (1 - p⁻¹) / Real.Gamma (r + 1 - p⁻¹)) ^ p) *
        ∫⁻ x in Ioi 0, f x ^ p := by
  have hp1 : 0 < 1 - p⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hC : 0 < Real.Gamma (1 - p⁻¹) / Real.Gamma (r + 1 - p⁻¹) :=
    div_pos (Real.Gamma_pos_of_pos hp1) (Real.Gamma_pos_of_pos (by linarith))
  rw [← ENNReal.ofReal_rpow_of_pos hC, ← kernelConstant_riemannLiouvilleKernel hp hr]
  exact le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      congrArg (· ^ p) (setLIntegral_riemannLiouvilleKernel_mul hr hy f).symm)
    (lintegral_rpow_lintegral_kernel_le (measurable_uncurry_riemannLiouvilleKernel r)
      (fun _ _ _ hc _ hy ↦ riemannLiouvilleKernel_mul_mul r hc hy) hp.le hf)

/-- **Hardy's inequality for Riemann–Liouville integrals is strict** (Hardy–Littlewood–Pólya,
Theorem 329): for `p > 1`, `r > 0`, `f_r(x) = Γ(r)⁻¹ ∫₀ˣ (x - t)^(r - 1) f(t) dt` and
`0 < ∫₀^∞ f^p < ∞`,
`∫₀^∞ (x^(-r) f_r(x))^p dx < (Γ(1 - 1/p) / Γ(r + 1 - 1/p))^p ∫₀^∞ f^p`. -/
theorem hardy_riemannLiouville_lt {p r : ℝ} (hp : 1 < p) (hr : 0 < r) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤) :
    ∫⁻ x in Ioi 0, ((ENNReal.ofReal (x ^ r))⁻¹ * (ENNReal.ofReal (Real.Gamma r))⁻¹ *
        ∫⁻ t in Ioo 0 x, ENNReal.ofReal ((x - t) ^ (r - 1)) * f t) ^ p <
      ENNReal.ofReal ((Real.Gamma (1 - p⁻¹) / Real.Gamma (r + 1 - p⁻¹)) ^ p) *
        ∫⁻ x in Ioi 0, f x ^ p := by
  have hp1 : 0 < 1 - p⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp)
  have hC : 0 < Real.Gamma (1 - p⁻¹) / Real.Gamma (r + 1 - p⁻¹) :=
    div_pos (Real.Gamma_pos_of_pos hp1) (Real.Gamma_pos_of_pos (by linarith))
  have hk := kernelConstant_riemannLiouvilleKernel hp hr
  rw [← ENNReal.ofReal_rpow_of_pos hC, ← hk]
  exact lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      congrArg (· ^ p) (setLIntegral_riemannLiouvilleKernel_mul hr hy f).symm)
    (lintegral_rpow_lintegral_kernel_lt (measurable_uncurry_riemannLiouvilleKernel r)
      (fun _ _ _ hc _ hy ↦ riemannLiouvilleKernel_mul_mul r hc hy) hp
      (hk ▸ (ENNReal.ofReal_pos.2 hC).ne') (hk ▸ ENNReal.ofReal_ne_top) hf hf0 hf1)

end TauCeti
