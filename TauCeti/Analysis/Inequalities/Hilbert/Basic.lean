/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Inequalities.HomogeneousKernel.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.Analysis.SpecialFunctions.Integrals.Rational.Mellin
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.InvAdd
public import TauCeti.MeasureTheory.Measure.IntegerSlabs

/-!
# Hilbert's inequality for integrals and series

For conjugate exponents `p` and `q` and nonnegative functions `f`, `g` on `(0, ∞)`, Hilbert's
inequality is
`∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) dy dx ≤ π / sin (π / p) ‖f‖_p ‖g‖_q`,
and for nonnegative sequences `a`, `b` it is
`∑ₘ ∑ₙ aₘ bₙ / (m + n + 1) ≤ π / sin (π / p) ‖a‖_p ‖b‖_q`; in both the constant
`π / sin (π / p)` is best possible. All quantities are in `ℝ≥0∞`, so no integrability or
summability hypothesis is needed.

## Main results

* `TauCeti.kernelConstant_hilbert`: the Hilbert kernel `1 / (x + y)` has constant
  `∫₀^∞ x^(-1/p) / (1 + x) dx = π / sin (π / p)` for `p > 1`;
* `TauCeti.hilbert_lintegral_le`: Hilbert's inequality for integrals
  (Hardy–Littlewood–Pólya, Theorem 316);
* `TauCeti.hilbert_lintegral_lt`: the integral form is strict when `‖f‖_p` and `‖g‖_q` are finite
  and nonzero (Hardy–Littlewood–Pólya, Theorem 316);
* `TauCeti.hilbert_lintegral_sharp`: for every `c < π / sin (π / p)` there are measurable `f`, `g`
  with finite norms for which the bilinear form exceeds `c ‖f‖_p ‖g‖_q`
  (Hardy–Littlewood–Pólya, Theorem 317);
* `TauCeti.hilbert_tsum_le`: Hilbert's inequality for series with denominator `m + n + 1`
  (Hardy–Littlewood–Pólya, Theorem 323);
* `TauCeti.hilbert_tsum_lt`: the series form is strict for nonzero sequences with `∑ aₘ^p` and
  `∑ bₙ^q` finite (Hardy–Littlewood–Pólya, Theorems 315 and 323);
* `TauCeti.inv_natCast_add_add_one_lt_setLIntegral_Ioc`,
  `TauCeti.lintegral_stepOfSeq_mul_div_eq_tsum`, `TauCeti.tsum_tsum_mul_setLIntegral_Ioc_le`: the
  strict comparison of `1 / (m + n + 1)` with the integral of the kernel over a unit cell, and
  the integral form for step functions as a double series over the cells;
* `TauCeti.hilbert_tsum_rpow_le`: the Hilbert kernel with the same denominator has operator
  bound `π / sin (π / p)` at exponent `p`;
* `TauCeti.hilbert_tsum_sharp`: the constant `π / sin (π / p)` of the series form is best
  possible (Hardy–Littlewood–Pólya, Theorem 323).

## Method

The constant is Euler's second beta integral `TauCeti.integral_rpow_div_add` together with the
reflection formula, and the inequality is the bilinear form `TauCeti.lintegral_lintegral_kernel_le`
for kernels homogeneous of degree `-1`; it is strict by `TauCeti.lintegral_lintegral_kernel_lt`,
since the Hilbert kernel is positive and its constant is finite. For sharpness the test functions
are `x^(-1/p)` and `y^(-1/q)` on `[1, N]`: both norms raised to their exponents equal `log N`,
while the bilinear form is at least `π / sin (π / p) log N - p² - q²`, since the weighted column
integral of the kernel is `x^(-1/q) π / sin (π / p)`
(`TauCeti.lintegral_kernel_mul_rpow_neg_inv_eq`) and the parts of it over `(0, 1)` and `(N, ∞)`
are bounded explicitly.

The sharpness proof follows the truncated test functions of `CKMA.hilbert_integral_lower` and
`CKMA.hilbertConstant_le_of_hilbert_integral_le` in the file
`CKMA/Analysis/Inequalities/Hilbert.lean` of lean-CKMA (https://github.com/bjbraams/lean-CKMA),
recast in `ℝ≥0∞`; the column bound `rpow_mul_le_lintegral_hilbertTest` is the counterpart of the
truncated slice estimate `CKMA.Hilbert.ofReal_pi_div_sin_le_lintegral_Ioo` in the file
`CKMA/Analysis/Inequalities/Hilbert/Kernel.lean` of the same project.

For series (Hardy–Littlewood–Pólya, p. 234) the sequences become the step functions
`TauCeti.stepOfSeq`, equal to `aₘ` on `(m, m + 1]`; strict convexity of `t ↦ 1 / t` gives
`1 / (m + n + 1) < ∫ₘ^(m+1) ∫ₙ^(n+1) dy dx / (x + y)`, so the series is at most the integral
form for the step functions, whose norms are those of the sequences, and strictly below it when
some product `aₘ bₙ` is nonzero and the series is finite. Conversely, the integral form
for the test functions `x^(-1/p)`, `y^(-1/q)` on `[1, K]` is at most the series for
their values at the integers, whose norms raised to their exponents equal the harmonic number
`H_K ≤ 1 + log K`, which gives the sharpness of the series form.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorems 315, 316, 317 and 323, pp. 226 and 234.
* D. J. H. Garling, *Inequalities: A Journey into Linear Analysis*, Cambridge University Press,
  2007, §5.10 and Theorem 5.10.1, pp. 65–66.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The Hilbert kernel `(x, y) ↦ 1 / (x + y)` is jointly measurable. -/
private theorem measurable_hilbertKernel :
    Measurable (Function.uncurry fun x y : ℝ ↦ (ENNReal.ofReal (x + y))⁻¹) :=
  (measurable_fst.add measurable_snd).ennreal_ofReal.inv

/-- The Hilbert kernel `(x, y) ↦ 1 / (x + y)` is homogeneous of degree `-1`. -/
private theorem hilbertKernel_mul_mul {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    (ENNReal.ofReal (c * x + c * y))⁻¹ = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (x + y))⁻¹ := by
  rw [← mul_add, ENNReal.ofReal_mul hc,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]

/-- **The Hilbert constant**: for `p > 1` the kernel `1 / (x + y)` has constant
`∫₀^∞ x^(-1/p) / (1 + x) dx = π / sin (π / p)`. -/
theorem kernelConstant_hilbert {p : ℝ} (hp : 1 < p) :
    kernelConstant (fun x y ↦ (ENNReal.ofReal (x + y))⁻¹) p =
      ENNReal.ofReal (π / Real.sin (π / p)) := by
  have hp0 : 0 < p⁻¹ := inv_pos.2 (zero_lt_one.trans hp)
  have hp1 : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hval := integral_rpow_neg_div_add p⁻¹ 1 hp0 hp1 one_pos
  rw [Real.one_rpow, mul_one, ← div_eq_mul_inv] at hval
  have hint := integrableOn_rpow_neg_div_add p⁻¹ 1 hp0 hp1 one_pos
  rw [kernelConstant_def, ← hval, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 0 < x) ↦ by positivity)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by linarith), div_eq_mul_inv, mul_comm]

/-- **Hilbert's inequality for integrals** (Hardy–Littlewood–Pólya, Theorem 316): for conjugate
exponents `p` and `q`,
`∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) dy dx ≤ π / sin (π / p) ‖f‖_p ‖g‖_q`. -/
theorem hilbert_lintegral_le {p q : ℝ} (hpq : p.HolderConjugate q) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, f x * g y / ENNReal.ofReal (x + y) ≤
      ENNReal.ofReal (π / Real.sin (π / p)) * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  rw [← kernelConstant_hilbert hpq.lt]
  refine le_of_eq_of_le ?_ (lintegral_lintegral_kernel_le measurable_hilbertKernel
    (fun c x y hc _ _ ↦ hilbertKernel_mul_mul hc.le x y) hpq hf hg)
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- **Hilbert's inequality for integrals is strict** (Hardy–Littlewood–Pólya, Theorem 316): for
conjugate exponents `p` and `q` and `f`, `g` with `‖f‖_p` and `‖g‖_q` finite and nonzero,
`∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) dy dx < π / sin (π / p) ‖f‖_p ‖g‖_q`. -/
theorem hilbert_lintegral_lt {p q : ℝ} (hpq : p.HolderConjugate q) {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) (hg : AEMeasurable g (volume.restrict (Ioi 0)))
    (hf0 : ∫⁻ x in Ioi 0, f x ^ p ≠ 0) (hf1 : ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤)
    (hg0 : ∫⁻ y in Ioi 0, g y ^ q ≠ 0) (hg1 : ∫⁻ y in Ioi 0, g y ^ q ≠ ⊤) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, f x * g y / ENNReal.ofReal (x + y) <
      ENNReal.ofReal (π / Real.sin (π / p)) * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ *
        (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ := by
  rw [← kernelConstant_hilbert hpq.lt]
  refine lt_of_eq_of_lt ?_ (lintegral_lintegral_kernel_lt measurable_hilbertKernel
    (fun c x y hc _ _ ↦ hilbertKernel_mul_mul hc.le x y)
    hpq (kernelConstant_pos (measurable_hilbertKernel.comp measurable_prodMk_right)
      (fun _ _ ↦ ENNReal.inv_pos.2 ENNReal.ofReal_ne_top) p).ne'
    (kernelConstant_hilbert hpq.lt ▸ ENNReal.ofReal_ne_top) hf hg hf0 hf1 hg0 hg1)
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- The truncated power `x^(-r)` on `[1, N]`, the test function for the sharpness of Hilbert's
inequality. -/
private noncomputable def hilbertTest (N r : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc 1 N).indicator fun x ↦ ENNReal.ofReal (x ^ (-r))

private theorem measurable_hilbertTest (N r : ℝ) : Measurable (hilbertTest N r) :=
  (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Icc

/-- The `r`-th power of the test function `x^(-1/r)` on `[1, N]` is `x⁻¹` on `[1, N]`. -/
private theorem hilbertTest_inv_rpow (N : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun x ↦ hilbertTest N r⁻¹ x ^ r) = (Icc 1 N).indicator fun x ↦ ENNReal.ofReal x⁻¹ := by
  ext x
  by_cases hx : x ∈ Icc 1 N
  · have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    rw [hilbertTest, indicator_of_mem hx, indicator_of_mem hx,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le, ← Real.rpow_mul hx0.le, neg_mul,
      inv_mul_cancel₀ hr.ne', Real.rpow_neg_one]
  · rw [hilbertTest, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hr]

/-- The test function `x^(-1/r)` on `[1, N]` has `∫₀^∞ f^r = log N` (both sides vanish for
`N < 1`). -/
private theorem lintegral_hilbertTest_rpow {N r : ℝ} (hN : 0 ≤ N) (hr : 0 < r) :
    ∫⁻ x in Ioi 0, hilbertTest N r⁻¹ x ^ r = ENNReal.ofReal (Real.log N) := by
  rw [hilbertTest_inv_rpow N hr, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.2 fun _ (hx : _ ∈ Icc 1 N) ↦ zero_lt_one.trans_le hx.1]
  rcases lt_or_ge N 1 with hN1 | hN1
  · rw [Icc_eq_empty (not_le.2 hN1), Measure.restrict_empty, lintegral_zero_measure,
      ENNReal.ofReal_of_nonpos (Real.log_nonpos hN hN1.le)]
  rw [setLIntegral_Icc_ofReal_inv one_pos hN1, Real.log_one, sub_zero]

/-- The kernel bound behind the sharpness: for `x > 0` and `N > 0`, the weighted column integral
`x^(-1/q) π / sin (π / p)` of the Hilbert kernel exceeds the integral of `g(y) / (x + y)` for the
test function `g = y^(-1/q) 1_{[1, N]}` by at most `p / x + q N^(-1/q)`; for `x ≤ 0` the right
side is `∞`. -/
private theorem rpow_mul_le_lintegral_hilbertTest {p q : ℝ} (hpq : p.HolderConjugate q) {N : ℝ}
    (hN0 : 0 < N) (x : ℝ) :
    ENNReal.ofReal (x ^ (-q⁻¹)) * ENNReal.ofReal (π / Real.sin (π / p)) ≤
      (∫⁻ y in Ioi 0, hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y)) +
        (ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ + ENNReal.ofReal (q * N ^ (-q⁻¹))) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.inv_zero, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 hpq.pos).ne', top_add, add_top]
    exact le_top
  have hpq' : -q⁻¹ + 1 = p⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  have hleft : ∫⁻ y in Ioi 0, (Ioc 0 1).indicator (fun y ↦
      (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal (y ^ (-q⁻¹))) y =
      ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ := by
    rw [setLIntegral_indicator measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hx).ne'),
      ← setLIntegral_congr Ioo_ae_eq_Ioc,
      lintegral_ofReal_rpow_Ioo (by linarith [hpq.inv_pos]) zero_le_one,
      Real.one_rpow, hpq', one_div, inv_inv, mul_comm]
  have hright : ∫⁻ y in Ioi 0, (Ioi N).indicator (fun y ↦ ENNReal.ofReal (y ^ (-q⁻¹ - 1))) y =
      ENNReal.ofReal (q * N ^ (-q⁻¹)) := by
    rw [setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hN0.le),
      lintegral_ofReal_rpow_Ioi_of_lt (by linarith [hpq.symm.inv_pos]) hN0, sub_add_cancel,
      neg_div_neg_eq, div_inv_eq_mul, mul_comm]
  set A : ℝ → ℝ≥0∞ := (Ioc 0 1).indicator fun y ↦
    (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal (y ^ (-q⁻¹)) with hAdef
  set B : ℝ → ℝ≥0∞ := (Ioi N).indicator fun y ↦ ENNReal.ofReal (y ^ (-q⁻¹ - 1)) with hBdef
  have hA : Measurable A :=
    (measurable_const.mul (measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioc
  have hB : Measurable B := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioi
  calc _ = ∫⁻ y in Ioi 0, (ENNReal.ofReal (x + y))⁻¹ * ENNReal.ofReal (y ^ (-q⁻¹)) := by
        rw [← kernelConstant_hilbert hpq.lt]
        exact (lintegral_kernel_mul_rpow_neg_inv_eq (K := fun x y ↦ (ENNReal.ofReal (x + y))⁻¹)
          (fun c x y hc _ _ ↦ hilbertKernel_mul_mul hc.le x y) hpq hx).symm
    _ ≤ ∫⁻ y in Ioi 0, hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y) + (A y + B y) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rcases le_or_gt y 1 with h1 | h1
        · calc _ ≤ (ENNReal.ofReal x)⁻¹ * ENNReal.ofReal (y ^ (-q⁻¹)) :=
                mul_le_mul_left (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by linarith))) _
            _ = A y := by rw [hAdef, indicator_of_mem (mem_Ioc.2 ⟨hy, h1⟩)]
            _ ≤ _ := le_add_left le_self_add
        rcases le_or_gt y N with h2 | h2
        · refine le_add_right (le_of_eq ?_)
          rw [hilbertTest, indicator_of_mem (mem_Icc.2 ⟨h1.le, h2⟩), div_eq_mul_inv, mul_comm]
        · calc _ ≤ (ENNReal.ofReal y)⁻¹ * ENNReal.ofReal (y ^ (-q⁻¹)) :=
                mul_le_mul_left (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by linarith))) _
            _ = B y := by
              rw [hBdef, indicator_of_mem h2, ENNReal.ofReal_rpow_sub_one hy, mul_comm]
            _ ≤ _ := le_add_left le_add_self
    _ = _ := by
        have h := lintegral_add_right (μ := volume.restrict (Ioi 0))
          (fun y ↦ hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y)) (hA.add hB)
        simp only [Pi.add_apply] at h
        rw [h, lintegral_add_left hA, hleft, hright]

/-- The integral over `(0, ∞)` against the test function `x^(-1/p) 1_{[1, N]}` is the integral
over `[1, N]` against `x^(-1/p)`. -/
private theorem setLIntegral_Ioi_hilbertTest_mul (N r : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, hilbertTest N r x * h x = ∫⁻ x in Icc 1 N, ENNReal.ofReal (x ^ (-r)) * h x := by
  simp_rw [hilbertTest, ← indicator_mul_left]
  rw [setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.2 fun _ (hx : _ ∈ Icc 1 N) ↦ zero_lt_one.trans_le hx.1]

/-- The error terms of the sharpness proof:
`∫₁^N x^(-1/p) (p / x + q N^(-1/q)) dx ≤ p² + q²` (the left side vanishes for `N < 1`). -/
private theorem lintegral_hilbertTest_error_le {p q : ℝ} (hpq : p.HolderConjugate q) (N : ℝ) :
    ∫⁻ x in Ioi 0, hilbertTest N p⁻¹ x *
        (ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ + ENNReal.ofReal (q * N ^ (-q⁻¹))) ≤
      ENNReal.ofReal p * ENNReal.ofReal p + ENNReal.ofReal (q * q) := by
  rw [setLIntegral_Ioi_hilbertTest_mul]
  rcases le_or_gt N 0 with hN | hN0
  · rw [Icc_eq_empty (not_le.2 (by linarith)), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  have hp := hpq.inv_pos
  have hq := hpq.symm.inv_pos
  have hpq' : -p⁻¹ + 1 = q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  have h1 : ∫⁻ x in Icc 1 N, ENNReal.ofReal (x ^ (-p⁻¹ - 1)) ≤ ENNReal.ofReal p := by
    calc _ ≤ ∫⁻ x in Ici 1, ENNReal.ofReal (x ^ (-p⁻¹ - 1)) :=
          lintegral_mono_set Icc_subset_Ici_self
      _ = _ := by
        rw [← setLIntegral_congr Ioi_ae_eq_Ici, lintegral_ofReal_rpow_Ioi_of_lt (by linarith)
          one_pos, Real.one_rpow, sub_add_cancel, neg_div_neg_eq, one_div, inv_inv]
  have h2 : ∫⁻ x in Icc 1 N, ENNReal.ofReal (x ^ (-p⁻¹)) ≤ ENNReal.ofReal (N ^ q⁻¹ / q⁻¹) := by
    calc _ ≤ ∫⁻ x in Ioc 0 N, ENNReal.ofReal (x ^ (-p⁻¹)) :=
          lintegral_mono_set fun x (hx : x ∈ Icc 1 N) ↦ ⟨zero_lt_one.trans_le hx.1, hx.2⟩
      _ = _ := by
        rw [← setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo (by linarith) hN0.le,
          hpq']
  have h3 : ENNReal.ofReal (q * N ^ (-q⁻¹)) * ENNReal.ofReal (N ^ q⁻¹ / q⁻¹) =
      ENNReal.ofReal (q * q) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hpq.symm.nonneg (by positivity)), Real.rpow_neg hN0.le]
    congr 1
    have : 0 < N ^ q⁻¹ := by positivity
    field_simp
  calc _ = ∫⁻ x in Icc 1 N, ENNReal.ofReal p * ENNReal.ofReal (x ^ (-p⁻¹ - 1)) +
        ENNReal.ofReal (q * N ^ (-q⁻¹)) * ENNReal.ofReal (x ^ (-p⁻¹)) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        have hx0 : 0 < x := zero_lt_one.trans_le hx.1
        rw [ENNReal.ofReal_rpow_sub_one hx0]
        ring
    _ = ENNReal.ofReal p * (∫⁻ x in Icc 1 N, ENNReal.ofReal (x ^ (-p⁻¹ - 1))) +
        ENNReal.ofReal (q * N ^ (-q⁻¹)) * ∫⁻ x in Icc 1 N, ENNReal.ofReal (x ^ (-p⁻¹)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ _ := add_le_add (mul_le_mul_right h1 _) ((mul_le_mul_right h2 _).trans_eq h3)

/-- The lower bound on the bilinear form of the test functions: for `N ≥ 0`,
`π / sin (π / p) log N ≤ ∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) dy dx + p² + q²`. -/
private theorem lintegral_hilbertTest_lower {p q : ℝ} (hpq : p.HolderConjugate q) {N : ℝ}
    (hN : 0 ≤ N) :
    ENNReal.ofReal (π / Real.sin (π / p)) * ENNReal.ofReal (Real.log N) ≤
      (∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
        hilbertTest N p⁻¹ x * hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y)) +
        (ENNReal.ofReal p * ENNReal.ofReal p + ENNReal.ofReal (q * q)) := by
  rcases lt_or_ge N 1 with hN1 | hN1
  · rw [ENNReal.ofReal_of_nonpos (Real.log_nonpos hN hN1.le), mul_zero]
    exact zero_le
  have hft (x : ℝ) : hilbertTest N p⁻¹ x ≠ ⊤ := by
    rw [hilbertTest]
    by_cases hx : x ∈ Icc 1 N
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hx]
      exact ENNReal.zero_ne_top
  calc _ = ∫⁻ x in Ioi 0, hilbertTest N p⁻¹ x *
        (ENNReal.ofReal (x ^ (-q⁻¹)) * ENNReal.ofReal (π / Real.sin (π / p))) := by
        have hlog : ∫⁻ x in Icc 1 N, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (Real.log N) := by
          rw [setLIntegral_Icc_ofReal_inv one_pos hN1, Real.log_one, sub_zero]
        rw [setLIntegral_Ioi_hilbertTest_mul, mul_comm, ← hlog,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_rpow_add (zero_lt_one.trans_le hx.1), ← neg_add,
          hpq.inv_add_inv_eq_one, Real.rpow_neg_one]
    _ ≤ ∫⁻ x in Ioi 0, hilbertTest N p⁻¹ x *
        ((∫⁻ y in Ioi 0, hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y)) +
          (ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ + ENNReal.ofReal (q * N ^ (-q⁻¹)))) :=
        setLIntegral_mono' measurableSet_Ioi fun x _ ↦
          mul_le_mul_right (rpow_mul_le_lintegral_hilbertTest hpq (zero_lt_one.trans_le hN1) x) _
    _ = (∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
          hilbertTest N p⁻¹ x * hilbertTest N q⁻¹ y / ENNReal.ofReal (x + y)) +
        ∫⁻ x in Ioi 0, hilbertTest N p⁻¹ x *
          (ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ + ENNReal.ofReal (q * N ^ (-q⁻¹))) := by
        have hm : Measurable fun x ↦ hilbertTest N p⁻¹ x *
            (ENNReal.ofReal p * (ENNReal.ofReal x)⁻¹ + ENNReal.ofReal (q * N ^ (-q⁻¹))) :=
          (measurable_hilbertTest _ _).mul (by fun_prop)
        rw [← lintegral_add_right _ hm]
        refine lintegral_congr fun x ↦ ?_
        rw [mul_add]
        congr 1
        simp_rw [mul_div_assoc]
        rw [lintegral_const_mul' _ _ (hft x)]
    _ ≤ _ := add_le_add_right (lintegral_hilbertTest_error_le hpq N) _

/-- **The constant of Hilbert's inequality is best possible** (Hardy–Littlewood–Pólya,
Theorem 317): for conjugate exponents `p` and `q` and every `c < π / sin (π / p)` there are
measurable `f`, `g` with `∫₀^∞ f^p` and `∫₀^∞ g^q` finite such that
`c ‖f‖_p ‖g‖_q < ∫₀^∞ ∫₀^∞ f(x) g(y) / (x + y) dy dx`. -/
theorem hilbert_lintegral_sharp {p q : ℝ} (hpq : p.HolderConjugate q) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (π / Real.sin (π / p))) :
    ∃ f g : ℝ → ℝ≥0∞, Measurable f ∧ Measurable g ∧
      ∫⁻ x in Ioi 0, f x ^ p ≠ ⊤ ∧ ∫⁻ y in Ioi 0, g y ^ q ≠ ⊤ ∧
      c * (∫⁻ x in Ioi 0, f x ^ p) ^ p⁻¹ * (∫⁻ y in Ioi 0, g y ^ q) ^ q⁻¹ <
        ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, f x * g y / ENNReal.ofReal (x + y) := by
  set k := ENNReal.ofReal (π / Real.sin (π / p))
  set E := ENNReal.ofReal p * ENNReal.ofReal p + ENNReal.ofReal (q * q)
  have hE : E ≠ ⊤ := by finiteness
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (tsub_pos_iff_lt.2 hc).ne' hE
  have hlt : c * n + E < k * n :=
    calc c * n + E < c * n + n * (k - c) :=
          ENNReal.add_lt_add_left
            (ENNReal.mul_ne_top (ne_top_of_lt hc) (ENNReal.natCast_ne_top n)) hn
      _ = k * n := by rw [mul_comm (n : ℝ≥0∞), ← add_mul, add_tsub_cancel_of_le hc.le]
  have hN : 0 ≤ Real.exp n := (Real.exp_pos _).le
  have hL : ENNReal.ofReal (Real.log (Real.exp n)) = n := by
    rw [Real.log_exp, ENNReal.ofReal_natCast]
  have hfp := lintegral_hilbertTest_rpow hN hpq.pos
  have hgq := lintegral_hilbertTest_rpow hN hpq.symm.pos
  refine ⟨hilbertTest (Real.exp n) p⁻¹, hilbertTest (Real.exp n) q⁻¹, measurable_hilbertTest _ _,
    measurable_hilbertTest _ _, hfp ▸ ENNReal.ofReal_ne_top, hgq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hfp, hgq, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
    hpq.inv_add_inv_eq_one, ENNReal.rpow_one, hL]
  by_contra! h
  have hlow := lintegral_hilbertTest_lower hpq hN
  rw [hL] at hlow
  exact (hlow.trans (add_le_add_left h _)).not_gt hlt

/-! ### Hilbert's inequality for series -/

/-- **The strict cell bound for the Hilbert kernel** (Hardy–Littlewood–Pólya, p. 234): by strict
convexity of `t ↦ t⁻¹`, `(m + n + 1)⁻¹ < ∫ₘ^(m+1) ∫ₙ^(n+1) (x + y)⁻¹ dy dx` for all `m n : ℕ`. -/
theorem inv_natCast_add_add_one_lt_setLIntegral_Ioc (m n : ℕ) :
    ((m : ℝ≥0∞) + n + 1)⁻¹ < ∫⁻ x in Ioc (m : ℝ) (m + 1),
      ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ := by
  have hmn : (m : ℝ≥0∞) + n + 1 = ENNReal.ofReal (n + 2⁻¹ + m + 2⁻¹) :=
    calc (m : ℝ≥0∞) + n + 1 = ENNReal.ofReal (m + n + 1) := by
          exact_mod_cast (ENNReal.ofReal_natCast (m + n + 1)).symm
      _ = _ := by ring_nf
  rw [hmn]
  refine (inv_ofReal_lt_setLIntegral_Ioc (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m),
    (n.cast_nonneg : (0 : ℝ) ≤ n)])).trans_le
    (setLIntegral_mono' measurableSet_Ioc fun x _ ↦ ?_)
  calc (ENNReal.ofReal (n + 2⁻¹ + x))⁻¹ = (ENNReal.ofReal (x + n + 2⁻¹))⁻¹ := by ring_nf
    _ ≤ _ := inv_ofReal_le_setLIntegral_Ioc _ _

/-- The bilinear form of Hilbert's kernel on the step functions `TauCeti.stepOfSeq a` and
`TauCeti.stepOfSeq b` is the double series of `aₘ bₙ` times the integral of the kernel over the
cell `(m, m + 1] × (n, n + 1]`. -/
theorem lintegral_stepOfSeq_mul_div_eq_tsum (a b : ℕ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, stepOfSeq a x * stepOfSeq b y / ENNReal.ofReal (x + y) =
      ∑' m : ℕ, ∑' n : ℕ, a m * b n * ∫⁻ x in Ioc (m : ℝ) (m + 1),
        ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ := by
  rw [setLIntegral_Ioi_eq_tsum_Ioc]
  refine tsum_congr fun m ↦ ?_
  have hK (n : ℕ) : Measurable fun x ↦ ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ :=
    measurable_hilbertKernel.lintegral_prod_right'
  calc _ = ∫⁻ x in Ioc (m : ℝ) (m + 1), ∑' n : ℕ,
        a m * b n * ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ :=
        setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          rw [setLIntegral_Ioi_eq_tsum_Ioc]
          refine tsum_congr fun n ↦ ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          rw [stepOfSeq_of_mem hx, stepOfSeq_of_mem hy, div_eq_mul_inv]
    _ = ∑' n : ℕ, ∫⁻ x in Ioc (m : ℝ) (m + 1),
        a m * b n * ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ :=
        lintegral_tsum fun n ↦ ((hK n).const_mul _).aemeasurable
    _ = _ := tsum_congr fun n ↦ lintegral_const_mul _ (hK n)

/-- Hilbert's inequality for integrals, applied to step functions: for conjugate exponents `p`
and `q`, the double series of `aₘ bₙ` times the integral of `(x + y)⁻¹` over the cell
`(m, m + 1] × (n, n + 1]` is at most `π / sin (π / p) ‖a‖_p ‖b‖_q`. -/
theorem tsum_tsum_mul_setLIntegral_Ioc_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (a b : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑' n : ℕ, a m * b n * ∫⁻ x in Ioc (m : ℝ) (m + 1),
        ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ ≤
      ENNReal.ofReal (π / Real.sin (π / p)) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  rw [← setLIntegral_Ioi_stepOfSeq a (· ^ p), ← setLIntegral_Ioi_stepOfSeq b (· ^ q),
    ← lintegral_stepOfSeq_mul_div_eq_tsum]
  exact hilbert_lintegral_le hpq (measurable_stepOfSeq a).aemeasurable
    (measurable_stepOfSeq b).aemeasurable

/-- Each term `aₘ bₙ / (m + n + 1)` of Hilbert's double series is at most `aₘ bₙ` times the
integral of `(x + y)⁻¹` over the cell `(m, m + 1] × (n, n + 1]`. -/
private theorem mul_div_natCast_add_add_one_le (a b : ℕ → ℝ≥0∞) (m n : ℕ) :
    a m * b n / ((m : ℝ≥0∞) + n + 1) ≤ a m * b n * ∫⁻ x in Ioc (m : ℝ) (m + 1),
      ∫⁻ y in Ioc (n : ℝ) (n + 1), (ENNReal.ofReal (x + y))⁻¹ := by
  rw [div_eq_mul_inv]
  exact mul_le_mul_right (inv_natCast_add_add_one_lt_setLIntegral_Ioc m n).le _

/-- **Hilbert's inequality for series** (Hardy–Littlewood–Pólya, Theorem 323): for conjugate
exponents `p` and `q`,
`∑ₘ ∑ₙ aₘ bₙ / (m + n + 1) ≤ π / sin (π / p) ‖a‖_p ‖b‖_q`. -/
theorem hilbert_tsum_le {p q : ℝ} (hpq : p.HolderConjugate q) (a b : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ≥0∞) + n + 1) ≤
      ENNReal.ofReal (π / Real.sin (π / p)) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ :=
  (tsum_le_tsum fun m ↦ tsum_le_tsum fun n ↦ mul_div_natCast_add_add_one_le a b m n).trans
    (tsum_tsum_mul_setLIntegral_Ioc_le hpq a b)

/-- **Hilbert's inequality for series is strict** (Hardy–Littlewood–Pólya, Theorems 315 and
323): for conjugate exponents `p` and `q` and nonzero sequences `a`, `b` with `∑ aₘ^p` and
`∑ bₙ^q` finite,
`∑ₘ ∑ₙ aₘ bₙ / (m + n + 1) < π / sin (π / p) ‖a‖_p ‖b‖_q`. -/
theorem hilbert_tsum_lt {p q : ℝ} (hpq : p.HolderConjugate q) {a b : ℕ → ℝ≥0∞}
    (ha : ∑' m, a m ^ p ≠ ⊤) (hb : ∑' n, b n ^ q ≠ ⊤) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ≥0∞) + n + 1) <
      ENNReal.ofReal (π / Real.sin (π / p)) * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 ha0
  obtain ⟨n₀, hn₀⟩ := Function.ne_iff.1 hb0
  have ham : a m₀ ≠ ⊤ :=
    (ENNReal.rpow_eq_top_iff_of_pos hpq.pos).not.1 (ne_top_of_tsum_ne_top ha m₀)
  have hbn : b n₀ ≠ ⊤ :=
    (ENNReal.rpow_eq_top_iff_of_pos hpq.symm.pos).not.1 (ne_top_of_tsum_ne_top hb n₀)
  have hS := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hpq.inv_nonneg ha))
    (ENNReal.rpow_ne_top_of_nonneg hpq.symm.inv_nonneg hb)) (hilbert_tsum_le hpq a b)
  refine lt_of_lt_of_le ?_ (tsum_tsum_mul_setLIntegral_Ioc_le hpq a b)
  refine ENNReal.tsum_lt_tsum (i := m₀) hS
    (fun m ↦ tsum_le_tsum fun n ↦ mul_div_natCast_add_add_one_le a b m n) ?_
  refine ENNReal.tsum_lt_tsum (i := n₀) (ne_top_of_tsum_ne_top hS m₀)
    (fun n ↦ mul_div_natCast_add_add_one_le a b m₀ n) ?_
  rw [div_eq_mul_inv]
  exact ENNReal.mul_lt_mul_right (mul_ne_zero hm₀ hn₀) (ENNReal.mul_ne_top ham hbn)
    (inv_natCast_add_add_one_lt_setLIntegral_Ioc m₀ n₀)

/-- **The Hilbert series operator bound.** For `p > 1`, the sequence
`n ↦ ∑' m, a m / (m + n + 1)` has its sum of `p`-th powers bounded by
`(π / sin (π / p)) ^ p * ∑' m, a m ^ p`. -/
theorem hilbert_tsum_rpow_le {p : ℝ} (hp : 1 < p) (a : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (∑' m : ℕ, a m / ((m : ℝ≥0∞) + n + 1)) ^ p ≤
      ENNReal.ofReal (π / Real.sin (π / p)) ^ p * ∑' m, a m ^ p := by
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  simp only [div_eq_mul_inv, mul_comm (a _)]
  refine ENNReal.tsum_rpow_tsum_mul_le_of_forall_tsum_tsum_mul_le hpq fun b _ ↦ ?_
  simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hilbert_tsum_le hpq a b

/-- On the cell `[m, m + 1)` the test function `x^(-r)` on `[1, N]` is at most its value at `m`. -/
private theorem hilbertTest_le_of_mem_Ico {N r x : ℝ} {m : ℕ} (hr : 0 ≤ r)
    (hx : x ∈ Ico (m : ℝ) (m + 1)) : hilbertTest N r x ≤ hilbertTest N r m := by
  by_cases hxN : x ∈ Icc 1 N
  · have hm : (1 : ℝ) ≤ m := by
      have : (0 : ℝ) < m := by linarith [hxN.1, hx.2]
      exact Nat.one_le_cast.2 (Nat.cast_pos.1 this)
    rw [hilbertTest, indicator_of_mem hxN, indicator_of_mem (mem_Icc.2 ⟨hm, hx.1.trans hxN.2⟩)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by linarith) hx.1 (neg_nonpos.2 hr))
  · rw [hilbertTest, indicator_of_notMem hxN]
    exact zero_le

/-- The bilinear form of the test functions is at most the double series of their values at the
integers `m + 1`, `n + 1`. -/
private theorem lintegral_hilbertTest_le_tsum (N r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0, hilbertTest N r x * hilbertTest N s y / ENNReal.ofReal (x + y) ≤
      ∑' m : ℕ, ∑' n : ℕ,
        hilbertTest N r (m + 1) * hilbertTest N s (n + 1) / ((m : ℝ≥0∞) + n + 1) := by
  have h0 (r : ℝ) : hilbertTest N r 0 = 0 :=
    indicator_of_notMem (fun h : (0 : ℝ) ∈ Icc 1 N ↦ by linarith [h.1]) _
  calc _ ≤ ∑' m : ℕ, ∑' n : ℕ,
        hilbertTest N r m * hilbertTest N s n / ENNReal.ofReal (m + n) := by
        refine (setLIntegral_Ioi_eq_tsum_Ico _).trans_le (tsum_le_tsum fun m ↦ ?_)
        calc _ ≤ ∫⁻ _ in Ico (m : ℝ) (m + 1), ∑' n : ℕ,
              hilbertTest N r m * hilbertTest N s n / ENNReal.ofReal (m + n) :=
            setLIntegral_mono' measurableSet_Ico fun x hx ↦
              (setLIntegral_Ioi_eq_tsum_Ico _).trans_le (tsum_le_tsum fun n ↦
                (setLIntegral_mono' measurableSet_Ico fun y hy ↦ ENNReal.div_le_div
                  (mul_le_mul' (hilbertTest_le_of_mem_Ico hr hx) (hilbertTest_le_of_mem_Ico hs hy))
                  (ENNReal.ofReal_le_ofReal (add_le_add hx.1 hy.1))).trans_eq
                  (setLIntegral_Ico_add_one_const _ _))
          _ = _ := setLIntegral_Ico_add_one_const _ _
    _ = ∑' m : ℕ, ∑' n : ℕ, hilbertTest N r (m + 1) * hilbertTest N s (n + 1) /
          ENNReal.ofReal (m + n + 2) := by
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp only [Nat.cast_zero, h0, zero_mul, ENNReal.zero_div, tsum_zero, zero_add]
        refine tsum_congr fun m ↦ ?_
        rw [tsum_eq_zero_add' CompleteLattice.summable]
        simp only [Nat.cast_zero, h0, mul_zero, ENNReal.zero_div, zero_add]
        refine tsum_congr fun n ↦ ?_
        push_cast
        ring_nf
    _ ≤ _ := by
        refine tsum_le_tsum fun m ↦ tsum_le_tsum fun n ↦ ENNReal.div_le_div_left ?_ _
        have hmn : (m : ℝ≥0∞) + n + 1 = ENNReal.ofReal (m + n + 1) := by
          exact_mod_cast (ENNReal.ofReal_natCast (m + n + 1)).symm
        rw [hmn]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The `r`-th powers of the test sequence `(m + 1)^(-1/r)` for `m + 1 ≤ K` sum to the harmonic
number `H_K`. -/
private theorem tsum_hilbertTest_rpow (K : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑' m : ℕ, hilbertTest K r⁻¹ (m + 1) ^ r = ENNReal.ofReal (harmonic K : ℝ) := by
  have h (x : ℝ) := congrFun (hilbertTest_inv_rpow (K : ℝ) hr) x
  simp only [h]
  rw [tsum_eq_sum (s := Finset.range K) fun m hm ↦ indicator_of_notMem (fun hK ↦ ?_) _]
  · rw [Finset.sum_congr rfl fun m hm ↦ indicator_of_mem (mem_Icc.2
        ⟨le_add_of_nonneg_left m.cast_nonneg, by exact_mod_cast Finset.mem_range.1 hm⟩) _,
      ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Nat.cast_add_one, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_one]
  · have : (K : ℝ) ≤ m := by exact_mod_cast not_lt.1 (Finset.mem_range.not.1 hm)
    linarith [hK.2]

/-- **The constant of Hilbert's inequality for series is best possible**
(Hardy–Littlewood–Pólya, Theorem 323 and p. 234): for conjugate exponents `p` and `q` and every
`c < π / sin (π / p)` there are sequences `a`, `b` with `∑ aₘ^p` and `∑ bₙ^q` finite such that
`c ‖a‖_p ‖b‖_q < ∑ₘ ∑ₙ aₘ bₙ / (m + n + 1)`. -/
theorem hilbert_tsum_sharp {p q : ℝ} (hpq : p.HolderConjugate q) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (π / Real.sin (π / p))) :
    ∃ a b : ℕ → ℝ≥0∞, ∑' m, a m ^ p ≠ ⊤ ∧ ∑' n, b n ^ q ≠ ⊤ ∧
      c * (∑' m, a m ^ p) ^ p⁻¹ * (∑' n, b n ^ q) ^ q⁻¹ <
        ∑' m : ℕ, ∑' n : ℕ, a m * b n / ((m : ℝ≥0∞) + n + 1) := by
  set k := ENNReal.ofReal (π / Real.sin (π / p))
  set E := ENNReal.ofReal p * ENNReal.ofReal p + ENNReal.ofReal (q * q)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (tsub_pos_iff_lt.2 hc).ne'
    (by finiteness : k + E ≠ ⊤)
  set K := ⌈Real.exp n⌉₊
  set H := ENNReal.ofReal (harmonic K : ℝ)
  have hnH : (n : ℝ≥0∞) ≤ H := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (log_add_one_le_harmonic K))
    rw [Real.le_log_iff_exp_le (by positivity)]
    push_cast
    linarith [Nat.le_ceil (Real.exp n)]
  have hHt : H ≠ ⊤ := ENNReal.ofReal_ne_top
  have hHlog : H ≤ 1 + ENNReal.ofReal (Real.log K) :=
    (ENNReal.ofReal_le_ofReal (harmonic_le_one_add_log K)).trans
      (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_one]))
  have hfp := tsum_hilbertTest_rpow K hpq.pos
  have hgq := tsum_hilbertTest_rpow K hpq.symm.pos
  refine ⟨fun m ↦ hilbertTest K p⁻¹ (m + 1), fun n ↦ hilbertTest K q⁻¹ (n + 1),
    hfp ▸ ENNReal.ofReal_ne_top, hgq ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hfp, hgq, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg,
    hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  by_contra! h
  have hlt : c * H + (k + E) < k * H :=
    calc c * H + (k + E) < c * H + n * (k - c) :=
          ENNReal.add_lt_add_left (ENNReal.mul_ne_top (ne_top_of_lt hc) hHt) hn
      _ ≤ c * H + H * (k - c) := by gcongr
      _ = k * H := by rw [mul_comm H, ← add_mul, add_tsub_cancel_of_le hc.le]
  have hle : k * H ≤ c * H + (k + E) :=
    calc k * H ≤ k * (1 + ENNReal.ofReal (Real.log K)) := by gcongr
      _ = k + k * ENNReal.ofReal (Real.log K) := by ring
      _ ≤ k + (c * H + E) := by
          gcongr
          exact (lintegral_hilbertTest_lower hpq K.cast_nonneg).trans (add_le_add_left
            ((lintegral_hilbertTest_le_tsum _ _ _ hpq.inv_nonneg hpq.symm.inv_nonneg).trans h) _)
      _ = c * H + (k + E) := by ring
  exact hlt.not_ge hle

end TauCeti
