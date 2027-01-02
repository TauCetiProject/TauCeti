/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Erf.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Mellin
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Growth
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Recurrences
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Weighted integrals of Weber's parabolic cylinder function

This file evaluates three integrals of `U(a, t)` over the positive half-line, DLMF
12.12.1–12.12.3:

* `∫₀^∞ e^{−t²/4} t^{μ−1} U(a, t) dt = √π 2^{−(μ+a+½)/2} Γ(μ) / Γ((μ+a+3/2)/2)` for `Re μ > 0`;
* `∫₀^∞ e^{−3t²/4} t^{−a−3/2} U(a, t) dt = 2^{¼+a/2} Γ(−a−½) cos(π(a/4 + ⅛))` for `Re a < −½`;
* `∫₀^∞ e^{−t²/4} t^{−a−½} U(a, t) / (x² + t²) dt = √(π/2) Γ(½−a) x^{−a−3/2} e^{x²/4} U(−a, x)`
  for `Re a < ½` and `x > 0`.

All three are integrals `∫₀^∞ w(t) t^{μ−1} U(a, t) dt` with a bounded weight `w`. Such an integral
converges absolutely for every `a` and every `μ` with `Re μ > 0`, and is holomorphic in `(a, μ)`,
because `U(a, t)` is `O((1 + t)ⁿ e^{−t²/4})` on the half-line, locally uniformly in `a`
(`TauCeti.exists_norm_parabolicCylinderU_ofReal_le`).

Where the Laplace form DLMF 12.5.1 of `U` converges, Fubini's theorem and the substitution
`s = t r` in the Laplace integral reduce each integral to a Beta integral, to Stieltjes integrals
of `r^{−α}`, or to the Laplace form of `U(−a, x)`. The identity theorem in `a` then gives the
stated range.

## Main results

* `TauCeti.integrableOn_mul_cpow_mul_parabolicCylinderU` and
  `TauCeti.analyticOnNhd_integral_mul_cpow_mul_parabolicCylinderU`: convergence and joint
  holomorphy of the integrals with a bounded weight.
* `TauCeti.integral_exp_mul_cpow_mul_parabolicCylinderU`: DLMF 12.12.1.
* `TauCeti.integral_exp_three_mul_cpow_mul_parabolicCylinderU`: DLMF 12.12.2.
* `TauCeti.integral_exp_mul_cpow_mul_parabolicCylinderU_div`: DLMF 12.12.3.

The absolute convergence of the three integrals is stated in the corresponding `integrableOn`
theorems.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.12](https://dlmf.nist.gov/12.12),
  equations 12.12.1–12.12.3.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.5, p. 330.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

namespace TauCeti

/-! ### Weighted integrals of `U` -/

/-- An integrable majorant of `t^{μ−1} U(a, t)`, uniform for `(a, μ)` near `(a₀, μ₀)`. -/
private theorem exists_integrableOn_norm_cpow_mul_parabolicCylinderU_le (a₀ : ℂ) {μ₀ : ℂ}
    (hμ₀ : 0 < μ₀.re) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (a₀, μ₀),
      ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ (p.2 - 1) * parabolicCylinderU p.1 t‖ ≤ g t := by
  obtain ⟨C, n, hC⟩ := exists_norm_parabolicCylinderU_ofReal_le a₀
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_between hμ₀
  set A := n.factorial / (1 / 8 / 2 : ℝ) ^ n * Real.exp (1 / 8)
  set K := C * A
  have hint {σ : ℝ} (hσ : 0 < σ) :
      IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-(1 / 8) * t ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) (by linarith)
  refine ⟨fun t => K * (t ^ (σ₁ - 1) * Real.exp (-(1 / 8) * t ^ 2) +
    t ^ (μ₀.re + 1 - 1) * Real.exp (-(1 / 8) * t ^ 2)),
    ((hint hσ₁).add (hint (by linarith))).const_mul K, ?_⟩
  have hre : ∀ᶠ p : ℂ × ℂ in 𝓝 (a₀, μ₀), p.2.re ∈ Ioo σ₁ (μ₀.re + 1) :=
    (by fun_prop : Continuous fun p : ℂ × ℂ => p.2.re).continuousAt.eventually_mem
      (Ioo_mem_nhds hσ₁' (lt_add_one _))
  filter_upwards [continuousAt_fst.eventually hC, hre] with p hp hre t ht
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hp 0 le_rfl)
    simpa using h
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, ← add_mul]
  calc t ^ (p.2.re - 1) * ‖parabolicCylinderU p.1 t‖
      ≤ (t ^ (σ₁ - 1) + t ^ (μ₀.re + 1 - 1)) *
          (C * (A * Real.exp (-(1 / 8) * t ^ 2))) := by
        gcongr
        · exact Real.rpow_le_rpow_add_rpow_of_mem_Icc ht
            ⟨by linarith [hre.1], by linarith [hre.2]⟩
        · refine (hp t ht.le).trans ?_
          rw [show -t ^ 2 / 4 = -(1 / 8) * t ^ 2 + -(1 / 8) * t ^ 2 by ring, Real.exp_add,
            mul_assoc, ← mul_assoc ((1 + t) ^ n)]
          gcongr
          exact one_add_pow_mul_exp_neg_mul_sq_le (by norm_num) n
    _ = _ := by ring

variable {w : ℝ → ℂ} {M : ℝ}

/-- For a bounded measurable weight `w` and `Re μ > 0`, the integrand `w(t) t^{μ−1} U(a, t)` is
integrable on `(0, ∞)`, for every complex `a`. -/
theorem integrableOn_mul_cpow_mul_parabolicCylinderU
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖w t‖ ≤ M) (a : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    IntegrableOn (fun t : ℝ => w t * (t : ℂ) ^ (μ - 1) * parabolicCylinderU a t) (Ioi 0) := by
  obtain ⟨g, hg, hle⟩ := exists_integrableOn_norm_cpow_mul_parabolicCylinderU_le a hμ
  simp only [mul_assoc]
  refine Integrable.bdd_mul (hg.mono' (Measurable.aestronglyMeasurable ?_) ?_) hw hM
  · have := (differentiable_parabolicCylinderU a).continuous
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hle.self_of_nhds t ht

/-- For a bounded measurable weight `w`, the integral `∫₀^∞ w(t) t^{μ−1} U(a, t) dt` is jointly
holomorphic in `(a, μ)` for `a : ℂ` and `Re μ > 0`. -/
theorem analyticOnNhd_integral_mul_cpow_mul_parabolicCylinderU
    (hw : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    (hM : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖w t‖ ≤ M) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ =>
      ∫ t in Ioi (0 : ℝ), w t * (t : ℂ) ^ (p.2 - 1) * parabolicCylinderU p.1 t)
      {p | 0 < p.2.re} := by
  refine analyticOnNhd_integral_of_dominated
    (isOpen_lt continuous_const (by fun_prop))
    (fun p hp => (integrableOn_mul_cpow_mul_parabolicCylinderU hw hM p.1 hp).aestronglyMeasurable)
    (fun p hp => ?_) ?_
  · obtain ⟨g, hg, hle⟩ := exists_integrableOn_norm_cpow_mul_parabolicCylinderU_le p.1 hp
    refine ⟨_, hle, fun t => M * g t, hg.const_mul M, ?_⟩
    filter_upwards [hM, ae_restrict_mem measurableSet_Ioi] with t hMt ht q hq
    rw [mul_assoc, norm_mul]
    exact mul_le_mul hMt (hq t ht) (norm_nonneg _) ((norm_nonneg _).trans hMt)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine Differentiable.differentiableOn ?_
    have h₁ : Differentiable ℂ fun p : ℂ × ℂ => (t : ℂ) ^ (p.2 - 1) :=
      (by fun_prop : Differentiable ℂ fun p : ℂ × ℂ => p.2 - 1).const_cpow
        (Or.inl (ofReal_ne_zero.2 ht.ne'))
    exact (h₁.const_mul (w t)).mul
      ((differentiable_parabolicCylinderU_left t).comp differentiable_fst)

/-- A Gaussian `e^{−b t²}` with `0 ≤ Re b` is bounded by `1`; the exponent is given up to an
equation, to fit the forms in which it occurs below. -/
private theorem norm_cexp_le_one_of_eq_neg_mul_sq {z b : ℂ} {t : ℝ} (hb : 0 ≤ b.re)
    (hz : z = -b * (t : ℂ) ^ 2) : ‖cexp z‖ ≤ 1 := by
  rw [hz, norm_cexp_neg_mul_sq, Real.exp_le_one_iff, neg_mul]
  exact neg_nonpos.2 (mul_nonneg hb (sq_nonneg t))

private theorem norm_inv_sq_add_sq_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹‖ ≤ (x ^ 2)⁻¹ := by
  rw [show (x : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((x ^ 2 + t ^ 2 : ℝ) : ℂ) by push_cast; rfl, norm_inv,
    Complex.norm_of_nonneg (by positivity)]
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg t)

private theorem norm_inv_sq_add_sq_mul_cexp_le {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * cexp (-(t : ℂ) ^ 2 / 4)‖ ≤ (x ^ 2)⁻¹ * 1 := by
  rw [norm_mul]
  exact mul_le_mul (norm_inv_sq_add_sq_le hx t)
    (norm_cexp_le_one_of_eq_neg_mul_sq (b := 1 / 4) (by norm_num) (by ring))
    (norm_nonneg _) (by positivity)

/-- The integrand of DLMF 12.12.1 is integrable on `(0, ∞)` for every complex `a` and
`Re μ > 0`. -/
theorem integrableOn_exp_mul_cpow_mul_parabolicCylinderU (a : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) *
      parabolicCylinderU a t) (Ioi 0) :=
  integrableOn_mul_cpow_mul_parabolicCylinderU (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 1 / 4) (by norm_num) (by ring))
    a hμ

/-- The integrand of DLMF 12.12.2 is integrable on `(0, ∞)` for `Re a < −½`. -/
theorem integrableOn_exp_three_mul_cpow_mul_parabolicCylinderU {a : ℂ} (ha : a.re < -1 / 2) :
    IntegrableOn (fun t : ℝ => cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 3 / 2) *
      parabolicCylinderU a t) (Ioi 0) := by
  rw [show -a - 3 / 2 = -a - 1 / 2 - 1 by ring]
  exact integrableOn_mul_cpow_mul_parabolicCylinderU
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 3 / 4) (by norm_num) (by ring))
    a (by simp; linarith)

/-- The integrand of DLMF 12.12.3 is integrable on `(0, ∞)` for `Re a < ½` and `x > 0`. -/
theorem integrableOn_exp_mul_cpow_mul_parabolicCylinderU_div {a : ℂ} (ha : a.re < 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 1 / 2) *
      parabolicCylinderU a t / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)) (Ioi 0) := by
  have h := integrableOn_mul_cpow_mul_parabolicCylinderU (μ := 1 / 2 - a)
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ (norm_inv_sq_add_sq_mul_cexp_le hx)) a (by simp; linarith)
  simpa only [show 1 / 2 - a - 1 = -a - 1 / 2 by ring, div_eq_inv_mul _ ((x : ℂ) ^ 2 + _),
    mul_assoc] using h

/-! ### The Laplace form inserted in a weighted integral -/

/-- The Laplace form DLMF 12.5.1 after the substitution `s = t r`. -/
private theorem cexp_mul_parabolicCylinderU_eq {a : ℂ} (ha : -1 / 2 < a.re) {t : ℝ}
    (ht : 0 < t) : cexp (-(t : ℂ) ^ 2 / 4) * parabolicCylinderU a t =
      (Gamma (1 / 2 + a))⁻¹ * ∫ r in Ioi (0 : ℝ), (t : ℂ) ^ (a + 1 / 2) *
        ((r : ℂ) ^ (a - 1 / 2) * cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2)) := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (s : ℂ) ^ (a - 1 / 2) *
    cexp (-(s : ℂ) ^ 2 / 2 - t * s)) 0 ht
  rw [mul_zero, real_smul, ofReal_inv, eq_inv_mul_iff_mul_eq₀ ht0] at h
  rw [parabolicCylinderU_eq_integral ha, ← h, ← mul_assoc, mul_div_assoc', ← Complex.exp_add,
    div_eq_mul_inv, mul_comm (cexp _), mul_assoc, ← integral_const_mul, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [ofReal_mul, ofReal_mul_cpow ht.le, show a + 1 / 2 = a - 1 / 2 + 1 by ring,
    cpow_add _ _ ht0, cpow_one]
  have hE : cexp (-(t : ℂ) ^ 2 / 4 + -(t : ℂ) ^ 2 / 4) *
      cexp (-((t : ℂ) * r) ^ 2 / 2 - t * (t * r)) =
        cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2) := by
    rw [← Complex.exp_add]
    ring_nf
  linear_combination (t : ℂ) * (t : ℂ) ^ (a - 1 / 2) * (r : ℂ) ^ (a - 1 / 2) * hE

/-- The Gaussian kernel of the double integrals is absolutely integrable. -/
private theorem integrable_cpow_mul_cpow_mul_cexp {s k : ℂ} (hs : 0 < s.re) (hsk : s.re < k.re) :
    Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (k - 1) * ((p.2 : ℂ) ^ (s - 1) *
      cexp (-((1 + (p.2 : ℂ)) ^ 2 / 2) * (p.1 : ℂ) ^ 2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hk : 0 < k.re := hs.trans hsk
  have hb {r : ℝ} (hr : 0 < r) : 0 < (1 + r) ^ 2 / 2 := by positivity
  have hnorm {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
      ‖(t : ℂ) ^ (k - 1) * ((r : ℂ) ^ (s - 1) *
        cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2))‖ =
      r ^ (s.re - 1) * (t ^ (k.re - 1) * Real.exp (-((1 + r) ^ 2 / 2) * t ^ (2 : ℝ))) := by
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_cpow_eq_rpow_re_of_pos hr,
      Real.rpow_two, show (1 + (r : ℂ)) ^ 2 / 2 = (((1 + r) ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cexp_neg_mul_sq, ofReal_re, sub_re, sub_re, one_re]
    ring
  refine (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have h := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi
      (b := (((1 + r) ^ 2 / 2 : ℝ) : ℂ)) (by simpa only [ofReal_re] using hb hr) hk 0
    refine (h.const_mul ((r : ℂ) ^ (s - 1))).congr (ae_of_all _ fun t => ?_)
    push_cast
    ring_nf
  · have h := (integrableOn_cpow_mul_add_cpow (a := s) (b := k - s) hs (by simpa using hsk)
      one_pos).norm.const_mul ((1 / 2 : ℝ) ^ (-k.re / 2) * (1 / 2) * Real.Gamma (k.re / 2))
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => hnorm ht hr,
      integral_const_mul, _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) (hb hr),
      norm_mul, norm_cpow_eq_rpow_re_of_pos hr, norm_cpow_eq_rpow_re_of_pos (by positivity),
      sub_add_cancel, show (1 + r) ^ 2 / 2 = 1 / 2 * (1 + r) ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * (-k.re / 2) = -k.re by ring, add_sub_cancel, sub_re, one_re, neg_re]
    ring

/-- For `−½ < Re a`, the Laplace form of `U` reduces a weighted integral of `e^{−t²/4} U(a, t)`
to weighted Gaussian integrals. -/
private theorem integral_mul_cexp_mul_parabolicCylinderU_eq {a μ : ℂ} (ha : -1 / 2 < a.re)
    (hμ : 0 < μ.re) (hw : Measurable w) (hM : ∀ t, ‖w t‖ ≤ M) :
    ∫ t in Ioi (0 : ℝ), w t * (cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) *
        parabolicCylinderU a t) =
      (Gamma (1 / 2 + a))⁻¹ * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (a - 1 / 2) *
        ∫ t in Ioi (0 : ℝ), w t * ((t : ℂ) ^ (μ + a - 1 / 2) *
          cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2)) := by
  have hint := (integrable_cpow_mul_cpow_mul_cexp (s := a + 1 / 2) (k := μ + a + 1 / 2)
    (by simp; linarith) (by simp; linarith)).bdd_mul
    (f := fun p : ℝ × ℝ => w p.1) (hw.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun p => hM p.1)
  have hswap := integral_integral_swap (f := fun t r : ℝ => w t * ((t : ℂ) ^ (μ + a + 1 / 2 - 1) *
    ((r : ℂ) ^ (a + 1 / 2 - 1) * cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2)))) hint
  rw [show μ + a + 1 / 2 - 1 = μ + a - 1 / 2 by ring, show a + 1 / 2 - 1 = a - 1 / 2 by ring]
    at hswap
  calc _ = ∫ t in Ioi (0 : ℝ), (Gamma (1 / 2 + a))⁻¹ * ∫ r in Ioi (0 : ℝ),
        w t * ((t : ℂ) ^ (μ + a - 1 / 2) * ((r : ℂ) ^ (a - 1 / 2) *
          cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        have hp : (t : ℂ) ^ (μ + a - 1 / 2) = (t : ℂ) ^ (μ - 1) * (t : ℂ) ^ (a + 1 / 2) := by
          rw [← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
          ring_nf
        have h := cexp_mul_parabolicCylinderU_eq ha ht
        simp only [hp]
        rw [integral_const_mul] at h ⊢
        rw [integral_const_mul]
        linear_combination w t * (t : ℂ) ^ (μ - 1) * h
    _ = _ := by
        rw [integral_const_mul, hswap]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        simp only
        rw [← integral_const_mul]
        congr 1 with t
        ring

/-! ### The integral DLMF 12.12.1 -/

private theorem integral_exp_mul_cpow_mul_parabolicCylinderU_of_re {a μ : ℂ}
    (ha : -1 / 2 < a.re) (hμ : 0 < μ.re) :
    (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) * parabolicCylinderU a t) =
      Real.sqrt π * (2 : ℂ) ^ (-(μ + a + 1 / 2) / 2) * Gamma μ / Gamma ((μ + a + 3 / 2) / 2) := by
  set k := μ + a + 1 / 2 with hk
  have hkre : 0 < k.re := by simp [hk]; linarith
  have ha' : 0 < (a + 1 / 2).re := by simp; linarith
  have h := integral_mul_cexp_mul_parabolicCylinderU_eq ha hμ (w := fun _ => 1) (M := 1)
    measurable_const (by simp)
  simp only [one_mul] at h
  rw [h]
  have hinner {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ (a - 1 / 2) * ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (μ + a - 1 / 2) * cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2) =
      2 ^ (k / 2) * Gamma (k / 2) / 2 *
        ((r : ℂ) ^ (a + 1 / 2 - 1) * ((1 + r : ℝ) : ℂ) ^ (-(a + 1 / 2 + μ))) := by
    have hr1 : 0 < 1 + r := by linarith
    have h := integral_cpow_mul_cexp_neg_mul_sq_Ioi (b := (((1 + r) ^ 2 / 2 : ℝ) : ℂ))
      (by rw [ofReal_re]; positivity) hkre
    have hpow : (((1 + r) ^ 2 / 2 : ℝ) : ℂ) ^ (-(k / 2)) =
        2 ^ (k / 2) * ((1 + r : ℝ) : ℂ) ^ (-k) := by
      rw [show (1 + r) ^ 2 / 2 = (1 + r) * (1 + r) * (2 : ℝ)⁻¹ by ring, ofReal_mul,
        ofReal_mul_cpow (by positivity), ofReal_mul, ofReal_mul_cpow hr1.le,
        ← cpow_add _ _ (ofReal_ne_zero.2 hr1.ne'),
        ofReal_inv, inv_cpow_ofReal_nonneg zero_le_two, cpow_neg (((2 : ℝ) : ℂ)), inv_inv,
        ofReal_ofNat, show -(k / 2) + -(k / 2) = -k by ring]
      ring
    rw [hpow] at h
    push_cast at h ⊢
    rw [show μ + a - 1 / 2 = k - 1 by rw [hk]; ring, h, show a + 1 / 2 - 1 = a - 1 / 2 by ring,
      show a + 1 / 2 + μ = k by rw [hk]; ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => hinner hr,
    integral_const_mul, integral_cpow_mul_add_cpow ha' hμ one_pos, ofReal_one, one_cpow, mul_one,
    show a + 1 / 2 + μ = k by rw [hk]; ring, show 1 / 2 + a = a + 1 / 2 by ring,
    show (μ + a + 3 / 2) / 2 = k / 2 + 1 / 2 by rw [hk]; ring]
  have hd := Gamma_mul_Gamma_add_half (k / 2)
  rw [show 2 * (k / 2) = k by ring] at hd
  have h₁ : Gamma k ≠ 0 := Gamma_ne_zero_of_re_pos hkre
  have h₂ : Gamma (a + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos ha'
  have h₃ : Gamma (k / 2 + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hp : (2 : ℂ) ^ (k / 2) * 2 ^ (1 - k) = 2 * 2 ^ (-k / 2) := by
    rw [← cpow_add _ _ two_ne_zero, show k / 2 + (1 - k) = 1 + -k / 2 by ring,
      cpow_add _ _ two_ne_zero, cpow_one]
  generalize Gamma (k / 2 + 1 / 2) = G₃ at *
  generalize Gamma (a + 1 / 2) = G₂ at *
  generalize (2 : ℂ) ^ (-k / 2) = P at *
  field_simp
  linear_combination Gamma μ * (2 : ℂ) ^ (k / 2) * hd + Gamma μ * Gamma k * Real.sqrt π * hp

/-- **DLMF 12.12.1**: for every complex `a` and `Re μ > 0`,
`∫₀^∞ e^{−t²/4} t^{μ−1} U(a, t) dt = √π 2^{−(μ+a+½)/2} Γ(μ) / Γ((μ+a+3/2)/2)`. The integrand is
integrable by `TauCeti.integrableOn_exp_mul_cpow_mul_parabolicCylinderU`. -/
theorem integral_exp_mul_cpow_mul_parabolicCylinderU (a : ℂ) {μ : ℂ} (hμ : 0 < μ.re) :
    (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) * parabolicCylinderU a t) =
      Real.sqrt π * (2 : ℂ) ^ (-(μ + a + 1 / 2) / 2) * Gamma μ / Gamma ((μ + a + 3 / 2) / 2) := by
  have hL : AnalyticOnNhd ℂ (fun a : ℂ => ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) * parabolicCylinderU a t) univ := fun a _ =>
    (analyticOnNhd_integral_mul_cpow_mul_parabolicCylinderU
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 1 / 4) (by norm_num) (by ring))
      (a, μ) hμ).comp₂
      analyticAt_id analyticAt_const
  have hR : Differentiable ℂ fun a : ℂ => Real.sqrt π * (2 : ℂ) ^ (-(μ + a + 1 / 2) / 2) *
      Gamma μ / Gamma ((μ + a + 3 / 2) / 2) := by
    simp only [div_eq_mul_inv _ (Gamma ((μ + _ + 3 / 2) / 2))]
    exact (((Differentiable.const_cpow (by fun_prop) (Or.inl two_ne_zero)).const_mul _).mul_const
      _).mul (differentiable_one_div_Gamma.comp (by fun_prop))
  refine congrFun (hL.eq_of_eventuallyEq (z₀ := 0) (fun a _ => hR.analyticAt a) ?_) a
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (-1 / 2 : ℝ) < (0 : ℂ).re by norm_num)] with b hb
  exact integral_exp_mul_cpow_mul_parabolicCylinderU_of_re hb hμ

/-! ### The integral DLMF 12.12.2 -/

/-- The integrals of `r^{−α} / ((1 + r)² + 1)` and `r^{1−α} / ((1 + r)² + 1)` over `(0, ∞)`, for
`0 < α < 1`, have an elementary sum, by partial fractions over the zeros `−1 ± i` of
`(1 + r)² + 1`. -/
private theorem integral_cpow_mul_inv_one_add_sq_add_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (-(α : ℂ)) * ((1 + (r : ℂ)) ^ 2 + 1)⁻¹) +
      ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (1 - (α : ℂ)) * ((1 + (r : ℂ)) ^ 2 + 1)⁻¹ =
        Gamma α * Gamma (1 - α) * 2 ^ (-(α : ℂ) / 2) * cos (π * α / 4) := by
  have hz : 1 + I ∈ slitPlane := Or.inl (by simp)
  have hz' : 1 - I ∈ slitPlane := Or.inl (by simp)
  have hA := integrableOn_cpow_neg_mul_inv_add hα₀ hα₁ hz
  have hB := integrableOn_cpow_neg_mul_inv_add hα₀ hα₁ hz'
  have h₁ {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ (-(α : ℂ)) * ((1 + (r : ℂ)) ^ 2 + 1)⁻¹ =
      I / 2 * ((r : ℂ) ^ (-(α : ℂ)) * ((r : ℂ) + (1 + I))⁻¹) -
        I / 2 * ((r : ℂ) ^ (-(α : ℂ)) * ((r : ℂ) + (1 - I))⁻¹) := by
    have hp : (r : ℂ) + (1 + I) ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
    have hm : (r : ℂ) + (1 - I) ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
    rw [show (1 + (r : ℂ)) ^ 2 + 1 = ((r : ℂ) + (1 + I)) * ((r : ℂ) + (1 - I)) by
      linear_combination I_sq]
    field_simp
    linear_combination 2 * (r : ℂ) ^ (-(α : ℂ)) * I_sq
  have h₂ {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ (1 - (α : ℂ)) * ((1 + (r : ℂ)) ^ 2 + 1)⁻¹ =
      (1 / 2 - I / 2) * ((r : ℂ) ^ (-(α : ℂ)) * ((r : ℂ) + (1 + I))⁻¹) +
        (1 / 2 + I / 2) * ((r : ℂ) ^ (-(α : ℂ)) * ((r : ℂ) + (1 - I))⁻¹) := by
    have hp : (r : ℂ) + (1 + I) ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
    have hm : (r : ℂ) + (1 - I) ≠ 0 := slitPlane_ne_zero (Or.inl (by simp; linarith))
    rw [show (1 + (r : ℂ)) ^ 2 + 1 = ((r : ℂ) + (1 + I)) * ((r : ℂ) + (1 - I)) by
      linear_combination I_sq, sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.2 hr.ne'), cpow_one]
    field_simp
    linear_combination -2 * (r : ℂ) ^ (-(α : ℂ)) * I_sq
  rw [setIntegral_congr_fun measurableSet_Ioi fun r hr => h₁ hr,
    setIntegral_congr_fun measurableSet_Ioi fun r hr => h₂ hr,
    integral_sub (hA.const_mul _) (hB.const_mul _), integral_add (hA.const_mul _) (hB.const_mul _)]
  simp only [integral_const_mul]
  rw [integral_cpow_neg_mul_inv_add hα₀ hα₁ hz, integral_cpow_neg_mul_inv_add hα₀ hα₁ hz',
    Gamma_mul_Gamma_one_sub]
  have hconj : (1 - I) ^ (-(α : ℂ)) = conj ((1 + I) ^ (-(α : ℂ))) := by
    simpa [sub_eq_add_neg] using conj_cpow (1 + I) (-(α : ℂ)) (slitPlane_arg_ne_pi hz)
  have hre : ((1 + I) ^ (-(α : ℂ))).re = 2 ^ (-α / 2) * Real.cos (π * α / 4) := by
    have hn : ‖1 + I‖ = 2 ^ (1 / 2 : ℝ) := by
      rw [norm_one_add_I, Real.sqrt_eq_rpow]
    rw [← ofReal_neg, cpow_ofReal_re, arg_one_add_I, hn, ← Real.rpow_mul zero_le_two,
      ← Real.cos_neg]
    ring_nf
  have hsum := add_conj ((1 + I) ^ (-(α : ℂ)))
  rw [← hconj, hre] at hsum
  have h2 : ((2 ^ (-α / 2) : ℝ) : ℂ) = 2 ^ (-(α : ℂ) / 2) := by
    rw [ofReal_cpow zero_le_two]
    push_cast
    rfl
  push_cast at hsum ⊢
  rw [← h2]
  linear_combination (π : ℂ) / Complex.sin (π * α) / 2 * hsum

/-- For `−½ < Re b` and `μ + b = 3/2`, the integral of `e^{−3t²/4} t^{μ−1} U(b, t)` over `t`
becomes an integral of a rational function against a power of the ratio `r`. -/
private theorem integral_exp_three_mul_cpow_mul_parabolicCylinderU_of_add_eq {b μ : ℂ}
    (hb : -1 / 2 < b.re) (hμ : 0 < μ.re) (hbμ : μ + b = 3 / 2) :
    ∫ t in Ioi (0 : ℝ), cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (μ - 1) *
        parabolicCylinderU b t = (Gamma (1 / 2 + b))⁻¹ * ∫ r in Ioi (0 : ℝ),
      (r : ℂ) ^ (b - 1 / 2) * ((1 + (r : ℂ)) ^ 2 + 1)⁻¹ := by
  -- Split off the weight `e^{−t²/2}`, so that `e^{−t²/4} U(b, t)` remains.
  have h := integral_mul_cexp_mul_parabolicCylinderU_eq hb hμ
    (w := fun t => cexp (-(t : ℂ) ^ 2 / 2)) (M := 1) (by fun_prop)
    fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 1 / 2) (by norm_num) (by ring)
  have hE (t : ℝ) : cexp (-3 * (t : ℂ) ^ 2 / 4) =
      cexp (-(t : ℂ) ^ 2 / 2) * cexp (-(t : ℂ) ^ 2 / 4) := by
    rw [← Complex.exp_add]
    ring_nf
  simp only [hE, mul_assoc] at h ⊢
  rw [h, show μ + b - 1 / 2 = 1 by linear_combination hbμ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  -- The Gaussian integral over `t` at a fixed ratio `r`.
  have hJ := integral_mul_cexp_neg_mul_sq (b := ((((1 + r) ^ 2 + 1) / 2 : ℝ) : ℂ))
    (by rw [ofReal_re]; positivity)
  push_cast at hJ
  rw [mul_div_cancel₀ _ two_ne_zero] at hJ
  simp only [← hJ, cpow_one]
  congr 2 with t
  rw [mul_left_comm, ← Complex.exp_add]
  ring_nf

/-- DLMF 12.12.2 for real `a` with `−3/2 < a < −½`, from the Laplace forms of `U(a + 1, ·)` and
`U(a + 2, ·)`. -/
private theorem integral_exp_three_mul_cpow_mul_parabolicCylinderU_ofReal {y : ℝ}
    (hy₁ : -3 / 2 < y) (hy₂ : y < -1 / 2) :
    (∫ t in Ioi (0 : ℝ), cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-(y : ℂ) - 3 / 2) *
        parabolicCylinderU y t) =
      (2 : ℂ) ^ (1 / 4 + (y : ℂ) / 2) * Gamma (-y - 1 / 2) * cos (π * (y / 4 + 1 / 8)) := by
  have hi (b μ : ℂ) (hμ : 0 < μ.re) : IntegrableOn (fun t : ℝ => cexp (-3 * (t : ℂ) ^ 2 / 4) *
      (t : ℂ) ^ (μ - 1) * parabolicCylinderU b t) (Ioi 0) :=
    integrableOn_mul_cpow_mul_parabolicCylinderU (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 3 / 4) (by norm_num) (by ring))
      b hμ
  have hμ₁ : 0 < (1 / 2 - (y : ℂ)).re := by simp; linarith
  have hμ₂ : 0 < (-(y : ℂ) - 1 / 2).re := by simp; linarith
  have hsplit {t : ℝ} (ht : 0 < t) : cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-(y : ℂ) - 3 / 2) *
      parabolicCylinderU y t =
      cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (1 / 2 - (y : ℂ) - 1) *
        parabolicCylinderU (y + 1) t +
      (y + 3 / 2) * (cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-(y : ℂ) - 1 / 2 - 1) *
        parabolicCylinderU (y + 2) t) := by
    rw [show 1 / 2 - (y : ℂ) - 1 = -(y : ℂ) - 3 / 2 + 1 by ring,
      cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), cpow_one,
      show -(y : ℂ) - 1 / 2 - 1 = -(y : ℂ) - 3 / 2 by ring, parabolicCylinderU_eq_add_two]
    ring
  have hy : 0 < (y + 3 / 2 : ℂ).re := by simp; linarith
  have hΓ : Gamma (1 / 2 + ((y : ℂ) + 2)) = (y + 3 / 2) * Gamma (y + 3 / 2) := by
    rw [← Gamma_add_one _ (ne_zero_of_re_pos hy)]
    ring_nf
  have hsum := integral_cpow_mul_inv_one_add_sq_add_one (α := -y - 1 / 2)
    (by linarith) (by linarith)
  push_cast at hsum
  rw [show -(-(y : ℂ) - 1 / 2) = y + 1 - 1 / 2 by ring,
    show 1 - (-(y : ℂ) - 1 / 2) = y + 2 - 1 / 2 by ring] at hsum
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => hsplit ht,
    integral_add (hi _ _ hμ₁) ((hi _ _ hμ₂).const_mul _), integral_const_mul,
    integral_exp_three_mul_cpow_mul_parabolicCylinderU_of_add_eq (by simp; linarith) hμ₁ (by ring),
    integral_exp_three_mul_cpow_mul_parabolicCylinderU_of_add_eq (by simp; linarith) hμ₂ (by ring),
    show 1 / 2 + ((y : ℂ) + 1) = y + 3 / 2 by ring, hΓ, mul_inv, mul_assoc (y + 3 / 2 : ℂ)⁻¹,
    mul_inv_cancel_left₀ (ne_zero_of_re_pos hy), ← mul_add, hsum, ← Complex.cos_neg (π * _),
    show (y : ℂ) + 2 - 1 / 2 = y + 3 / 2 by ring,
    show ((y : ℂ) + 1 - 1 / 2) / 2 = 1 / 4 + y / 2 by ring,
    show π * (-(y : ℂ) - 1 / 2) / 4 = -(π * (y / 4 + 1 / 8)) by ring]
  linear_combination (2 : ℂ) ^ (1 / 4 + (y : ℂ) / 2) * Gamma (-y - 1 / 2) *
    cos (-(π * (y / 4 + 1 / 8))) * inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hy)

/-- **DLMF 12.12.2**: for `Re a < −½`,
`∫₀^∞ e^{−3t²/4} t^{−a−3/2} U(a, t) dt = 2^{¼+a/2} Γ(−a−½) cos(π(a/4 + ⅛))`. -/
theorem integral_exp_three_mul_cpow_mul_parabolicCylinderU {a : ℂ} (ha : a.re < -1 / 2) :
    (∫ t in Ioi (0 : ℝ), cexp (-3 * (t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 3 / 2) *
        parabolicCylinderU a t) =
      (2 : ℂ) ^ (1 / 4 + a / 2) * Gamma (-a - 1 / 2) * cos (π * (a / 4 + 1 / 8)) := by
  set Ω : Set ℂ := {b | b.re < -1 / 2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have hL : DifferentiableOn ℂ (fun b : ℂ => ∫ t in Ioi (0 : ℝ), cexp (-3 * (t : ℂ) ^ 2 / 4) *
      (t : ℂ) ^ (-b - 3 / 2) * parabolicCylinderU b t) Ω := fun b (hb : b.re < -1 / 2) => by
    have h := (analyticOnNhd_integral_mul_cpow_mul_parabolicCylinderU
      (w := fun t : ℝ => cexp (-3 * (t : ℂ) ^ 2 / 4))
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ => norm_cexp_le_one_of_eq_neg_mul_sq (b := 3 / 4) (by norm_num) (by ring))
      (b, -b - 1 / 2) (show 0 < (-b - 1 / 2).re by simp; linarith)).comp
      (f := fun b : ℂ => (b, -b - 1 / 2)) (by fun_prop)
    simpa only [Function.comp_def, show ∀ b : ℂ, -b - 1 / 2 - 1 = -b - 3 / 2 by intro b; ring] using
      h.differentiableAt.differentiableWithinAt
  have hR : DifferentiableOn ℂ (fun b : ℂ => (2 : ℂ) ^ (1 / 4 + b / 2) * Gamma (-b - 1 / 2) *
      cos (π * (b / 4 + 1 / 8))) Ω := fun b (hb : b.re < -1 / 2) => by
    have hΓ : DifferentiableAt ℂ (fun b : ℂ => Gamma (-b - 1 / 2)) b :=
      (differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos (by simp; linarith))).comp b (by fun_prop)
    exact (((DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)).mul hΓ).mul
      (by fun_prop)).differentiableWithinAt
  refine hL.eqOn_of_frequently_ofReal_eq hR hΩ (convex_halfSpace_re_lt _).isPreconnected
    (t₀ := -1) (by simp [Ω]; norm_num) (Eventually.frequently ?_) ha
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-3 / 2 : ℝ) < -1 by norm_num)
    (show (-1 : ℝ) < -1 / 2 by norm_num))] with y hy
  exact integral_exp_three_mul_cpow_mul_parabolicCylinderU_ofReal hy.1 hy.2

/-! ### The integral DLMF 12.12.3 -/

/-- For `x, c > 0`, `∫₀^∞ e^{−c²t²/2} / (x² + t²) dt = √(π/2)/x ∫₀^∞ e^{−v²/2 − xcv} dv`: both
sides are `π/(2x) e^{x²c²/2} erfc(xc/√2)`, the left by the scaled form of DLMF 7.7.1. -/
private theorem integral_inv_sq_add_sq_mul_cexp_neg {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * cexp (-((c : ℂ) ^ 2 / 2) * (t : ℂ) ^ 2) =
      Real.sqrt (π / 2) / x *
        ∫ v in Ioi (0 : ℝ), cexp (-(1 / 2) * (v : ℂ) ^ 2 - x * c * v) := by
  have hw : |((c : ℂ) / Real.sqrt 2).im| ≤ ((c : ℂ) / Real.sqrt 2).re := by
    rw [← ofReal_div, ofReal_im, ofReal_re, abs_zero]
    positivity
  have h₁ := integral_cexp_neg_sq_mul_sq_div_sq_add_sq hw hx
  have h₂ := repeatedGaussianIntegral_eq_cexp_div_factorial_mul_integral 0 (x * c : ℂ)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h₂
  rw [repeatedGaussianIntegral_zero_eq_erfc, mul_comm (x : ℂ), mul_div_right_comm] at h₂
  rw [div_pow, Complex.sq_ofReal_sqrt_two] at h₁
  have hπ := Complex.sq_ofReal_sqrt (x := π / 2) (by positivity)
  push_cast at hπ
  have hE : cexp ((c : ℂ) ^ 2 / 2 * (x : ℂ) ^ 2) * cexp (-((c : ℂ) * x) ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    ring_nf
  simp only [add_comm ((x : ℂ) ^ 2), ← div_eq_inv_mul]
  rw [h₁, mul_comm (x : ℂ) c]
  generalize ∫ v in Ioi (0 : ℝ), cexp (-(1 / 2) * (v : ℂ) ^ 2 - c * x * v) = L at *
  linear_combination (Real.sqrt (π / 2) / x * cexp ((c : ℂ) ^ 2 / 2 * (x : ℂ) ^ 2)) * h₂ -
    (cexp ((c : ℂ) ^ 2 / 2 * (x : ℂ) ^ 2) * Complex.erfc (c / Real.sqrt 2 * x) / x) * hπ +
    (Real.sqrt (π / 2) / x * L) * hE

/-- DLMF 12.12.3 for `−½ < Re a < ½`, from the Laplace forms of `U(a, ·)` and `U(−a, ·)`. -/
private theorem integral_exp_mul_cpow_mul_parabolicCylinderU_div_of_re {a : ℂ}
    (ha : -1 / 2 < a.re) (ha' : a.re < 1 / 2) {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 1 / 2) *
        parabolicCylinderU a t / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)) =
      Real.sqrt (π / 2) * Gamma (1 / 2 - a) * (x : ℂ) ^ (-a - 3 / 2) * cexp ((x : ℂ) ^ 2 / 4) *
        parabolicCylinderU (-a) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hΓ' : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h := integral_mul_cexp_mul_parabolicCylinderU_eq (μ := 1 / 2 - a) ha (by simp; linarith)
    (w := fun t : ℝ => ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹) (by fun_prop)
    (norm_inv_sq_add_sq_le hx)
  have hinner {r : ℝ} (hr : 0 < r) : (r : ℂ) ^ (a - 1 / 2) * ∫ t in Ioi (0 : ℝ),
      ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * ((t : ℂ) ^ (1 / 2 - a + a - 1 / 2) *
        cexp (-((1 + (r : ℂ)) ^ 2 / 2) * (t : ℂ) ^ 2)) =
      Real.sqrt (π / 2) / x * ((r : ℂ) ^ (1 / 2 + a - 1) *
        ∫ v in Ioi (0 : ℝ), cexp (-(1 / 2) * (v : ℂ) ^ 2 - (x + x * r) * v)) := by
    have h := integral_inv_sq_add_sq_mul_cexp_neg hx (c := 1 + r) (by linarith)
    simp only [ofReal_add, ofReal_one, mul_one_add (x : ℂ)] at h
    simp only [show 1 / 2 - a + a - 1 / 2 = 0 by ring, cpow_zero, one_mul]
    rw [h, show 1 / 2 + a - 1 = a - 1 / 2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => hinner hr,
    integral_const_mul, integral_cpow_mul_integral_cexp_neg_mul_sq_sub_mul_Ioi (by norm_num)
      (by simp; linarith) (by simp; linarith) (by simpa using hx)] at h
  simp only [show ∀ v : ℝ, -(1 / 2) * (v : ℂ) ^ 2 = -(v : ℂ) ^ 2 / 2 by intro v; ring] at h
  rw [parabolicCylinderU_eq_integral (a := -a) (by simp; linarith)]
  have hE : cexp ((x : ℂ) ^ 2 / 4) * cexp (-(x : ℂ) ^ 2 / 4) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    ring_nf
  have hp : (x : ℂ) ^ (-a - 3 / 2) = (x : ℂ) ^ (-(1 / 2 + a)) / x := by
    rw [show -a - 3 / 2 = -(1 / 2 + a) - 1 by ring, cpow_sub _ _ hx0, cpow_one]
  have hlhs : (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 1 / 2) *
      parabolicCylinderU a t / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)) = ∫ t in Ioi (0 : ℝ),
        ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * (cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (1 / 2 - a - 1) *
          parabolicCylinderU a t) := by
    simp only [div_eq_inv_mul _ ((x : ℂ) ^ 2 + _), show 1 / 2 - a - 1 = -a - 1 / 2 by ring]
  rw [hlhs, h, hp, show -(1 / 2 + a) = -a - 1 / 2 by ring, show 1 / 2 + -a = 1 / 2 - a by ring]
  generalize ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (-a - 1 / 2) * cexp (-(v : ℂ) ^ 2 / 2 - x * v) = L
  linear_combination (Real.sqrt (π / 2) / x * (x : ℂ) ^ (-a - 1 / 2) * L) *
    (inv_mul_cancel₀ hΓ - hE -
      cexp ((x : ℂ) ^ 2 / 4) * cexp (-(x : ℂ) ^ 2 / 4) * mul_inv_cancel₀ hΓ')

/-- **DLMF 12.12.3**: for `Re a < ½` and real `x > 0`,
`∫₀^∞ e^{−t²/4} t^{−a−½} U(a, t) / (x² + t²) dt = √(π/2) Γ(½−a) x^{−a−3/2} e^{x²/4} U(−a, x)`. -/
theorem integral_exp_mul_cpow_mul_parabolicCylinderU_div {a : ℂ} (ha : a.re < 1 / 2)
    {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) * (t : ℂ) ^ (-a - 1 / 2) *
        parabolicCylinderU a t / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)) =
      Real.sqrt (π / 2) * Gamma (1 / 2 - a) * (x : ℂ) ^ (-a - 3 / 2) * cexp ((x : ℂ) ^ 2 / 4) *
        parabolicCylinderU (-a) x := by
  set Ω : Set ℂ := {b | b.re < 1 / 2}
  have hΩ : IsOpen Ω := isOpen_lt continuous_re continuous_const
  have hL : DifferentiableOn ℂ (fun b : ℂ => ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 / 4) *
      (t : ℂ) ^ (-b - 1 / 2) * parabolicCylinderU b t / ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)) Ω :=
    fun b (hb : b.re < 1 / 2) => by
    have h := (analyticOnNhd_integral_mul_cpow_mul_parabolicCylinderU
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ (norm_inv_sq_add_sq_mul_cexp_le hx))
      (b, 1 / 2 - b) (show 0 < (1 / 2 - b).re by simp; linarith)).comp
      (f := fun b : ℂ => (b, 1 / 2 - b)) (by fun_prop)
    simpa only [Function.comp_def, show ∀ b : ℂ, 1 / 2 - b - 1 = -b - 1 / 2 by intro b; ring,
      div_eq_inv_mul _ ((x : ℂ) ^ 2 + _), mul_assoc] using
      h.differentiableAt.differentiableWithinAt
  have hR : DifferentiableOn ℂ (fun b : ℂ => Real.sqrt (π / 2) * Gamma (1 / 2 - b) *
      (x : ℂ) ^ (-b - 3 / 2) * cexp ((x : ℂ) ^ 2 / 4) * parabolicCylinderU (-b) x) Ω :=
    fun b (hb : b.re < 1 / 2) => by
    have hΓ : DifferentiableAt ℂ (fun b : ℂ => Gamma (1 / 2 - b)) b :=
      (differentiableAt_Gamma _ (ne_neg_natCast_of_re_pos (by simp; linarith))).comp b
        (by fun_prop)
    have hU : DifferentiableAt ℂ (fun b : ℂ => parabolicCylinderU (-b) x) b :=
      (differentiable_parabolicCylinderU_left x (-b)).comp b (by fun_prop)
    exact ((((hΓ.const_mul _).mul (DifferentiableAt.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.2 hx.ne')))).mul_const _).mul hU).differentiableWithinAt
  refine hL.eqOn_of_frequently_ofReal_eq hR hΩ (convex_halfSpace_re_lt _).isPreconnected
    (t₀ := 0) (by simp [Ω]) (Eventually.frequently ?_) ha
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num))] with y hy
  exact integral_exp_mul_cpow_mul_parabolicCylinderU_div_of_re (by simpa using hy.1)
    (by simpa using hy.2) hx

end TauCeti
