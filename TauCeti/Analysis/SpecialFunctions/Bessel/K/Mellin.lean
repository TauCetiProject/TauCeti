/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Laplace
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.RateFamily

/-!
# The Bessel-Laplace Mellin integral

The Mellin transform of the modified Bessel function of the second kind
multiplied by an exponential is a quotient of Gamma functions.

See Gross and Zagier, *Heegner points and derivatives of L-series*, IV §6,
proof of Proposition (6.2), p. 299, and DLMF 10.32.8 and 5.12.3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Complex

/-- With a positive rate, the weighted Bessel kernel is a mixture of Gamma kernels. -/
private theorem cpow_mul_besselK_mul_exp_neg_eq_integral {s t : ℂ} {a y : ℝ}
    (ht : -1 < t.re) (ha : 0 < a) (hy : 0 < y) :
    (y : ℂ) ^ (s - 1 / 2) *
        (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) =
      ((Real.sqrt Real.pi : ℂ) * ((2 * a : ℝ) : ℂ) ^ (t + 1 / 2) / Gamma (t + 1)) *
        ((y : ℂ) ^ (s + t) * ∫ u in Ioi (0 : ℝ),
          (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
            exp (-(((2 * a : ℝ) : ℂ) * (1 + (u : ℂ)) * (y : ℂ)))) := by
  rw [besselK_mul_exp_neg_eq_integral ht (mul_pos ha hy)]
  have hb : 0 ≤ 2 * a := by positivity
  have hc : 2 * ((a * y : ℝ) : ℂ) = ((2 * a : ℝ) : ℂ) * (y : ℂ) := by
    push_cast
    ring
  have hpow : (y : ℂ) ^ (s - 1 / 2) * (y : ℂ) ^ (t + 1 / 2) = (y : ℂ) ^ (s + t) := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hy.ne')]
    congr 1
    ring
  rw [hc, ofReal_mul_cpow hb]
  have hi : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
      exp (-((((2 * a : ℝ) : ℂ) * (y : ℂ)) * (1 + (u : ℂ))))) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t *
        exp (-(((2 * a : ℝ) : ℂ) * (1 + (u : ℂ)) * (y : ℂ))) := by
    refine setIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun u _ ↦ ?_
    rw [mul_right_comm _ (y : ℂ) (1 + (u : ℂ))]
  rw [hi]
  rw [← hpow]
  ring

/-- At a positive rate, with `Re t > -1` and both numerator Gamma arguments in the
right half-plane, the Mellin integral converges and equals the Gamma quotient. -/
private theorem hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt {a : ℝ} (ha : 0 < a) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (ht : -1 < t.re) (hts : t.re < s.re) :
    HasMellin (fun y : ℝ ↦
      besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) (s + 1 / 2)
      ((Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((2 * a : ℝ) : ℂ) ^ (s + 1 / 2))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let b : ℝ := 2 * a
  let A (u : ℝ) : ℂ := (u : ℂ) ^ t * (1 + (u : ℂ)) ^ t
  let r (u : ℝ) : ℂ := (b : ℂ) * (1 + (u : ℂ))
  let C : ℂ := (Real.sqrt Real.pi : ℂ) * (b : ℂ) ^ (t + 1 / 2) / Gamma (t + 1)
  let B (u : ℝ) : ℂ := (u : ℂ) ^ t * (1 + (u : ℂ)) ^ (-(s + 1))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbn : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have ht1 : 0 < (t + 1).re := by simp; linarith
  have hts1 : (t + 1).re < (s + 1).re := by simpa using hts
  have htshift : t + 1 - 1 = t := by ring
  have hsub : s + 1 - (t + 1) = s - t := by ring
  have hr : AEStronglyMeasurable r μ := (by fun_prop : Continuous r).aestronglyMeasurable
  have hpos : ∀ᵐ u ∂μ, 0 < (r u).re := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    simpa [r] using mul_pos hb (by linarith [mem_Ioi.mp hu] : 0 < 1 + u)
  have hB : Integrable B μ := by
    simpa only [B, μ, IntegrableOn, htshift] using
      integrableOn_cpow_mul_one_add_cpow_neg ht1 hts1
  -- Dividing by the rate power turns the amplitude into the second-kind beta kernel.
  have hbeta (u : ℝ) (hu : 0 < u) :
      A u * r u ^ (-(s + t + 1)) = (b : ℂ) ^ (-(s + t + 1)) * B u := by
    have hu1 : 0 < 1 + u := by linarith
    have hn : (1 + (u : ℂ)) ≠ 0 := by
      simpa only [ofReal_add, ofReal_one] using ofReal_ne_zero.mpr hu1.ne'
    have hpower : (1 + (u : ℂ)) ^ t * (1 + (u : ℂ)) ^ (-(s + t + 1)) =
        (1 + (u : ℂ)) ^ (-(s + 1)) := by
      rw [← cpow_add _ _ hn]
      congr 1
      ring
    dsimp [A, r, B]
    rw [ofReal_mul_cpow hb.le, ← hpower]
    ring
  -- The norm of the beta kernel controls absolute integrability.
  have hnorm : Integrable (fun u ↦ ‖A u‖ * (r u).re ^ (-(s + t + 1).re)) μ := by
    refine (hB.const_mul ((b : ℂ) ^ (-(s + t + 1)))).norm.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with u hu
    have hc : r u = ((b * (1 + u) : ℝ) : ℂ) := by simp [r]
    have hru : 0 < b * (1 + u) := mul_pos hb (by linarith [mem_Ioi.mp hu])
    rw [← hbeta u (mem_Ioi.mp hu), norm_mul, hc, norm_cpow_eq_rpow_re_of_pos hru,
      neg_re, ofReal_re]
  have hpShift : s + t + 1 - 1 = s + t := by ring
  have hsShift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  have hkernel (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      (y : ℂ) ^ (s + 1 / 2 - 1) *
          (besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) =
        C * ((y : ℂ) ^ (s + t + 1 - 1) * ∫ u, A u * exp (-(r u * y)) ∂μ) := by
    rw [hpShift, hsShift]
    simpa only [μ, A, r, C, b] using
      cpow_mul_besselK_mul_exp_neg_eq_integral ht ha (mem_Ioi.mp hy)
  -- The rate-family theorems use this same bound for convergence and evaluation.
  refine ⟨?_, ?_⟩
  · simp only [MellinConvergent, smul_eq_mul]
    exact IntegrableOn.congr_fun
      ((TauCeti.integrableOn_cpow_mul_integral_mul_exp_neg_mul_Ioi hp hr hpos hnorm).const_mul C)
      (fun y hy ↦ (hkernel y hy).symm) measurableSet_Ioi
  · have hBetaIntegral :
        (∫ u, A u * r u ^ (-(s + t + 1)) ∂μ) =
          (b : ℂ) ^ (-(s + t + 1)) * (Gamma (t + 1) * Gamma (s - t) / Gamma (s + 1)) := by
      have hBval : (∫ u, B u ∂μ) = Gamma (t + 1) * Gamma (s - t) / Gamma (s + 1) := by
        simpa only [B, μ, htshift, hsub] using integral_cpow_mul_one_add_cpow_neg ht1 hts1
      rw [← hBval, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hbeta u (mem_Ioi.mp hu)
    -- After evaluating the beta integral, cancel its shared Gamma factor.
    have hpow : (b : ℂ) ^ (t + 1 / 2) * (b : ℂ) ^ (-(s + t + 1)) =
        ((b : ℂ) ^ (s + 1 / 2))⁻¹ := by
      rw [← cpow_add _ _ hbn, ← cpow_neg]
      congr 1
      ring
    have hG : Gamma (t + 1) ≠ 0 := Gamma_ne_zero_of_re_pos ht1
    calc
      _ = ∫ y in Ioi (0 : ℝ), C *
          ((y : ℂ) ^ (s + t + 1 - 1) * ∫ u, A u * exp (-(r u * y)) ∂μ) := by
        unfold mellin
        simp only [smul_eq_mul]
        exact setIntegral_congr_fun measurableSet_Ioi hkernel
      _ = C * (Gamma (s + t + 1) * ∫ u, A u * r u ^ (-(s + t + 1)) ∂μ) := by
        rw [integral_const_mul, TauCeti.integral_cpow_mul_integral_mul_exp_neg_mul_Ioi
          hp hr hpos hnorm]
      _ = _ := by
        rw [hBetaIntegral]
        calc
          _ = (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) *
              (Gamma (s + 1))⁻¹ * (((b : ℂ) ^ (t + 1 / 2) * (b : ℂ) ^ (-(s + t + 1))) *
                ((Gamma (t + 1))⁻¹ * Gamma (t + 1))) := by
            simp only [C, div_eq_mul_inv]
            ring
          _ = _ := by
            rw [hpow, inv_mul_cancel₀ hG, mul_one]
            simp only [div_eq_mul_inv, mul_inv_rev, b]
            ring

/-- At a positive rate, the exponential times the modified Bessel function of order
`t + 1/2` has the stated Mellin value at `s + 1/2` on `-Re s - 1 < Re t < Re s`. -/
theorem hasMellin_besselK_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    HasMellin (fun y : ℝ ↦
      besselK (t + 1 / 2) ((a * y : ℝ) : ℂ) * exp (-((a * y : ℝ) : ℂ))) (s + 1 / 2)
      ((Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((2 * a : ℝ) : ℂ) ^ (s + 1 / 2))) := by
  by_cases ht : -1 < t.re
  · exact hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt ha hp ht hts
  · have h₁ : s + (-t - 1) + 1 = s - t := by ring
    have h₂ : s - (-t - 1) = s + t + 1 := by ring
    have h₃ : -t - 1 + 1 / 2 = -(t + 1 / 2) := by ring
    have hp' : 0 < (s + (-t - 1) + 1).re := by simpa [h₁] using hts
    have ht' : -1 < (-t - 1).re := by simp; linarith
    have hts' : (-t - 1).re < s.re := by simp at hp ⊢; linarith
    simpa only [h₁, h₂, h₃, besselK_neg, mul_right_comm (Real.sqrt Real.pi : ℂ)
      (Gamma (s - t)) (Gamma (s + t + 1))] using
      hasMellin_besselK_mul_exp_neg_mul_of_neg_one_lt ha hp' ht' hts'

/-- The Bessel-Laplace Mellin integral converges absolutely for a positive scale
when `-Re s - 1 < Re t < Re s`. -/
theorem integrableOn_cpow_mul_besselK_mul_exp_neg_mul_Ioi {m : ℝ} (hm : 0 < m) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((2 * Real.pi * m * y : ℝ) : ℂ) *
        exp (-((2 * Real.pi * m * y : ℝ) : ℂ)))) (Ioi 0) := by
  have hshift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  simpa only [MellinConvergent, smul_eq_mul, hshift] using
    (hasMellin_besselK_mul_exp_neg_mul (a := 2 * Real.pi * m) (by positivity) hp hts).1

/-- The Gross-Zagier Bessel-Laplace Mellin identity at positive scale.
In particular, its hypotheses hold for real `t` with `0 < t < Re s`. -/
theorem integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi {m : ℝ} (hm : 0 < m) {s t : ℂ}
    (hp : 0 < (s + t + 1).re) (hts : t.re < s.re) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((2 * Real.pi * m * y : ℝ) : ℂ) *
        exp (-((2 * Real.pi * m * y : ℝ) : ℂ)))) =
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((4 * Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2)) := by
  have hshift : s + 1 / 2 - 1 = s - 1 / 2 := by ring
  have hscale : 2 * (2 * Real.pi * m) = 4 * Real.pi * m := by ring
  simpa only [mellin, smul_eq_mul, hshift, hscale] using
    (hasMellin_besselK_mul_exp_neg_mul (a := 2 * Real.pi * m) (by positivity) hp hts).2

/-- The Gamma quotient in the Bessel-Laplace Mellin identity is analytic in the order
parameter throughout the strip `-Re s - 1 < Re t < Re s`. -/
theorem analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div (m : ℝ) (s : ℂ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((4 * Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2)))
      {t | 0 < (s + t + 1).re ∧ t.re < s.re} := by
  intro t ht
  have hg {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z :=
    analyticAt_Gamma fun n h ↦ by
      have hre := congrArg re h
      simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : AnalyticAt ℂ (fun u : ℂ ↦ s + u + 1) t :=
    (analyticAt_const.add analyticAt_id).add analyticAt_const
  have h₂ : AnalyticAt ℂ (fun u : ℂ ↦ s - u) t := analyticAt_const.sub analyticAt_id
  have h₁g := (hg ht.1).comp (f := fun u : ℂ ↦ s + u + 1) (x := t) h₁
  have h₂g := (hg (z := s - t) (by simpa only [sub_re, sub_pos] using ht.2)).comp
    (f := fun u : ℂ ↦ s - u) (x := t) h₂
  have h := ((analyticAt_const (v := (Real.sqrt Real.pi : ℂ))).mul h₁g |>.mul h₂g).mul
    (analyticAt_const (v := (Gamma (s + 1) * ((4 * Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2))⁻¹))
  simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using h

/-- The Bessel-Laplace Mellin integral is analytic in the order parameter throughout
the strip `-Re s - 1 < Re t < Re s`. -/
theorem analyticOnNhd_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi
    {m : ℝ} (hm : 0 < m) (s : ℂ) :
    AnalyticOnNhd ℂ (fun t : ℂ ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((2 * Real.pi * m * y : ℝ) : ℂ) *
        exp (-((2 * Real.pi * m * y : ℝ) : ℂ))))
      {t | 0 < (s + t + 1).re ∧ t.re < s.re} := by
  have hc : Continuous (fun t : ℂ ↦ (s + t + 1).re) :=
    continuous_re.comp ((continuous_const.add continuous_id).add continuous_const)
  have ho : IsOpen {t : ℂ | 0 < (s + t + 1).re ∧ t.re < s.re} :=
    (isOpen_lt continuous_const hc).inter (isOpen_lt continuous_re continuous_const)
  intro t ht
  refine (analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div m s t ht).congr ?_
  filter_upwards [ho.mem_nhds ht] with u hu
  exact (integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi hm hu.1 hu.2).symm

/-- For `Re s > 0`, the Gamma quotient in the Bessel-Laplace Mellin identity
is analytic in the order parameter at zero. -/
theorem analyticAt_mul_Gamma_add_mul_Gamma_sub_div (m : ℝ) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t : ℂ ↦
      (Real.sqrt Real.pi : ℂ) * Gamma (s + t + 1) * Gamma (s - t) /
        (Gamma (s + 1) * ((4 * Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2))) 0 :=
  analyticOnNhd_mul_Gamma_add_mul_Gamma_sub_div m s 0
    ⟨by simp; linarith, by simpa using hs⟩

/-- For `Re s > 0`, the Bessel-Laplace Mellin integral is analytic in the
order parameter at zero. -/
theorem analyticAt_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi
    {m : ℝ} (hm : 0 < m) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun t : ℂ ↦ ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1 / 2) *
      (besselK (t + 1 / 2) ((2 * Real.pi * m * y : ℝ) : ℂ) *
        exp (-((2 * Real.pi * m * y : ℝ) : ℂ)))) 0 :=
  analyticOnNhd_integral_cpow_mul_besselK_mul_exp_neg_mul_Ioi hm s 0
    ⟨by simp; linarith, by simpa using hs⟩

end Complex
