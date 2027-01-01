/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.LHopital
import TauCeti.Analysis.Asymptotics.LaplaceMethod.ComplexParameter
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Poisson integral for modified Bessel I at large complex order

For argument `λν`, the maximum of `g(t) = λt + log (1 − t²)` occurs at
`a = λ/(1 + √(1 + λ²))`. With `w = ν − 1/2`, removing the growth
`exp(w g(a))/√w` from the integral in DLMF 10.32.2 gives a nonzero limit
in each closed sector inside the right half-plane.

* `Complex.tendsto_cpow_mul_exp_mul_integral_cosh` gives the normalized limit.
* `Complex.tendsto_integral_cosh_cobounded` gives divergence in modulus.

The saddle calculation is adapted from B. Braams, `lean-DLMF`,
`DLMF/Struve/Asymptotics/ScaledPoisson.lean`.
-/

public section

open Asymptotics Bornology Filter MeasureTheory Set

open scoped Real Topology

namespace Complex

/-- The exponent `g(t) = λt + log (1 − t²)`. -/
private noncomputable def scaledPhase (lam t : ℝ) : ℝ := lam * t + Real.log (1 - t ^ 2)

private theorem one_sub_sq_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

/-- Every `λ > 0` is `2a/(1 − a²)` for some `a ∈ (0, 1)`. -/
private theorem saddle_spec {lam : ℝ} (hlam : 0 < lam) :
    let a := lam / (1 + √(1 + lam ^ 2))
    0 < a ∧ a < 1 ∧ lam * (1 - a ^ 2) = 2 * a := by
  have hs : √(1 + lam ^ 2) ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (1 + lam ^ 2)
  set s := √(1 + lam ^ 2)
  have hden : 0 < 1 + s := by positivity
  refine ⟨by positivity, (div_lt_one hden).2 (by nlinarith), ?_⟩
  field_simp
  linear_combination hs

/-- `g(a) − g(t) ≥ (t − a)²/(1 − a²)` on `(−1, 1)`. -/
private theorem sq_div_le_scaledPhase_sub {lam a t : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1)
    (hlam : lam * (1 - a ^ 2) = 2 * a) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (1 - a ^ 2)⁻¹ * (t - a) ^ 2 ≤ scaledPhase lam a - scaledPhase lam t := by
  have hba := one_sub_sq_pos ha
  have hbt := one_sub_sq_pos ht
  have h := Real.log_le_sub_one_of_pos (div_pos hbt hba)
  rw [Real.log_div hbt.ne' hba.ne'] at h
  have he : (1 - a ^ 2)⁻¹ * (t - a) ^ 2 = lam * a - lam * t - ((1 - t ^ 2) / (1 - a ^ 2) - 1) := by
    field_simp
    linear_combination (t - a) * hlam
  rw [he, scaledPhase, scaledPhase]
  linarith

private theorem scaledPhase_pos {lam a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam * (1 - a ^ 2) = 2 * a) : 0 < scaledPhase lam a := by
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have h := sq_div_le_scaledPhase_sub ha hlam (t := 0) (by simp)
  have h0 : scaledPhase lam 0 = 0 := by simp [scaledPhase]
  have := one_sub_sq_pos ha
  rw [h0, sub_zero] at h
  exact lt_of_lt_of_le (by rw [zero_sub, neg_sq]; positivity) h

private theorem hasDerivAt_scaledPhase (lam : ℝ) {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (scaledPhase lam) (lam - 2 * t / (1 - t ^ 2)) t := by
  have h := ((hasDerivAt_id t).const_mul lam).fun_add
    (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).fun_pow 2)).log ht)
  refine (h.congr_deriv (g' := lam - 2 * t / (1 - t ^ 2)) ?_).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp only [scaledPhase, id_eq])
  simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- `(g(a) − g(t))/(t − a)² → (1 + a²)/(1 − a²)²` as `t → a`, by l'Hôpital's rule. -/
private theorem tendsto_scaledPhase_sub_div_sq {lam a : ℝ}
    (hlam : lam * (1 - a ^ 2) = 2 * a) :
    Tendsto (fun t ↦ (scaledPhase lam a - scaledPhase lam t) / (t - a) ^ 2) (𝓝[≠] a)
      (𝓝 ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) := by
  have hba : 1 - a ^ 2 ≠ 0 := fun h ↦ by
    have ha : a = 0 := by linarith [h ▸ hlam]
    simp [ha] at h
  have hev : ∀ᶠ t in 𝓝[≠] a, 1 - t ^ 2 ≠ 0 ∧ t ≠ a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds
      ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t ^ 2) a).eventually_ne hba))
      self_mem_nhdsWithin
  refine HasDerivAt.lhopital_zero_nhdsNE
    (hev.mono fun t ht ↦ (hasDerivAt_scaledPhase lam ht.1).const_sub (scaledPhase lam a))
    (g' := fun t ↦ 2 * (t - a))
    (.of_forall fun t ↦ by simpa using ((hasDerivAt_id t).sub_const a).fun_pow 2)
    (hev.mono fun t ht ↦ mul_ne_zero two_ne_zero (sub_ne_zero.2 ht.2)) ?_ ?_ ?_
  · have h := (hasDerivAt_scaledPhase lam hba).continuousAt.tendsto.const_sub (scaledPhase lam a)
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h : Continuous fun t : ℝ ↦ (t - a) ^ 2 := by fun_prop
    simpa using (h.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · have hc : ContinuousAt (fun t : ℝ ↦ (1 + t * a) / ((1 - t ^ 2) * (1 - a ^ 2))) a := by
      fun_prop (disch := simp [hba])
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    rw [show (1 + a * a) / ((1 - a ^ 2) * (1 - a ^ 2)) = (1 + a ^ 2) / (1 - a ^ 2) ^ 2 by ring] at h
    refine h.congr' (hev.mono fun t ht ↦ ?_)
    have hbt := ht.1
    have hta := sub_ne_zero.2 ht.2
    rw [← eq_div_iff hba] at hlam
    rw [hlam]
    field_simp
    ring

/-- The large integral is `e^{w g(a)}` times a Laplace integral over `(−1, 1)`, `w = ν − 1/2`. -/
private theorem two_mul_integral_cosh_eq (lam a : ℝ) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    2 * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t) =
      exp ((ν - 1 / 2) * scaledPhase lam a) * ∫ t in Ioo (-1 : ℝ) 1,
        exp (-(ν - 1 / 2) * ((scaledPhase lam a - scaledPhase lam t : ℝ) : ℂ)) •
          exp (lam * t / 2) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  set f : ℝ → ℂ := fun t ↦ (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * exp (lam * ν * t) with hf
  have hi (c : ℂ) : IntervalIntegrable
      (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * exp (c * t)) volume 0 1 :=
    (intervalIntegrable_one_sub_sq_cpow hs).mul_continuousOn (by fun_prop)
  have hfneg : (fun t ↦ f (-t)) =
      fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * exp (-(lam * ν) * t) := by
    ext t
    simp [hf]
  have hneg : IntervalIntegrable f volume (-1) 0 := by
    have h := (hfneg ▸ hi (-(lam * ν)) : IntervalIntegrable (fun t ↦ f (-t)) volume 0 1)
    simpa using (IntervalIntegrable.iff_comp_neg (a := 0) (b := 1)).1 h |>.symm
  have h1 : 2 * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t) =
      ∫ t in (-1 : ℝ)..1, f t := by
    have h := intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add (T := 0)
      (hneg.trans (hi _)) (by simp)
    rw [neg_zero, intervalIntegral.integral_same, sub_zero] at h
    rw [h, ← intervalIntegral.integral_const_mul]
    congr 1 with t
    rw [congrFun hfneg t, cosh, neg_mul]
    ring
  rw [h1, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hb := one_sub_sq_pos ht
  have hb' : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [hf, smul_eq_mul]
  rw [hb', cpow_def_of_ne_zero (ofReal_ne_zero.2 hb.ne'), ← ofReal_log hb.le]
  simp only [← exp_add, scaledPhase]
  congr 1
  push_cast
  ring

/-- **Normalized Poisson integral for modified Bessel I** (DLMF 10.32.2).
For `λ > 0` and order `ν = w + 1/2`, the saddle is `a = λ/(1 + √(1 + λ²))`.
After normalization the limit is the Gaussian factor times `exp(λa/2)`. -/
theorem tendsto_cpow_mul_exp_mul_integral_cosh {lam θ : ℝ} (hlam : 0 < lam) (hθ : θ < π / 2) :
    let a := lam / (1 + √(1 + lam ^ 2))
    Tendsto (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * exp (-((lam * a + Real.log (1 - a ^ 2) : ℝ) * w)) *
      (2 * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ w * cosh (lam * (w + 1 / 2) * t)))
      (cobounded ℂ ⊓ 𝓟 {w | |arg w| ≤ θ})
      (𝓝 ((√(π / ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) : ℂ) * exp (lam * a / 2))) := by
  intro a
  obtain ⟨ha0, ha1, hla⟩ := saddle_spec hlam
  have hε := Real.cos_pos_of_mem_Ioo (x := max 0 θ)
    ⟨(neg_lt_zero.mpr (by positivity)).trans_le (le_max_left _ _), max_lt (by positivity) hθ⟩
  have ha : a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ha1⟩
  have hba := one_sub_sq_pos ha
  have hcont : ContinuousOn (scaledPhase lam) (Ioo (-1) 1) := fun t ht ↦
    (hasDerivAt_scaledPhase lam (one_sub_sq_pos ht).ne').continuousAt.continuousWithinAt
  have hJ := TauCeti.tendsto_cpow_smul_setIntegral_cexp_neg_mul (S := Ioo (-1 : ℝ) 1)
    (P := fun t ↦ scaledPhase lam a - scaledPhase lam t) (q := fun t : ℝ ↦ exp (lam * t / 2))
    (a := a) (M := Real.exp (lam / 2)) hε (inv_pos.2 hba) (Ioo_mem_nhds ha.1 ha.2)
    ((continuousOn_const.sub hcont).aestronglyMeasurable measurableSet_Ioo)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ sq_div_le_scaledPhase_sub ha hla ht)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      rw [norm_exp, ← ofReal_mul, div_ofNat_re, ofReal_re, Real.exp_le_exp]
      nlinarith [ht.2])
    (by fun_prop) (tendsto_scaledPhase_sub_div_sq hla)
  have hsector : {w : ℂ | |arg w| ≤ θ} ⊆ {w | Real.cos (max 0 θ) * ‖w‖ ≤ w.re} := by
    intro w hw
    rw [mem_ofPred_eq, mul_comm, ← TauCeti.arg_mem_Icc_iff_norm_mul_cos_le_re
      ⟨le_max_left _ _, max_le (by positivity) (by linarith [Real.pi_pos])⟩]
    exact abs_le.mp (le_max_of_le_right hw)
  refine (hJ.mono_left (inf_le_inf_left _ (principal_mono.2 hsector))).congr' ?_
  filter_upwards [(TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le hθ).eventually_gt_atTop 0]
    with w hw
  have he := two_mul_integral_cosh_eq lam a (ν := w + 1 / 2) (by simp; linarith)
  rw [add_sub_cancel_right] at he
  rw [he, mul_comm (↑(lam * a + Real.log (1 - a ^ 2)) : ℂ)]
  simp only [scaledPhase, exp_neg, mul_assoc, inv_mul_cancel_left₀ (exp_ne_zero _), smul_eq_mul]

/-- The Poisson integral in the formula for `I_ν(λν)` tends to infinity in modulus
as `ν` tends to infinity in a closed sector inside the right half-plane. -/
theorem tendsto_integral_cosh_cobounded {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    Tendsto (fun ν : ℂ ↦
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t))
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}) (cobounded ℂ) := by
  let a := lam / (1 + √(1 + lam ^ 2))
  obtain ⟨ha0, ha1, hla⟩ := saddle_spec hlam
  have hba := one_sub_sq_pos (t := a) ⟨by linarith, ha1⟩
  have hG := scaledPhase_pos ha0 ha1 hla
  have hθ : π / 2 - δ / 2 < π / 2 := by linarith
  have hw := tendsto_add_const_cobounded_sector (-(1 / 2)) (θ := π / 2 - δ / 2)
    (θ' := π / 2 - δ) (by linarith)
  have hJ := tendsto_cpow_mul_exp_mul_integral_cosh hlam hθ
  have hL : (√(π / ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) : ℂ) * exp (lam * a / 2) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))) (exp_ne_zero _)
  have hd := TauCeti.isLittleO_cpow_mul_cexp_neg_mul_cpow_sector hG zero_lt_one hθ (1 / 2) 0
  simp only [one_mul, ofReal_one, cpow_one, Real.rpow_zero, isLittleO_one_iff] at hd
  have hi := ((hd.const_mul 2).div hJ hL).comp hw
  rw [mul_zero, zero_div] at hi
  have he := hw.eventually (hJ.eventually_ne hL)
  refine (tendsto_inv₀_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hi, ?_⟩)).congr' ?_
  · filter_upwards [he] with ν hν
    exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero_iff.mp hν).1) hν
  · filter_upwards [he] with ν hν
    simp only [Function.comp_apply, Pi.div_apply, inv_div, ← sub_eq_add_neg, sub_add_cancel]
    have hn := (mul_ne_zero_iff.mp hν).1
    rw [← mul_assoc _ (2 : ℂ), mul_comm _ (2 : ℂ)]
    exact mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hn)

end Complex
