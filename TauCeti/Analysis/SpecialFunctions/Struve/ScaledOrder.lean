/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import Mathlib.Analysis.Calculus.LHopital
import TauCeti.Analysis.Asymptotics.LaplaceMethod.ComplexParameter
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.SpecialFunctions.Bessel.PoissonI
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Struve.KM
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The modified Struve function when the argument is a multiple of a large order

For fixed `λ > 0`, `𝐋_ν(λν) ∼ I_ν(λν)` as `ν → ∞` in a closed sector `|arg ν| ≤ π/2 − δ`, `δ > 0`
(DLMF 11.6.9).

By Poisson's integrals, with `w = ν − 1/2`,

`I_ν(λν) = C ∫_{-1}^1 (1 − t²)^w e^{λνt} dt`,
`𝐋_ν(λν) − I_ν(λν) = −2C ∫_0^1 (1 − t²)^w e^{−λνt} dt`

with the same factor `C`. The second integral is at most `1` in modulus. The integrand of the first
is `e^{w g(t)} e^{λt/2}` with `g(t) = λt + log (1 − t²)`, which has a single maximum on `(−1, 1)`,
at the `a ∈ (0, 1)` with `λ(1 − a²) = 2a`, and `g(a) > 0`. By Laplace's method the first integral
is a nonzero constant times `w^{-1/2} e^{w g(a)}`, up to a factor tending to `1`, so it tends to
`∞`.

## Main results

* `Complex.struveL_isEquivalent_besselI`: `𝐋_ν(λν) ∼ I_ν(λν)`.

## References

* *NIST Digital Library of Mathematical Functions*, §11.6(iii), <https://dlmf.nist.gov/11.6.iii>.

The proof is adapted from B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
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
private theorem exists_saddle {lam : ℝ} (hlam : 0 < lam) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ lam * (1 - a ^ 2) = 2 * a := by
  have hs : √(1 + lam ^ 2) ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (1 + lam ^ 2)
  set s := √(1 + lam ^ 2)
  have hden : 0 < 1 + s := by positivity
  refine ⟨lam / (1 + s), by positivity, (div_lt_one hden).2 (by nlinarith), ?_⟩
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
  rw [hb', cpow_def_of_ne_zero (ofReal_ne_zero.2 hb.ne'), ← ofReal_log hb.le, ← exp_add, ← exp_add,
    ← exp_add, scaledPhase, scaledPhase]
  congr 1
  push_cast
  ring

/-- The small integral is at most `1` in modulus. -/
private theorem norm_integral_exp_neg_le {lam : ℝ} (hlam : 0 ≤ lam) {ν : ℂ} (hν : 1 / 2 ≤ ν.re) :
    ‖∫ t in (0 : ℝ)..1, exp (-(lam * ν * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := 1) ?_).trans (by simp)
  filter_upwards [Measure.ae_ne volume 1] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have hb : 0 < 1 - t ^ 2 := one_sub_sq_pos ⟨by linarith [ht.1], ht.2.lt_of_ne ht1⟩
  have hb' : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hb', norm_cpow_eq_rpow_re_of_pos hb, norm_exp]
  have h1 : Real.exp (-(lam * ν * t)).re ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_re, re_mul_ofReal, re_ofReal_mul]
    have := ht.1
    have : 0 ≤ ν.re := by linarith
    exact neg_nonpos.2 (by positivity)
  exact (mul_le_of_le_one_left (by positivity) h1).trans
    (Real.rpow_le_one hb.le (by nlinarith) (by simpa using hν))

/-- If `ν → ∞` in `|arg ν| ≤ π/2 − δ`, then `ν − 1/2 → ∞` in a sector `ε |w| ≤ Re w`. -/
private theorem exists_tendsto_sub_half {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, Tendsto (fun ν : ℂ ↦ ν - 1 / 2) (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ})
      (cobounded ℂ ⊓ 𝓟 {w | ε * ‖w‖ ≤ w.re}) := by
  have hθ : π / 2 - δ < π / 2 := by linarith
  have hre := TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le hθ
  obtain ⟨C, hC, hb⟩ := ((TauCeti.isTheta_re_norm_principal_abs_arg_le hθ).2.mono
    (inf_le_right (a := cobounded ℂ))).exists_pos
  refine ⟨(2 * C)⁻¹, by positivity, tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩⟩
  · exact (tendsto_sub_const_cobounded _).mono_left inf_le_left
  · filter_upwards [hb.bound, hre.eventually_ge_atTop (1 + (2 * C)⁻¹)] with ν h1 h2
    have hpos : 0 < (2 * C)⁻¹ := by positivity
    rw [norm_norm, Real.norm_of_nonneg (by linarith)] at h1
    have h3 : ‖ν - 1 / 2‖ ≤ C * ν.re + 1 / 2 := (norm_sub_le _ _).trans (by norm_num; exact h1)
    have h4 : (2 * C)⁻¹ * ‖ν - 1 / 2‖ ≤ ν.re / 2 + (2 * C)⁻¹ / 2 :=
      (mul_le_mul_of_nonneg_left h3 hpos.le).trans_eq (by field_simp)
    have h5 : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
    rw [h5]
    linarith

/-- `e^{-wG} w^{1/2} → 0` as `w → ∞` with `ε |w| ≤ Re w`, for `G > 0`. -/
private theorem tendsto_exp_neg_mul_mul_cpow {ε G : ℝ} (hε : 0 < ε) (hG : 0 < G) :
    Tendsto (fun w : ℂ ↦ exp (-(w * G)) * w ^ (1 / 2 : ℂ))
      (cobounded ℂ ⊓ 𝓟 {w | ε * ‖w‖ ≤ w.re}) (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (ε * G) (by positivity)).comp
    tendsto_norm_cobounded_atTop).mono_left (inf_le_left (b := 𝓟 {w : ℂ | ε * ‖w‖ ≤ w.re}))
  refine squeeze_zero_norm' ?_ h
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  rw [norm_mul, norm_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, norm_cpow_real,
    mul_comm, neg_re, re_mul_ofReal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := mul_le_mul_of_nonneg_right hw hG.le
  linarith

/-- The large integral tends to `∞`. -/
private theorem tendsto_integral_cosh_cobounded {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    Tendsto (fun ν : ℂ ↦
        ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t))
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}) (cobounded ℂ) := by
  obtain ⟨a, ha0, ha1, hla⟩ := exists_saddle hlam
  obtain ⟨ε, hε, hw⟩ := exists_tendsto_sub_half hδ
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
  have hL : (√(π / ((1 + a ^ 2) / (1 - a ^ 2) ^ 2)) : ℂ) • exp (lam * a / 2) ≠ 0 :=
    smul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))) (exp_ne_zero _)
  have h := (((tendsto_exp_neg_mul_mul_cpow hε (scaledPhase_pos ha0 ha1 hla)).mul
    (hJ.inv₀ hL)).const_mul 2).comp hw
  rw [zero_mul, mul_zero] at h
  have hre := TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le (sub_lt_self (π / 2) hδ)
  have hev : ∀ᶠ ν : ℂ in cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}, _ :=
    (hre.eventually_gt_atTop (1 / 2)).and (hw.eventually (hJ.eventually_ne hL))
  have h2 {ν : ℂ} (hν : 1 / 2 < ν.re) := two_mul_integral_cosh_eq lam a (ν := ν) (by linarith)
  have hinv := tendsto_nhdsWithin_iff (s := {(0 : ℂ)}ᶜ).2 ⟨h.congr' ?_, hev.mono fun ν hν ↦
    inv_ne_zero (a := ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t))
      fun h0 ↦ ?_⟩
  · simpa [Function.comp_def] using tendsto_inv₀_nhdsNE_zero.comp hinv
  · filter_upwards [hev] with ν ⟨hν, hν'⟩
    rw [Function.comp_apply, eq_comm, inv_eq_iff_eq_inv, eq_comm]
    have h3 := h2 hν
    obtain ⟨hr, hJ0⟩ := smul_ne_zero_iff.1 hν'
    generalize ∫ t in Ioo (-1 : ℝ) 1,
      exp (-(ν - 1 / 2) * ((scaledPhase lam a - scaledPhase lam t : ℝ) : ℂ)) •
        exp (lam * t / 2) = J at h3 hJ0 ⊢
    rw [← mul_right_inj' (two_ne_zero' ℂ), h3, exp_neg, smul_eq_mul]
    generalize (ν - 1 / 2) ^ (1 / 2 : ℂ) = r at hr ⊢
    field_simp
  · have h3 := h2 hν.1
    rw [h0, mul_zero, eq_comm] at h3
    exact (smul_ne_zero_iff.1 hν.2).2 ((mul_eq_zero.1 h3).resolve_left (exp_ne_zero _))

/-- **`𝐋_ν(λν) ∼ I_ν(λν)`** (DLMF 11.6.9): for fixed `λ > 0` and `δ > 0`, as `ν → ∞` in the sector
`|arg ν| ≤ π/2 − δ`. -/
theorem struveL_isEquivalent_besselI {lam : ℝ} (hlam : 0 < lam) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν ↦ struveL ν (lam * ν)) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}]
      fun ν ↦ besselI ν (lam * ν) := by
  have hA := tendsto_integral_cosh_cobounded hlam hδ
  have hre := TauCeti.tendsto_re_cobounded_inf_principal_abs_arg_le (sub_lt_self (π / 2) hδ)
  have hν := hre.eventually_ge_atTop (1 / 2)
  have hA0 := tendsto_inv₀_cobounded.comp hA
  -- the quotient of the two integrals tends to `0`
  have hBA : Tendsto (fun ν : ℂ ↦
      -(∫ t in (0 : ℝ)..1, exp (-(lam * ν * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) *
        (∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t))⁻¹)
      (cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π / 2 - δ}) (𝓝 0) := by
    refine squeeze_zero_norm' (hν.mono fun ν h ↦ ?_) (norm_zero (E := ℂ) ▸ hA0.norm)
    rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_integral_exp_neg_le hlam.le h)
  refine isLittleO_iff_exists_eq_mul.2 ⟨_, hBA, ?_⟩
  filter_upwards [hν, hA.eventually (eventually_ne_cobounded 0)] with ν h hne
  rw [Pi.sub_apply, ← struveM_def, Pi.mul_apply, struveM_eq_integral (by linarith),
    besselI_eq_integral (by linarith)]
  generalize ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (lam * ν * t) = A at hne ⊢
  linear_combination (2 * (lam * ν / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
    ∫ t in (0 : ℝ)..1, exp (-(lam * ν * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) *
      inv_mul_cancel₀ hne

end Complex
