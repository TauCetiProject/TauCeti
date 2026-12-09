/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Contour
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannSiegelTheta.Basic
import Mathlib.NumberTheory.LSeries.ZetaZeros
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Argument.Variation
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Polar

/-!
# The exact Riemann–von Mangoldt identity

At positive heights away from zero ordinates, the one-sided zeta zero count is
`N(T) = ϑ(T)/π + 1 + S(T)`. The continuous phase of the gamma factor contributes
the Riemann–Siegel theta term, and the phase of the pole-clearing polynomial
contributes the constant. The right-hand limit of `S` gives the discrepancy
at boundary heights, where the count includes the zeros at height `T`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., §9.3.
* R. P. Brent, D. J. Platt and T. S. Trudgian, *Accurate estimation of sums over
  zeros of the Riemann zeta-function*, §2.
-/

public section

open Complex ComplexConjugate Filter Set
open scoped Interval Real Topology

namespace TauCeti.LFunctions

/-- A logarithm of the factor multiplying zeta in the entire completion along the counting path. -/
private noncomputable def completionFactorLog (s : ℂ) : ℂ :=
  Complex.log s + Complex.log (s - 1) + (logGamma (s / 2) - s / 2 * (Real.log π : ℂ))

private theorem zetaEntireCompletion_eq_exp_completionFactorLog_mul {s : ℂ}
    (hs : s ∈ slitPlane) (hs₁ : s ≠ 1) :
    zetaEntireCompletion s = exp (completionFactorLog s) * riemannZeta s := by
  have hs₀ := slitPlane_ne_zero hs
  have hhalf : s / 2 ∈ slitPlane := div_ofReal_mem_slitPlane hs (two_pos : (0 : ℝ) < 2)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGamma : exp (logGamma (s / 2) - s / 2 * (Real.log π : ℂ)) = Gammaℝ s := by
    rw [Gammaℝ_def, cpow_def_of_ne_zero hπ, ← ofReal_log Real.pi_pos.le, ← exp_logGamma hhalf,
      ← exp_add]
    congr 1
    ring
  rw [completionFactorLog, exp_add, exp_add, exp_log hs₀, exp_log (sub_ne_zero.mpr hs₁), hGamma,
    zetaEntireCompletion_eq_mul hs₀ hs₁,
    riemannZeta_def_of_ne_zero hs₀]
  have hne : Gammaℝ s ≠ 0 := hGamma ▸ exp_ne_zero _
  rw [mul_assoc (s * (s - 1)), mul_comm (Gammaℝ s),
    div_mul_cancel₀ _ hne]

private theorem riemannZetaSPath_re_pos_and_sub_one_mem_slitPlane {T t : ℝ}
    (hT : T ≠ 0) (ht : t ≤ 2) :
    0 < (riemannZetaSPath T t).re ∧ riemannZetaSPath T t - 1 ∈ slitPlane := by
  rcases le_total t 1 with ht₁ | ht₁
  · rw [riemannZetaSPath_of_le_one ht₁]
    exact ⟨by simp, mem_slitPlane_iff.mpr (Or.inl (by simp))⟩
  · rw [riemannZetaSPath_of_one_le ht₁]
    refine ⟨?_, mem_slitPlane_iff.mpr (Or.inr (by simpa using hT))⟩
    norm_num [sub_re, mul_re, div_re]
    linarith

private theorem continuousOn_completionFactorLog_riemannZetaSPath {T : ℝ} (hT : T ≠ 0) :
    ContinuousOn (fun t ↦ completionFactorLog (riemannZetaSPath T t)) (Icc 0 2) := by
  have hp : ContinuousOn (riemannZetaSPath T) (Icc 0 2) := by
    simpa only [uIcc_of_le zero_le_two] using (isPiecewiseC1On_riemannZetaSPath T).continuousOn
  have hre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) : 0 < (riemannZetaSPath T t).re :=
    (riemannZetaSPath_re_pos_and_sub_one_mem_slitPlane hT ht.2).1
  have hhalf : MapsTo (fun t ↦ riemannZetaSPath T t / 2) (Icc 0 2) slitPlane := by
    intro t ht
    exact div_ofReal_mem_slitPlane (mem_slitPlane_iff.mpr (Or.inl (hre t ht)))
      (two_pos : (0 : ℝ) < 2)
  unfold completionFactorLog
  exact ((hp.clog (fun t ht ↦ mem_slitPlane_iff.mpr (Or.inl (hre t ht)))).add
    ((hp.sub continuousOn_const).clog fun _ ht ↦
      (riemannZetaSPath_re_pos_and_sub_one_mem_slitPlane hT ht.2).2)).add
    ((differentiableOn_logGamma.continuousOn.comp (hp.div_const 2) hhalf).sub
      ((hp.div_const 2).mul continuousOn_const))

private theorem im_completionFactorLog_criticalLine {T : ℝ} (hT : 0 ≤ T) :
    (completionFactorLog (1 / 2 + T * I)).im = π + riemannSiegelTheta T := by
  let s : ℂ := 1 / 2 + T * I
  have hpol : s - 1 = -conj s := by
    apply Complex.ext <;> norm_num [s, div_re, div_im]
  have hslit : s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by norm_num [s, div_re]))
  have harg : arg (s - 1) = -arg s + π := by
    have hneg : arg (-conj s) = arg (conj s) + π := arg_neg_eq_arg_add_pi_iff.mpr (by
      rcases hT.eq_or_lt with h | h
      · exact Or.inr ⟨by simp [s, ← h], by norm_num [s, div_re]⟩
      · exact Or.inl (by simpa [s] using h))
    rw [hpol, hneg]
    simp only [arg_conj, slitPlane_arg_ne_pi hslit, ↓reduceIte]
  have hhalf : s / 2 = 1 / 4 + (T : ℂ) / 2 * I := by dsimp [s]; ring
  rw [completionFactorLog, add_im, add_im, log_im, log_im, harg, sub_im, hhalf,
    riemannSiegelTheta_eq_im_logGamma_sub]
  simp only [mul_im, ofReal_im, mul_zero, zero_add, add_im]
  norm_num [div_im]
  ring

/-- At a positive height away from zeta-zero ordinates, the number of completed zeta zeros
with `0 < Im ρ ≤ T`, counted with multiplicity, is `ϑ(T)/π + 1 + S(T)`. -/
theorem zeroCountingFunction_eq_theta_add_one_add_s {T : ℝ} (hT : 0 < T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    (riemannZetaData.zeroCountingFunction T : ℝ) =
      riemannSiegelTheta T / π + 1 + riemannZetaS T := by
  obtain ⟨θ, hθ, harg, hθ₀, hS⟩ := exists_riemannZetaS_eq_div_pi hT.ne' havoid
  let φ (t : ℝ) := (completionFactorLog (riemannZetaSPath T t)).im + θ t
  have hφ : ContinuousOn φ (Icc 0 2) :=
    (continuous_im.comp_continuousOn
      (continuousOn_completionFactorLog_riemannZetaSPath hT.ne')).add hθ
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      zetaEntireCompletion (riemannZetaSPath T t) =
        exp (completionFactorLog (riemannZetaSPath T t)) * riemannZeta (riemannZetaSPath T t) :=
    zetaEntireCompletion_eq_exp_completionFactorLog_mul (mem_slitPlane_iff.mpr (Or.inl
      (riemannZetaSPath_re_pos_and_sub_one_mem_slitPlane hT.ne' ht.2).1))
      (riemannZetaSPath_ne_one hT.ne' t)
  have hlift t (ht : t ∈ Icc (0 : ℝ) 2) :
      zetaEntireCompletion (riemannZetaSPath T t) =
        ‖zetaEntireCompletion (riemannZetaSPath T t)‖ * exp (I * φ t) := by
    rw [he t ht, norm_mul, ofReal_mul, ofReal_add, mul_add, exp_add]
    conv_lhs => rw [← norm_exp_mul_exp_im_mul_I, harg t ht, mul_comm _ I]
    ring
  have hu : uIcc (0 : ℝ) 2 = Icc 0 2 := uIcc_of_le zero_le_two
  have hint := (isPiecewiseC1On_riemannZetaSPath T).absolutelyContinuousOnInterval
    |>.integral_deriv_smul_logDeriv_eq_log_norm_add_I_mul_sub
      (fun t _ ↦ differentiable_zetaEntireCompletion.analyticAt (riemannZetaSPath T t))
      (fun t ht ↦ (he t (hu ▸ ht)).symm ▸
        mul_ne_zero (exp_ne_zero _) (riemannZeta_riemannZetaSPath_ne_zero havoid (hu ▸ ht).2))
      (hu ▸ hφ) (hu ▸ hlift)
  have hcount := pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion
    hT.le havoid
  rw [hint, add_im, ofReal_im, zero_add, I_mul_im, ofReal_re] at hcount
  simp only [φ, riemannZetaSPath_two, riemannZetaSPath_zero,
    im_completionFactorLog_criticalLine hT.le, hθ₀, add_zero] at hcount
  have hstart : (completionFactorLog 2).im = 0 := by
    norm_num [completionFactorLog, log_im, logGamma_one, arg_ofReal_of_nonneg]
  rw [hstart, sub_zero] at hcount
  rw [hS]
  field_simp [Real.pi_ne_zero]
  linarith

/-- All heights sufficiently close to `T` strictly from above avoid zeta zeros
on the right half of the critical strip. -/
theorem eventually_riemannZeta_ne_zero_on_half_strip_nhdsGT (T : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] T, ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + t * I) ≠ 0 := by
  let R := Icc (1 / 2 : ℝ) 1 ×ℂ Icc T (T + 1)
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hfinite := (hR.inter_riemannZetaZeros_finite).image im
  have hcofinite := (nhdsGT_le_nhdsNE T).trans (nhdsNE_le_cofinite T)
  have hmiss := hfinite.eventually_cofinite_notMem.filter_mono hcofinite
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one T), hmiss] with t ht hnot σ hσ hz
  have hmem : (σ + t * I : ℂ) ∈ R := by
    simpa [R, mem_reProdIm] using And.intro (Ico_subset_Icc_self hσ) (Ioo_subset_Icc_self ht)
  exact hnot ⟨σ + t * I, ⟨hmem, hz⟩, by simp⟩

/-- The right-hand limit of the zeta argument term gives the exact count discrepancy
at every nonnegative height, including the full multiplicity at a zero ordinate. -/
theorem tendsto_riemannZetaS_nhdsGT {T : ℝ} (hT : 0 ≤ T) :
    Tendsto riemannZetaS (𝓝[>] T)
      (𝓝 ((riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta T / π - 1)) := by
  have hcount := (riemannZetaData.eventuallyEq_zeroCountingFunction_nhdsGE T).filter_mono
    (nhdsWithin_mono T Ioi_subset_Ici_self)
  have he : riemannZetaS =ᶠ[𝓝[>] T]
      fun t ↦ (riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta t / π - 1 := by
    filter_upwards [eventually_riemannZeta_ne_zero_on_half_strip_nhdsGT T,
      self_mem_nhdsWithin, hcount] with t ht htT hc
    have hf := zeroCountingFunction_eq_theta_add_one_add_s (hT.trans_lt htT) ht
    rw [hc] at hf
    linarith
  have hcont : Continuous (fun t ↦
      (riemannZetaData.zeroCountingFunction T : ℝ) - riemannSiegelTheta t / π - 1) :=
    (continuous_const.sub (continuous_riemannSiegelTheta.div_const _)).sub continuous_const
  exact (hcont.continuousWithinAt.tendsto).congr' he.symm

end TauCeti.LFunctions
