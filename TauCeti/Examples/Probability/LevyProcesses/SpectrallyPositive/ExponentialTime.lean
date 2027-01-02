/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Brownian
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.ExponentialTime
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.BrownianMotion.LogLaplace
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Gaussian
import TauCeti.Probability.LevyProcesses.ExponentialTime
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Examples: spectrally positive Lévy processes at an independent exponential time

Instances of the splitting of a spectrally positive Lévy process `X` at its infimum `I_e` before an
independent exponential time `e` of rate `q > 0`.

* For `√2 B`, with `B` a Brownian motion, the depth `-I_e` and the height `X_e - I_e` are
  independent and both are exponential of rate `√q`. The law of `-X_e` on the event `X_e < 0` is
  half the exponential law of rate `√q`.
* For every spectrally positive Lévy process, the splitting is written with explicit exponential
  densities on `(0, ∞)`.
* For the drift `-c t` with `c > 0`, the height vanishes and `-I_e = c e` is exponential of rate
  `q / c`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Cadlag TauCeti.Probability
open scoped ENNReal NNReal

variable {Q : Measure (Cadlag ℝ)} {q : ℝ}

namespace ProbabilityTheory.IsBrownianReal

/-- If the coordinate process is `√2 B` for a Brownian motion `B`, then it is spectrally positive,
its Laplace exponent is `s²` and the right inverse of this exponent is `√q`. -/
theorem isSpectrallyPositive_sqrt_two_mul
    (hB : IsBrownianReal (fun t (x : Cadlag ℝ) ↦ x t / √2) Q) :
    IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q ∧
      (∀ s, logLaplace (Q.map fun x ↦ x 1) s = s ^ 2) ∧
      logLaplaceRightInv (Q.map fun x ↦ x 1) = fun q ↦ √q := by
  have h2 (y : ℝ) : √2 * (y / √2) = y := mul_div_cancel₀ y (by positivity)
  refine ⟨?_, fun s ↦ ?_, funext fun q ↦ ?_⟩
  · simpa [h2] using hB.isSpectrallyPositive_affine
      (fun t ↦ (measurable_eval t).div_const _) 0 (σ := √2) (by positivity)
  · simpa [h2] using hB.toIsPreBrownianReal.logLaplace_map_const_mul √2 s
  · simpa [h2] using hB.toIsPreBrownianReal.logLaplaceRightInv_map_const_mul √2 q

/-- **Brownian motion with variance `2 t`.** Let the coordinate process `X` be `√2 B` for a Brownian
motion `B`. At an independent exponential time of rate `q > 0`, the depth `-I` of the infimum is
exponential of rate `√q` and independent of the height `X - I` above it. The law of `-X` on the
event `X < 0` is half the exponential law of rate `√q`. -/
example (hB : IsBrownianReal (fun t (x : Cadlag ℝ) ↦ x t / √2) Q) (hq : 0 < q) :
    HasLaw (fun p : ℝ≥0 × Cadlag ℝ ↦ -runningInf p.2 p.1) (expMeasure √q)
        ((nnrealExpMeasure q).prod Q) ∧
      IndepFun (fun p : ℝ≥0 × Cadlag ℝ ↦ -runningInf p.2 p.1) (fun p ↦ reflected p.2 p.1)
        ((nnrealExpMeasure q).prod Q) ∧
      ∀ f : ℝ → ℝ≥0∞, Measurable f →
        ∫⁻ t, ∫⁻ x in {x | x t < 0}, f (-x t) ∂Q ∂nnrealExpMeasure q =
          ENNReal.ofReal (1 / 2) * ∫⁻ a, f a ∂expMeasure √q := by
  obtain ⟨hQ, -, hΦ⟩ := hB.isSpectrallyPositive_sqrt_two_mul
  have hhalf : q * deriv (fun q ↦ √q) q / √q = 1 / 2 := by
    rw [(Real.hasDerivAt_sqrt hq.ne').deriv]
    field_simp
    rw [Real.sq_sqrt hq.le]
  exact ⟨by simpa only [hΦ] using hQ.hasLaw_neg_runningInf_nnrealExpMeasure_prod hq,
    hQ.isLevyProcess.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod q, fun f hf ↦ by
      simpa only [hΦ, hhalf] using hQ.lintegral_exp_setLIntegral_eval_lt_zero q hf⟩

/-- **The height of `√2 B` above its infimum.** At an independent exponential time of rate `q > 0`,
the height `X - I` of `X = √2 B` above its infimum is exponential of rate `√q`, like the depth of
the infimum. -/
example (hB : IsBrownianReal (fun t (x : Cadlag ℝ) ↦ x t / √2) Q) (hq : 0 < q) :
    HasLaw (fun p : ℝ≥0 × Cadlag ℝ ↦ reflected p.2 p.1) (expMeasure √q)
      ((nnrealExpMeasure q).prod Q) := by
  obtain ⟨hQ, hψ, hΦ⟩ := hB.isSpectrallyPositive_sqrt_two_mul
  have hsq : 0 < √q := Real.sqrt_pos.2 hq
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  have := isProbabilityMeasure_expMeasure hsq
  have hD : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ reflected p.2 p.1 :=
    measurable_reflected₂.comp measurable_swap
  have : IsProbabilityMeasure (((nnrealExpMeasure q).prod Q).map fun p ↦ reflected p.2 p.1) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  -- The transform of the height at every `s > 0` is `√q / (√q + s)`.
  have hmgf (s : ℝ) (hs : 0 < s) : mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ reflected p.2 p.1)
      ((nnrealExpMeasure q).prod Q) (-s) = √q / (√q + s) := by
    rcases eq_or_ne s √q with rfl | hne
    · have h := hQ.mgf_reflected_nnrealExpMeasure_prod_neg_logLaplaceRightInv hq.le
      simp only [hΦ, (Real.hasDerivAt_sqrt hq.ne').deriv] at h
      rw [h]
      field_simp
      rw [Real.sq_sqrt hq.le]
      ring
    · have h := hQ.sub_logLaplace_mul_mgf_reflected_nnrealExpMeasure_prod hq.le hs.le
      simp only [hΦ, hψ] at h
      have hfac : q - s ^ 2 = (√q - s) * (√q + s) := by
        linear_combination -Real.sq_sqrt hq.le
      have hqq : q * (√q - s) / √q = (√q - s) * √q := by
        rw [mul_div_right_comm, Real.div_sqrt, mul_comm]
      rw [hfac, hqq, mul_assoc] at h
      exact eq_div_of_mul_eq (by positivity)
        ((mul_comm _ _).trans (mul_left_cancel₀ (sub_ne_zero.2 hne.symm) h))
  refine ⟨hD.aemeasurable, Measure.ext_of_eqOn_logLaplace (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    fun s hs ↦ ?_⟩
  · exact (integrable_map_measure (by fun_prop) hD.aemeasurable).2
      (integrable_exp_mul_of_ge (-s) 0 (neg_nonpos.2 hs.le) hD.aemeasurable
        (.of_forall fun p ↦ reflected_nonneg p.2 p.1))
  · exact (integrable_exp_mul_expMeasure_iff hsq).2 (by linarith)
  · have hs' : 0 < s := hs
    rw [logLaplace_eq_log_mgf, logLaplace_eq_log_mgf, mgf_id_map hD.aemeasurable, hmgf s hs',
      mgf_id_expMeasure hsq (by linarith), sub_neg_eq_add]

end ProbabilityTheory.IsBrownianReal

namespace TauCeti.Examples.SpectrallyPositive

/-- **The splitting with explicit densities.** For a spectrally positive Lévy process and `q > 0`,
`lintegral_exp_runningInf_reflected` in terms of the densities `q e^{-q t}` of the time and
`Φ(q) e^{-Φ(q) a}` of the depth of the infimum. For `q ≤ 0` both sides are zero. -/
example (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-(q * t))) *
        ∫⁻ x, f (-runningInf x t.toNNReal) * g (reflected x t.toNNReal) ∂Q =
      (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (logLaplaceRightInv (Q.map fun x ↦ x 1) q *
          Real.exp (-(logLaplaceRightInv (Q.map fun x ↦ x 1) q * a))) * f a) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-(q * t))) *
          ∫⁻ x, g (reflected x t.toNNReal) ∂Q := by
  rw [← lintegral_nnrealExpMeasure_eq_lintegral_Ioi q fun t ↦
      ∫⁻ x, f (-runningInf x t) * g (reflected x t) ∂Q,
    ← lintegral_nnrealExpMeasure_eq_lintegral_Ioi q fun t ↦ ∫⁻ x, g (reflected x t) ∂Q,
    ← lintegral_expMeasure_eq_lintegral_Ioi _ f]
  exact hQ.lintegral_exp_runningInf_reflected q hf hg

/-- **A negative drift.** If almost every path is `t ↦ -c t` with `c > 0`, then at an independent
exponential time `e` of rate `q > 0` the height above the infimum vanishes, and the depth `c e` of
the infimum is exponential of rate `q / c`. -/
example [IsProbabilityMeasure Q] {c : ℝ} (hc : 0 < c) (hx : ∀ᵐ x ∂Q, ∀ t : ℝ≥0, x t = -c * t)
    (hq : 0 < q) :
    (∀ᵐ x ∂Q, ∀ t, reflected x t = 0) ∧
      HasLaw (fun p : ℝ≥0 × Cadlag ℝ ↦ -runningInf p.2 p.1) (expMeasure (q / c))
        ((nnrealExpMeasure q).prod Q) := by
  have hlevy : IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q :=
    ⟨(IsLevyProcess.drift (-c)).toIsLevyProcessInLaw.congr measurable_eval
      fun t ↦ hx.mono fun x h ↦ (h t).symm, .of_forall fun x ↦ x.isCadlag⟩
  have hdirac : Q.map (fun x ↦ x 1) = Measure.dirac (-c) := by
    rw [Measure.map_congr (hx.mono fun x h ↦ h 1)]
    simp
  have hT : HasLevyTriplet (Q.map fun x ↦ x 1) (.gaussian (-c) 0) := by
    rw [hdirac]
    simp
  have hQ := (isSpectrallyPositive_iff hlevy hT).2 (by simp [hc])
  have hΦ : logLaplaceRightInv (Q.map fun x ↦ x 1) q = q / c := by
    rw [hdirac, logLaplaceRightInv_dirac_neg hc.le hq.le]
  refine ⟨hx.mono fun x h t ↦ ?_, hΦ ▸ hQ.hasLaw_neg_runningInf_nnrealExpMeasure_prod hq⟩
  have hle : x t ≤ runningInf x t := (le_runningInf_iff x).2 fun s hst ↦ by
    rw [h, h]
    exact mul_le_mul_of_nonpos_left (NNReal.coe_le_coe.2 hst) (neg_nonpos.2 hc.le)
  rw [reflected_apply, (runningInf_le x le_rfl).antisymm hle, sub_self]

end TauCeti.Examples.SpectrallyPositive
