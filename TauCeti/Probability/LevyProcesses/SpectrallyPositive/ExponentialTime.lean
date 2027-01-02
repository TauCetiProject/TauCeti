/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.RightInverse
public import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.Distributions.Exponential.Independence
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.LevyProcesses.ExponentialTime
import TauCeti.Probability.LevyProcesses.LogLaplace
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.FirstPassage
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.LogLaplace
import TauCeti.Probability.LevyProcesses.SpectrallyPositive.Triplet
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# A spectrally positive Lévy process at an independent exponential time

Let the coordinate process `X` on the space of real càdlàg paths be a spectrally positive Lévy
process under the law `Q`, with running infimum `I` and Laplace exponent `ψ(s) = log E e^{-s X_1}`.
Let `Φ` be the right inverse of `ψ` (`TauCeti.logLaplaceRightInv`), and let `e` be an independent
exponential time of rate `q > 0`. Here `e` is the first coordinate on the product of `ℝ≥0`, with the
law `TauCeti.Probability.nnrealExpMeasure q`, and of the path space with the law `Q`.

The path splits at its infimum before `e`: the depth `-I_e` of the infimum is exponential of rate
`Φ(q)` (`TauCeti.IsSpectrallyPositive.hasLaw_neg_runningInf_nnrealExpMeasure_prod`), and it is
independent of the height `X_e - I_e` above the infimum
(`TauCeti.IsSpectrallyPositive.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod`). Indeed
`-I_e > a` when the first-passage time `T` below `-a` is before `e`. By the strong Markov property
and the lack of memory of `e`, the height at time `e` is then independent of this event, whose
probability `E[e^{-q T}; T < ∞] = e^{-a Φ(q)}` is known.

Consequently the law of `X_e - I_e` is explicit through its Laplace transform,
`E e^{-s (X_e - I_e)} = q (Φ(q) - s) / (Φ(q) (q - ψ(s)))` for `s ≥ 0` with `s ≠ Φ(q)`, and
`q Φ'(q) / Φ(q)` at `s = Φ(q)`. The law of `X_e` has on `(-∞, 0)` the density
`q Φ'(q) e^{Φ(q) y}`.

## Main results

* `TauCeti.IsSpectrallyPositive.lintegral_exp_runningInf_reflected`: the splitting at an
  independent exponential time, for integrals of products of functions of `-I_e` and `X_e - I_e`.
* `TauCeti.IsSpectrallyPositive.mgf_eval_nnrealExpMeasure_prod`:
  `E e^{-s X_e} = q / (q - ψ(s))` for `s ≥ 0` with `ψ(s) < q`.
* `TauCeti.IsSpectrallyPositive.sub_logLaplace_mul_mgf_reflected_nnrealExpMeasure_prod`,
  `TauCeti.IsSpectrallyPositive.mgf_reflected_nnrealExpMeasure_prod_neg_logLaplaceRightInv`: the
  Laplace transform of `X_e - I_e`.
* `TauCeti.IsSpectrallyPositive.lintegral_exp_setLIntegral_eval_lt_zero`: the law of `X_e` on the
  negative half-line.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 6.15 (i) and (8.4) (for the dual process `-X`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Theorem VI.5 (i), Corollary VII.2 (i) and Theorem VII.4 (i) (for the dual process `-X`).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.IsSpectrallyPositive

variable {Q : Measure (Cadlag ℝ)} {q s : ℝ}

/-- For `q > 0` and every real `a`, the transform `E[e^{-q T}; T < ∞]` of the first-passage time `T`
below `-a` is the probability that an exponential variable of rate `Φ(q)` exceeds `a`. Both are `1`
when `a < 0`. -/
private theorem setLIntegral_exp_firstPassageBelow_eq_expMeasure_Ioi
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 < q) (a : ℝ) :
    ∫⁻ x in {x | Cadlag.firstPassageBelow a x ≠ ⊤},
        ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a x).toReal))) ∂Q =
      expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q) (Ioi a) := by
  rw [measure_Ioi_expMeasure (hQ.logLaplaceRightInv_pos hq)]
  split_ifs with ha
  · rw [hQ.lintegral_exp_firstPassageBelow ha hq.le, mul_comm]
  · have := hQ.isLevyProcess.isProbabilityMeasure
    have hT : ∀ᵐ x ∂Q, Cadlag.firstPassageBelow a x = 0 :=
      hQ.isLevyProcess.ae_eval_zero.mono fun x hx ↦
        Cadlag.firstPassageBelow_eq_zero_of_apply_zero_lt (by simpa [hx] using ha)
    rw [Measure.restrict_eq_self_of_ae_mem (hT.mono fun x hx ↦ hx.trans_ne ENNReal.zero_ne_top),
      lintegral_congr_ae (hT.mono fun x hx ↦ by rw [hx])]
    simp

/-- On the event that the height `X_e - I_e` lies in `B`, the law of the depth `-I_e` is the
exponential law of rate `Φ(q)` times the probability of this event. -/
private theorem hasLaw_restrict_neg_runningInf
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 < q) {B : Set ℝ}
    (hB : MeasurableSet B) :
    HasLaw (fun p : ℝ≥0 × Cadlag ℝ ↦ -Cadlag.runningInf p.2 p.1)
      ((nnrealExpMeasure q).prod Q ((fun p ↦ Cadlag.reflected p.2 p.1) ⁻¹' B) •
        expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q))
      (((nnrealExpMeasure q).prod Q).restrict ((fun p ↦ Cadlag.reflected p.2 p.1) ⁻¹' B)) := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure (hQ.logLaplaceRightInv_pos hq)
  have hI : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ -Cadlag.runningInf p.2 p.1 :=
    (Cadlag.measurable_runningInf₂.comp measurable_swap).neg
  have hR : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.reflected p.2 p.1 :=
    Cadlag.measurable_reflected₂.comp measurable_swap
  refine ⟨hI.aemeasurable, ext_of_generate_finite _
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ)) isPiSystem_Ioi ?_ ?_⟩
  · rintro _ ⟨a, rfl⟩
    have h := hQ.isLevyProcess.setLIntegral_reflected_nnrealExpMeasure_prod (Y := fun x ↦ x) a q
      (measurable_one.indicator hB)
    have hind (ρ : Measure (ℝ≥0 × Cadlag ℝ)) :
        ∫⁻ p, B.indicator 1 (Cadlag.reflected p.2 p.1) ∂ρ =
          ρ ((fun p ↦ Cadlag.reflected p.2 p.1) ⁻¹' B) :=
      (lintegral_indicator_const_comp hR hB 1).trans (one_mul _)
    rw [hind, hind, hQ.setLIntegral_exp_firstPassageBelow_eq_expMeasure_Ioi hq,
      Measure.restrict_apply (hR hB), inter_comm] at h
    rw [Measure.map_apply hI measurableSet_Ioi, Measure.restrict_apply (hI measurableSet_Ioi),
      smul_apply, smul_eq_mul, mul_comm, ← h, Ioi, preimage_ofPred_eq]
  · simp [Measure.map_apply hI]

/-- **The depth of the infimum at an independent exponential time.** For a spectrally positive Lévy
process with running infimum `I`, and an independent exponential time `e` of rate `q > 0`, the
variable `-I_e` is exponential of rate `Φ(q)`, where `Φ` is the right inverse of the Laplace
exponent. -/
theorem hasLaw_neg_runningInf_nnrealExpMeasure_prod
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 < q) :
    HasLaw (fun p : ℝ≥0 × Cadlag ℝ ↦ -Cadlag.runningInf p.2 p.1)
      (expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q)) ((nnrealExpMeasure q).prod Q) := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  simpa using hQ.hasLaw_restrict_neg_runningInf hq .univ

/-- **Independence of the depth of the infimum and of the height above it.** For a spectrally
positive Lévy process `X` with running infimum `I`, and an independent exponential time `e` of rate
`q > 0`, the variables `-I_e` and `X_e - I_e` are independent. For `q ≤ 0` the exponential measure
is zero and the statement is trivial. -/
theorem indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (q : ℝ) :
    IndepFun (fun p : ℝ≥0 × Cadlag ℝ ↦ -Cadlag.runningInf p.2 p.1)
      (fun p ↦ Cadlag.reflected p.2 p.1) ((nnrealExpMeasure q).prod Q) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [nnrealExpMeasure_of_nonpos hq, Measure.zero_prod]
    exact indepFun_iff_measure_inter_preimage_eq_mul.2 fun _ _ _ _ ↦ by simp
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  refine (IndepFun_iff_Indep _ _ _).2 (indep_comap_of_forall_hasLaw_restrict
    (ν := expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q)) ?_)
  rintro _ ⟨B, hB, rfl⟩
  exact hQ.hasLaw_restrict_neg_runningInf hq hB

/-- **Splitting at an independent exponential time.** Let the coordinate process `X` be a spectrally
positive Lévy process under `Q`, with running infimum `I`, and let `Φ` be the right inverse of its
Laplace exponent. At an independent exponential time of rate `q > 0`, which is integrated out here,
`-I` is exponential of rate `Φ(q)` and independent of `X - I`. For `q ≤ 0` the exponential measure
is zero and so are both sides. -/
theorem lintegral_exp_runningInf_reflected
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (q : ℝ) {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ t, ∫⁻ x, f (-Cadlag.runningInf x t) * g (Cadlag.reflected x t) ∂Q ∂nnrealExpMeasure q =
      (∫⁻ a, f a ∂expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q)) *
        ∫⁻ t, ∫⁻ x, g (Cadlag.reflected x t) ∂Q ∂nnrealExpMeasure q := by
  rcases le_or_gt q 0 with hq | hq
  · simp [nnrealExpMeasure_of_nonpos hq]
  have := hQ.isLevyProcess.isProbabilityMeasure
  have hI : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ f (-Cadlag.runningInf p.2 p.1) :=
    hf.comp (Cadlag.measurable_runningInf₂.comp measurable_swap).neg
  have hR : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ g (Cadlag.reflected p.2 p.1) :=
    hg.comp (Cadlag.measurable_reflected₂.comp measurable_swap)
  rw [← lintegral_prod (fun p ↦ f (-Cadlag.runningInf p.2 p.1) * g (Cadlag.reflected p.2 p.1))
      (hI.mul hR).aemeasurable, ← lintegral_prod _ hR.aemeasurable,
    ← (hQ.hasLaw_neg_runningInf_nnrealExpMeasure_prod hq).lintegral_comp hf.aemeasurable]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hI hR
    ((hQ.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod q).comp hf hg)

/-- **The Laplace transform at an independent exponential time.** For a spectrally positive Lévy
process `X` with Laplace exponent `ψ`, and an independent exponential time `e` of rate `q > 0`,
`E e^{-s X_e} = q / (q - ψ(s))` for every `s ≥ 0` with `ψ(s) < q`. For `q = 0` the exponential
measure is zero and so are both sides. -/
theorem mgf_eval_nnrealExpMeasure_prod
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hψ : logLaplace (Q.map fun x ↦ x 1) s < q) :
    mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ p.2 p.1) ((nnrealExpMeasure q).prod Q) (-s) =
      q / (q - logLaplace (Q.map fun x ↦ x 1) s) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [nnrealExpMeasure_of_nonpos le_rfl, mgf]
  have := hQ.isLevyProcess.isProbabilityMeasure
  obtain ⟨T, hT⟩ := hQ.isLevyProcess.exists_hasLevyTriplet
  have hψT : logLaplace (Q.map fun x ↦ x 1) s = tripletLogLaplace T s := by
    simpa using (hQ.logLaplace_map_eq hT 1 hs).2
  have hmgf (t : ℝ≥0) : ∫ x, Real.exp (-s * x t) ∂Q = Real.exp (tripletLogLaplace T s * t) := by
    simpa only [mgf, mul_comm] using
      hQ.isLevyProcess.mgf_neg hT (hQ.ae_nonneg_levyMeasure hT) t hs
  rw [hψT] at hψ ⊢
  have hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hexp : Integrable (fun t : ℝ≥0 ↦ Real.exp (tripletLogLaplace T s * t))
      (nnrealExpMeasure q) := by
    have h := (integrable_exp_mul_expMeasure_iff hq).2 hψ
    rwa [← nnrealExpMeasure_map_coe, hcoe.integrable_map_iff] at h
  have hmeas : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ Real.exp (-s * p.2 p.1) :=
    ((Cadlag.measurable_eval₂.comp measurable_swap).const_mul (-s)).exp
  have hint : Integrable (fun p : ℝ≥0 × Cadlag ℝ ↦ Real.exp (-s * p.2 p.1))
      ((nnrealExpMeasure q).prod Q) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
      ⟨.of_forall fun t ↦ hQ.integrable_exp_neg_mul t hs, ?_⟩
    simpa only [Real.norm_eq_abs, Real.abs_exp, hmgf] using hexp
  rw [← mgf_id_expMeasure hq hψ, mgf, mgf, integral_prod _ hint, ← nnrealExpMeasure_map_coe,
    hcoe.integral_map]
  simp only [hmgf, id_eq]

/-- The case `0 < s < Φ(q)` of
`TauCeti.IsSpectrallyPositive.sub_logLaplace_mul_mgf_reflected_nnrealExpMeasure_prod`: divide the
transform of the path by that of its running infimum. -/
private theorem sub_logLaplace_mul_mgf_reflected_of_lt
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 < q) (hs : 0 < s)
    (hsq : s < logLaplaceRightInv (Q.map fun x ↦ x 1) q) :
    (q - logLaplace (Q.map fun x ↦ x 1) s) *
        mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.reflected p.2 p.1) ((nnrealExpMeasure q).prod Q) (-s) =
      q * (logLaplaceRightInv (Q.map fun x ↦ x 1) q - s) /
        logLaplaceRightInv (Q.map fun x ↦ x 1) q := by
  have := hQ.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (Q.map fun x ↦ x 1) :=
    (Measure.isProbabilityMeasure_map_iff (hQ.isLevyProcess.aemeasurable 1)).2 ‹_›
  have hΦ := hQ.logLaplaceRightInv_pos hq
  have hψ : logLaplace (Q.map fun x ↦ x 1) s < q :=
    logLaplace_lt_of_lt_logLaplaceRightInv (fun _ ↦ hQ.integrable_exp_neg_mul_map 1)
      (hQ.map_eval_Iio_zero_ne_zero one_ne_zero) hq hs.le hsq
  have hJ := hQ.hasLaw_neg_runningInf_nnrealExpMeasure_prod hq
  -- The path is the difference of the independent variables `X - I` and `-I`.
  have h := (hQ.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod q).symm.mgf_sub (t := -s)
    (Cadlag.measurable_reflected₂.comp measurable_swap).aestronglyMeasurable
    hJ.aemeasurable.aestronglyMeasurable
  have hsub (p : ℝ≥0 × Cadlag ℝ) :
      Cadlag.reflected p.2 p.1 - -Cadlag.runningInf p.2 p.1 = p.2 p.1 := by
    rw [Cadlag.reflected_apply, sub_neg_eq_add, sub_add_cancel]
  simp only [hsub] at h
  rw [hQ.mgf_eval_nnrealExpMeasure_prod hq.le hs.le hψ, neg_neg, hJ.mgf_expMeasure hΦ hsq] at h
  have h1 := (sub_pos.2 hψ).ne'
  have h2 := (sub_pos.2 hsq).ne'
  field_simp at h ⊢
  linarith

/-- **The Laplace transform of the height above the infimum.** For a spectrally positive Lévy
process `X` with running infimum `I` and Laplace exponent `ψ`, and an independent exponential time
`e` of rate `q > 0`, `(q - ψ(s)) E e^{-s (X_e - I_e)} = q (Φ(q) - s) / Φ(q)` for every `s ≥ 0`. At
`s = Φ(q)` both sides vanish; the transform at this point is given by
`TauCeti.IsSpectrallyPositive.mgf_reflected_nnrealExpMeasure_prod_neg_logLaplaceRightInv`. For
`q = 0` the exponential measure is zero and so are both sides. -/
theorem sub_logLaplace_mul_mgf_reflected_nnrealExpMeasure_prod
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    (q - logLaplace (Q.map fun x ↦ x 1) s) *
        mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.reflected p.2 p.1) ((nnrealExpMeasure q).prod Q) (-s) =
      q * (logLaplaceRightInv (Q.map fun x ↦ x 1) q - s) /
        logLaplaceRightInv (Q.map fun x ↦ x 1) q := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [nnrealExpMeasure_of_nonpos le_rfl, mgf]
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  have : IsProbabilityMeasure (Q.map fun x ↦ x 1) :=
    (Measure.isProbabilityMeasure_map_iff (hQ.isLevyProcess.aemeasurable 1)).2 ‹_›
  have hΦ := hQ.logLaplaceRightInv_pos hq
  rcases hs.eq_or_lt with rfl | hs
  · simp [hΦ.ne']
  -- Both sides are real-analytic in `s > 0`, and they agree on `(0, Φ(q))`.
  have hψ : AnalyticOnNhd ℝ (logLaplace (Q.map fun x ↦ x 1)) (Ioi 0) :=
    analyticOnNhd_logLaplace fun r hr ↦ hQ.integrable_exp_neg_mul_map 1 (le_of_lt hr)
  have hM : AnalyticOnNhd ℝ (fun r ↦ mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.reflected p.2 p.1)
      ((nnrealExpMeasure q).prod Q) (-r)) (Ioi 0) :=
    analyticOnNhd_mgf.comp (analyticOnNhd_id.neg (s := Ioi 0)) fun r hr ↦
      Iio_subset_interior_integrableExpSet 0
        (Cadlag.measurable_reflected₂.comp measurable_swap).aemeasurable
        (.of_forall fun p ↦ Cadlag.reflected_nonneg p.2 p.1) (neg_lt_zero.2 hr)
  exact ((analyticOnNhd_const.sub hψ).mul hM).eqOn_of_preconnected_of_eventuallyEq
    (g := fun r ↦ q * (logLaplaceRightInv (Q.map fun x ↦ x 1) q - r) /
      logLaplaceRightInv (Q.map fun x ↦ x 1) q) (fun r _ ↦ by fun_prop) isPreconnected_Ioi
    (half_pos hΦ) (Filter.eventually_of_mem (Ioo_mem_nhds (half_pos hΦ) (half_lt_self hΦ))
      fun r hr ↦ hQ.sub_logLaplace_mul_mgf_reflected_of_lt hq hr.1 hr.2) hs

/-- **The Laplace transform of the height above the infimum, at the root `Φ(q)`.** For a spectrally
positive Lévy process `X` with running infimum `I`, and an independent exponential time `e` of rate
`q > 0`, `E e^{-Φ(q) (X_e - I_e)} = q Φ'(q) / Φ(q)`. By
`TauCeti.IsSpectrallyPositive.lintegral_exp_setLIntegral_eval_lt_zero`, this is also the probability
that `X_e` is negative. For `q = 0` the exponential measure is zero and so are both sides. -/
theorem mgf_reflected_nnrealExpMeasure_prod_neg_logLaplaceRightInv
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (hq : 0 ≤ q) :
    mgf (fun p : ℝ≥0 × Cadlag ℝ ↦ Cadlag.reflected p.2 p.1) ((nnrealExpMeasure q).prod Q)
        (-logLaplaceRightInv (Q.map fun x ↦ x 1) q) =
      q * deriv (logLaplaceRightInv (Q.map fun x ↦ x 1)) q /
        logLaplaceRightInv (Q.map fun x ↦ x 1) q := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [nnrealExpMeasure_of_nonpos le_rfl, mgf]
  have := hQ.isLevyProcess.isProbabilityMeasure
  have : IsProbabilityMeasure (Q.map fun x ↦ x 1) :=
    (Measure.isProbabilityMeasure_map_iff (hQ.isLevyProcess.aemeasurable 1)).2 ‹_›
  have hint := fun s ↦ hQ.integrable_exp_neg_mul_map 1 (s := s)
  have hneg := hQ.map_eval_Iio_zero_ne_zero one_ne_zero
  let μ := (nnrealExpMeasure q).prod Q
  let D : ℝ≥0 × Cadlag ℝ → ℝ := fun p ↦ Cadlag.reflected p.2 p.1
  let ψ := logLaplace (Q.map fun x ↦ x 1)
  let Φ := logLaplaceRightInv (Q.map fun x ↦ x 1) q
  have hΦ : 0 < Φ := hQ.logLaplaceRightInv_pos hq
  have hψΦ : ψ Φ = q := hQ.logLaplaceRightInv_spec.1 q hq.le
  have hψ : HasDerivAt ψ (deriv ψ Φ) Φ :=
    (analyticOnNhd_logLaplace (fun r hr ↦ hint r hr.le) Φ hΦ).differentiableAt.hasDerivAt
  have hD : AEMeasurable D μ := (Cadlag.measurable_reflected₂.comp measurable_swap).aemeasurable
  have hM : DifferentiableAt ℝ (fun r ↦ mgf D μ (-r)) Φ :=
    (differentiableAt_mgf (Iio_subset_interior_integrableExpSet 0 hD
      (.of_forall fun p ↦ Cadlag.reflected_nonneg p.2 p.1) (neg_lt_zero.2 hΦ))).comp Φ
      differentiableAt_id.neg
  -- Differentiate both sides of the identity for the transform at the common root `Φ`.
  have hL := (hψ.const_sub q).mul hM.hasDerivAt
  have hR : HasDerivAt (fun r ↦ q * (Φ - r) / Φ) (q * -1 / Φ) Φ :=
    (((hasDerivAt_id Φ).const_sub Φ).const_mul q).div_const Φ
  have h := (hL.congr_of_eventuallyEq ((eventually_gt_nhds hΦ).mono fun r hr ↦
    (hQ.sub_logLaplace_mul_mgf_reflected_nnrealExpMeasure_prod hq.le (le_of_lt hr)).symm)).unique hR
  rw [hψΦ, sub_self, zero_mul, add_zero] at h
  have hderiv : deriv (logLaplaceRightInv (Q.map fun x ↦ x 1)) q = (deriv ψ Φ)⁻¹ :=
    (hasDerivAt_logLaplaceRightInv hint hneg hq).deriv
  have hψ0 : deriv ψ Φ ≠ 0 := (deriv_logLaplace_logLaplaceRightInv_pos hint hneg hq).ne'
  have hmgf : mgf D μ (-Φ) = q * (deriv ψ Φ)⁻¹ / Φ := by
    field_simp at h ⊢
    linarith
  simpa only [hderiv] using hmgf

/-- **The law on the negative half-line at an independent exponential time.** For a spectrally
positive Lévy process `X`, and an independent exponential time `e` of rate `q > 0`, which is
integrated out here, `X_e` is negative with probability `q Φ'(q) / Φ(q)`, and given this event
`-X_e` is exponential of rate `Φ(q)`. So `X_e` has the density `q Φ'(q) e^{Φ(q) y}` on `(-∞, 0)`.
For `q ≤ 0` the exponential measure is zero and so are both sides. -/
theorem lintegral_exp_setLIntegral_eval_lt_zero
    (hQ : IsSpectrallyPositive (fun t (x : Cadlag ℝ) ↦ x t) Q) (q : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, ∫⁻ x in {x | x t < 0}, f (-x t) ∂Q ∂nnrealExpMeasure q =
      ENNReal.ofReal (q * deriv (logLaplaceRightInv (Q.map fun x ↦ x 1)) q /
          logLaplaceRightInv (Q.map fun x ↦ x 1) q) *
        ∫⁻ a, f a ∂expMeasure (logLaplaceRightInv (Q.map fun x ↦ x 1) q) := by
  rcases le_or_gt q 0 with hq | hq
  · have := hQ.isLevyProcess.isProbabilityMeasure
    have hmono := monotone_logLaplaceRightInv (fun _ ↦ hQ.integrable_exp_neg_mul_map 1)
      (hQ.map_eval_Iio_zero_ne_zero one_ne_zero)
    rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hq hmono.deriv_nonneg) (logLaplaceRightInv_nonneg _ _))]
    simp [nnrealExpMeasure_of_nonpos hq]
  have := hQ.isLevyProcess.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  let μ := (nnrealExpMeasure q).prod Q
  let D : ℝ≥0 × Cadlag ℝ → ℝ := fun p ↦ Cadlag.reflected p.2 p.1
  let J : ℝ≥0 × Cadlag ℝ → ℝ := fun p ↦ -Cadlag.runningInf p.2 p.1
  have hX : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ p.2 p.1 :=
    Cadlag.measurable_eval₂.comp measurable_swap
  have hE : MeasurableSet {p : ℝ≥0 × Cadlag ℝ | p.2 p.1 < 0} := measurableSet_lt hX measurable_const
  have hD : Measurable D := Cadlag.measurable_reflected₂.comp measurable_swap
  have hJ := hQ.hasLaw_neg_runningInf_nnrealExpMeasure_prod hq
  have hind : IndepFun D J μ := (hQ.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod q).symm
  have hD0 : ∀ᵐ p ∂μ, 0 ≤ D p := .of_forall fun p ↦ Cadlag.reflected_nonneg p.2 p.1
  -- `-X = -I - D` is the excess of the exponential variable `-I` over the independent `D`.
  have hexcess (p : ℝ≥0 × Cadlag ℝ) : J p - D p = -p.2 p.1 := by
    simp only [J, D, Cadlag.reflected_apply]
    ring
  have hset : {p | D p < J p} = {p : ℝ≥0 × Cadlag ℝ | p.2 p.1 < 0} := by
    ext p
    rw [mem_ofPred_eq, mem_ofPred_eq, ← sub_pos, hexcess, neg_pos]
  have hprod : ∫⁻ t, ∫⁻ x in {x | x t < 0}, f (-x t) ∂Q ∂nnrealExpMeasure q =
      ∫⁻ p in {p | D p < J p}, f (J p - D p) ∂μ := by
    simp only [hset, hexcess]
    have hfX : Measurable fun p : ℝ≥0 × Cadlag ℝ ↦ f (-p.2 p.1) := hf.comp hX.neg
    rw [← lintegral_indicator hE, lintegral_prod _ (hfX.indicator hE).aemeasurable]
    simp only [lintegral_indicator_prodMk hE, preimage_ofPred_eq]
  have hover := hJ.setLIntegral_comp_sub_expMeasure_of_indepFun (θ := id) (B := univ)
    hD.aemeasurable measurable_id .univ hf hind (hD0.mono fun _ h _ ↦ h)
  simp only [preimage_univ, univ_inter, id_eq] at hover
  rw [hprod, hover, hJ.measure_setOf_lt_expMeasure_of_indepFun hD.aemeasurable hind hD0,
    ← hQ.mgf_reflected_nnrealExpMeasure_prod_neg_logLaplaceRightInv hq.le,
    ofReal_mgf_eq_lintegral (integrable_exp_mul_of_ge _ 0 (by simp) hD.aemeasurable hD0)]
  simp only [neg_mul, D, μ]

end TauCeti.IsSpectrallyPositive
