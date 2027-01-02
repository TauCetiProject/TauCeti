/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.LevyProcesses.Reflected
import TauCeti.Probability.Process.SkorokhodSpace.RunningInfMeasure

/-!
# The reflected path of a Lévy process at an independent exponential time

Let the random càdlàg path `Y` be a Lévy process with running infimum `I`, and let `e` be an
independent exponential time of rate `q > 0`. Let `T` be the first-passage time of `Y` below a level
`-a`. Then `-I e > a` exactly when `T < e`, up to a null set. On this event the reflected path
`Y - I` starts afresh at `T`, by the strong Markov property, and the remaining time `e - T` is again
exponential of rate `q` and independent of the past at `T`, by the lack of memory. So the height
`Y e - I e` is independent of the event `-I e > a`, whose probability is `E[e^{-q T}; T < ∞]`.

This holds for every Lévy process and every real level. When `Y` has no negative jumps and is not a
subordinator, this transform is an exponential function of `a ≥ 0`. Then `-I e` is exponential and
independent of `Y e - I e`
(`TauCeti.IsSpectrallyPositive.lintegral_exp_runningInf_reflected`).

## Main results

* `TauCeti.IsLevyProcessInLaw.setLIntegral_reflected_nnrealExpMeasure_prod`: the integral of a
  function of the height `Y e - I e` on the event `-I e > a`.

## References

* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, second edition, Springer,
  2014, Theorem 6.15 (i) (for the dual process `-Y`).
* J. Bertoin, *Lévy Processes*, Cambridge Tracts in Mathematics 121, Cambridge University Press,
  1996, Theorem VI.5 (i) (for the dual process `-Y`).
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → Cadlag ℝ}

/-- **The reflected path at an independent exponential time.** Let the random càdlàg path `Y` be a
Lévy process in law with running infimum `I`, and let `e` be an independent exponential time of rate
`q > 0`. For every real `a`, the height `Y e - I e` is independent of the event `-I e > a`, and the
probability of this event is the transform `E[e^{-q T}; T < ∞]` of the first-passage time `T` of `Y`
below `-a`. For `q ≤ 0` the exponential measure is zero and so are both sides. -/
theorem IsLevyProcessInLaw.setLIntegral_reflected_nnrealExpMeasure_prod
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (a q : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in {p : ℝ≥0 × Ω | a < -Cadlag.runningInf (Y p.2) p.1},
        g (Cadlag.reflected (Y p.2) p.1) ∂(nnrealExpMeasure q).prod P =
      (∫⁻ ω in {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤},
          ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a (Y ω)).toReal))) ∂P) *
        ∫⁻ p, g (Cadlag.reflected (Y p.2) p.1) ∂(nnrealExpMeasure q).prod P := by
  rcases le_or_gt q 0 with hq | hq
  · simp [nnrealExpMeasure_of_nonpos hq]
  have := hY.isProbabilityMeasure
  have hYm : Measurable Y := Cadlag.measurable_iff_eval.2 hY.measurable
  let E : Set (ℝ≥0 × Ω) := {p | a < -Cadlag.runningInf (Y p.2) p.1}
  let F : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ g (Cadlag.reflected (Y p.2) p.1)
  let A : Set Ω := {ω | Cadlag.firstPassageBelow a (Y ω) ≠ ⊤}
  let G : Cadlag ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t, g (Cadlag.reflected x t) ∂nnrealExpMeasure q
  have hswap : Measurable fun p : ℝ≥0 × Ω ↦ (Y p.2, p.1) :=
    (hYm.comp measurable_snd).prodMk measurable_fst
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Cadlag.measurable_runningInf₂.comp hswap).neg
  have hF : Measurable F := hg.comp (Cadlag.measurable_reflected₂.comp hswap)
  have hG : Measurable G := (hg.comp Cadlag.measurable_reflected₂).lintegral_prod_right'
  have hA : MeasurableSet A :=
    ((Cadlag.measurable_firstPassageBelow a).comp hYm (measurableSet_singleton ⊤)).compl
  -- On each path that passes below `-a`, use memorylessness at the passage time.
  have hpath (ω : Ω) : ∫⁻ t, E.indicator F (t, ω) ∂nnrealExpMeasure q = A.indicator (fun ω ↦
      ENNReal.ofReal (Real.exp (-(q * (Cadlag.firstPassageBelow a (Y ω)).toReal))) *
        G (Cadlag.restart (Cadlag.firstPassageBelow a (Y ω)).toNNReal (Y ω))) ω := by
    rw [lintegral_indicator_prodMk_right hE]
    simp only [E, F, preimage_ofPred_eq]
    by_cases h : ω ∈ A
    · rw [setLIntegral_congr (Cadlag.setOf_lt_neg_runningInf_ae_eq_Ioi h),
        setLIntegral_Ioi_nnrealExpMeasure, nnrealExpMeasure_Ioi hq,
        ENNReal.coe_toNNReal_eq_toReal, indicator_of_mem h]
      simp only [G, Cadlag.reflected_add_of_reflected_eq_zero
        (Cadlag.reflected_firstPassageBelow a (Y ω))]
    · have hempty : {t | a < -Cadlag.runningInf (Y ω) t} = ∅ :=
        eq_empty_of_forall_notMem fun t ht ↦ h fun htop ↦ ENNReal.coe_ne_top <| top_le_iff.1 <|
          htop ▸ Cadlag.firstPassageBelow_le_of_runningInf_lt (Y ω) (lt_neg.1 ht)
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure, indicator_of_notMem h]
  rw [← lintegral_indicator hE, lintegral_prod_symm' _ (hF.indicator hE), lintegral_congr hpath,
    lintegral_indicator hA, hY.setLIntegral_firstPassageBelow_mul_restart a
      (f := fun τ ↦ ENNReal.ofReal (Real.exp (-(q * τ.toReal)))) (by fun_prop) hG,
    lintegral_prod_symm' _ hF]

end TauCeti
