/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.MeasureTheory.Measure.Prod.WithDensity
import TauCeti.Probability.LevyProcesses.LogLaplace
import TauCeti.Probability.LevyProcesses.Reflected

/-!
# Lévy processes at an independent exponential time

Let the random càdlàg path `Y` be a Lévy process with running infimum `I`, and let `e` be an
independent exponential time of rate `q > 0`. Let `T` be the first-passage time of `Y` below a level
`-a`. Then `-I e > a` exactly when `T < e`, up to a null set. On this event the reflected path
`Y - I` starts afresh at `T`, by the strong Markov property, and the remaining time `e - T` is again
exponential of rate `q` and independent of the past at `T`, by the lack of memory. So the height
`Y e - I e` is independent of the event `-I e > a`, whose probability is `E[e^{-q T}; T < ∞]`.

This holds for every Lévy process and every real level, so the depth `-I e` of the infimum and the
height `Y e - I e` above it are independent. When `Y` has no negative jumps and is not a
subordinator, the transform above is an exponential function of `a ≥ 0`. Then `-I e` is exponential
(`TauCeti.IsSpectrallyPositive.hasLaw_neg_runningInf_nnrealExpMeasure_prod`).

When `Y` has no negative jumps, subordinators included, the Laplace transform of `Y e` itself is
`q / (q - ψ(s))`, where `ψ` is the Laplace exponent of `Y`.

## Main results

* `TauCeti.IsLevyProcessInLaw.setLIntegral_reflected_nnrealExpMeasure_prod`: the integral of a
  function of the height `Y e - I e` on the event `-I e > a`.
* `TauCeti.IsLevyProcessInLaw.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod`: the
  independence of `-I e` and `Y e - I e`.
* `TauCeti.IsLevyProcessInLaw.mgf_eval_nnrealExpMeasure_prod`: `E e^{-s Y_e} = q / (q - ψ(s))` for
  `s ≥ 0` with `ψ(s) < q`, when `Y` has no negative jumps.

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

/-- **Independence of the depth of the infimum and of the height above it.** Let the random càdlàg
path `Y` be a Lévy process in law with running infimum `I`, and let `e` be an independent
exponential time of rate `q > 0`. The variables `-I e` and `Y e - I e` are independent. For `q ≤ 0`
the exponential measure is zero and the statement is trivial. -/
theorem IsLevyProcessInLaw.indepFun_neg_runningInf_reflected_nnrealExpMeasure_prod
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (q : ℝ) :
    IndepFun (fun p : ℝ≥0 × Ω ↦ -Cadlag.runningInf (Y p.2) p.1)
      (fun p ↦ Cadlag.reflected (Y p.2) p.1) ((nnrealExpMeasure q).prod P) := by
  rcases le_or_gt q 0 with hq | hq
  · simp [hq, indepFun_iff_measure_inter_preimage_eq_mul]
  have := hY.isProbabilityMeasure
  have := isProbabilityMeasure_nnrealExpMeasure hq
  have hswap : Measurable fun p : ℝ≥0 × Ω ↦ (Y p.2, p.1) :=
    ((Cadlag.measurable_iff_eval.2 hY.measurable).comp measurable_snd).prodMk measurable_fst
  let J : ℝ≥0 × Ω → ℝ := fun p ↦ -Cadlag.runningInf (Y p.2) p.1
  let D : ℝ≥0 × Ω → ℝ := fun p ↦ Cadlag.reflected (Y p.2) p.1
  have hJ : Measurable J := (Cadlag.measurable_runningInf₂.comp hswap).neg
  have hD : Measurable D := Cadlag.measurable_reflected₂.comp hswap
  -- The events `-I e > a` form a π-system that generates the σ-algebra of `-I e`.
  have hgen : MeasurableSpace.comap J inferInstance = .generateFrom (preimage J '' range Ioi) := by
    rw [← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Ioi,
      ← BorelSpace.measurable_eq]
  refine (IndepFun_iff_Indep _ _ _).2 (IndepSets.indep hJ.comap_le hD.comap_le
    (isPiSystem_Ioi.comap J) (MeasurableSpace.comap D inferInstance).isPiSystem_measurableSet hgen
    (@MeasurableSpace.generateFrom_measurableSet _ (.comap D inferInstance)).symm
    ((IndepSets_iff _ _ _).2 ?_))
  rintro _ _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨B, hB, rfl⟩
  have hprob := hY.setLIntegral_reflected_nnrealExpMeasure_prod a q measurable_one
  have hprod := hY.setLIntegral_reflected_nnrealExpMeasure_prod a q (measurable_one.indicator hB)
  have hind (ρ : Measure (ℝ≥0 × Ω)) : ∫⁻ p, B.indicator 1 (D p) ∂ρ = ρ (D ⁻¹' B) :=
    (lintegral_indicator_const_comp hD hB 1).trans (one_mul _)
  simp only [Pi.one_apply, lintegral_one, Measure.restrict_apply_univ, measure_univ,
    mul_one] at hprob
  rwa [hind, hind, Measure.restrict_apply (hD hB), inter_comm, ← hprob] at hprod

/-- **The Laplace transform at an independent exponential time.** Let the random càdlàg path `Y` be
a Lévy process in law such that the law of `Y 1` has a triplet `T` whose Lévy measure is carried by
`[0, ∞)`, and let `ψ_T` be its Laplace exponent. If `e` is an independent exponential time of rate
`q > 0`, then `E e^{-s Y_e} = q / (q - ψ_T(s))` for every `s ≥ 0` with `ψ_T(s) < q`. For `q = 0` the
exponential measure is zero and so are both sides. -/
theorem IsLevyProcessInLaw.mgf_eval_nnrealExpMeasure_prod
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) {T : LevyTriplet}
    (hT : HasLevyTriplet (P.map fun ω ↦ Y ω 1) T) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) {q s : ℝ}
    (hq : 0 ≤ q) (hs : 0 ≤ s) (hψ : tripletLogLaplace T s < q) :
    mgf (fun p : ℝ≥0 × Ω ↦ Y p.2 p.1) ((nnrealExpMeasure q).prod P) (-s) =
      q / (q - tripletLogLaplace T s) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [mgf]
  have := hY.isProbabilityMeasure
  have hmgf (t : ℝ≥0) :
      ∫ ω, Real.exp (-s * Y ω t) ∂P = Real.exp (tripletLogLaplace T s * t) := by
    simpa only [mgf, mul_comm] using hY.mgf_neg hT hν t hs
  have hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hexp : Integrable (fun t : ℝ≥0 ↦ Real.exp (tripletLogLaplace T s * t))
      (nnrealExpMeasure q) := by
    have h := (integrable_exp_mul_expMeasure_iff hq).2 hψ
    rwa [← nnrealExpMeasure_map_coe, hcoe.integrable_map_iff] at h
  have hmeas : Measurable fun p : ℝ≥0 × Ω ↦ Real.exp (-s * Y p.2 p.1) :=
    ((Cadlag.measurable_eval₂.comp (((Cadlag.measurable_iff_eval.2 hY.measurable).comp
      measurable_snd).prodMk measurable_fst)).const_mul (-s)).exp
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (-s * Y p.2 p.1))
      ((nnrealExpMeasure q).prod P) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2
      ⟨.of_forall fun t ↦ hY.integrable_exp_neg_mul hT hν t hs, ?_⟩
    simpa only [Real.norm_eq_abs, Real.abs_exp, hmgf] using hexp
  rw [← mgf_id_expMeasure hq hψ, mgf, mgf, integral_prod _ hint, ← nnrealExpMeasure_map_coe,
    hcoe.integral_map]
  simp only [hmgf, id_eq]

end TauCeti
