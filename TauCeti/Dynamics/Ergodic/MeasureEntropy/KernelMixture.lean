/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.CountablyGenerated
public import TauCeti.InformationTheory.CondExpPartitionEntropy.Kernel
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Dynamics.Ergodic.Factor.KernelProduct
import TauCeti.Dynamics.Ergodic.InvariantProbabilities.Measurable
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.InformationTheory.CondExpPartitionEntropy.Filtration
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.InformationTheory.PartitionEntropy.Kernel
import TauCeti.InformationTheory.PartitionEntropy.Mixture
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Entropy of invariant probability kernels

A measurable mixture of invariant probabilities has the integral of their entropy. The equality
includes infinite system entropy. For finite labels, the corresponding rate equality follows by
conditioning finite blocks on the fixed kernel parameter.
-/

public section

open MeasureTheory ProbabilityTheory Filter MeasurableSpace Set
open scoped ENNReal MeasureTheory Topology

namespace TauCeti

variable {S X ι : Type*} [mS : MeasurableSpace S] [MeasurableSpace X]
  {ρ : Measure S} [IsProbabilityMeasure ρ] {κ : Kernel S X} [IsMarkovKernel κ]
  {T : X → X}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [IsMarkovKernel κ] in
/-- The entropy rate of a measurable countable label varies measurably with the kernel parameter. -/
theorem measurable_partitionEntropyRate_kernel [Countable ι] (hT : Measurable T)
    {a : X → ι} (ha : Measurable a) :
    Measurable fun s ↦ partitionEntropyRate (κ s) T a := by
  simp only [partitionEntropyRate_def]
  exact Measurable.iInf fun n ↦
    (κ.measurable_countablePartitionEntropy (measurable_iteratedPartitionLabel hT ha _)).div
      measurable_const

omit [IsProbabilityMeasure ρ] in
/-- System entropy varies measurably almost everywhere for a kernel of invariant
probabilities. -/
theorem aemeasurable_measureEntropy_kernel [CountablyGenerated X] (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    AEMeasurable (fun s ↦ measureEntropy (κ s) T) ρ := by
  have hm : Measurable (fun s ↦ ⨆ n,
      partitionEntropyRate (κ s) T (finiteGeneratingLabel X n)) :=
    .iSup fun n ↦ measurable_partitionEntropyRate_kernel hT (measurable_finiteGeneratingLabel X n)
  exact hm.aemeasurable.congr (hκ.mono fun _ hs ↦
    (measureEntropy_eq_iSup_partitionEntropyRate_finiteGeneratingLabel hs).symm)

variable [Finite ι]

private theorem partitionEntropyRate_le_lintegral_countablePartitionEntropy
    [CountablyGenerated S] (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {a : X → ι} (ha : Measurable a) :
    partitionEntropyRate (κ ∘ₘ ρ) T a ≤ ∫⁻ s, countablePartitionEntropy (κ s) a ∂ρ := by
  let := Fintype.ofFinite ι
  let law := ρ ⊗ₘ κ
  let U : S × X → S × X := Prod.map id T
  have hU : MeasurePreserving U law law := (MeasurePreserving.id ρ).compProd hT hκ
  let b (n : ℕ) := finiteGeneratingLabel S n ∘ (Prod.fst : S × X → S)
  have hb (n : ℕ) : Measurable (b n) := (measurable_finiteGeneratingLabel S n).comp measurable_fst
  have hσ (n : ℕ) : MeasurableSpace.comap (b n) inferInstance =
      (MeasurableSpace.comap (finiteGeneratingLabel S n) inferInstance).comap Prod.fst :=
    MeasurableSpace.comap_comp.symm
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (S × X)) :=
    ⟨fun n ↦ MeasurableSpace.comap (b n) inferInstance,
      fun n k h ↦ by
        simp only [hσ]
        exact MeasurableSpace.comap_mono (monotone_comap_finiteGeneratingLabel S h),
      fun n ↦ (hb n).comap_le⟩
  -- The comap identities below are phrased in terms of the labels defining each stage.
  have hstage (n : ℕ) : ℱ n = MeasurableSpace.comap (b n) inferInstance := rfl
  have hsup : (⨆ n, ℱ n) = mS.comap Prod.fst := by
    simp_rw [hstage, hσ]
    rw [← MeasurableSpace.comap_iSup, iSup_comap_finiteGeneratingLabel]
  rw [← ρ.condExpCountablePartitionEntropy_comp_snd κ ha,
    ← IsFactorMap.snd_compProd.partitionEntropyRate_comp hU.quasiMeasurePreserving hT ha,
    ← hsup, condExpCountablePartitionEntropy_eq_ofReal]
  refine ge_of_tendsto'
    ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_condExpPartitionEntropy_iSup (μ := law) ℱ (a ∘ Prod.snd))) fun n ↦ ?_
  have hzero : partitionEntropyRate law U (b n) = 0 := by
    rw [IsFactorMap.fst_compProd.partitionEntropyRate_comp hU.quasiMeasurePreserving measurable_id
      (measurable_finiteGeneratingLabel S n)]
    exact partitionEntropyRate_id (countablePartitionEntropy_ne_top ρ _)
  simpa only [hstage n,
    Function.comp_apply, ← ofReal_condExpPartitionEntropy_comap_eq_conditionalPartitionEntropy
    (hb n) (fun i ↦ ((ha.comp measurable_snd) (measurableSet_singleton i)).nullMeasurableSet),
    hzero, zero_add] using
    (partitionEntropyRate_le_add_conditionalPartitionEntropy hU (ha.comp measurable_snd) (hb n))

private theorem tendsto_lintegral_normalized_block_kernel (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {a : X → ι} (ha : Measurable a) :
    Tendsto (fun n : ℕ ↦ ∫⁻ s, countablePartitionEntropy (κ s)
      (iteratedPartitionLabel T a n) / n ∂ρ) atTop
      (𝓝 (∫⁻ s, partitionEntropyRate (κ s) T a ∂ρ)) := by
  let := Fintype.ofFinite ι
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.log (Fintype.card ι))
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ c)
    (.of_forall fun n ↦
      (κ.measurable_countablePartitionEntropy
        (measurable_iteratedPartitionLabel hT ha n)).div measurable_const)
    (.of_forall fun n ↦ hκ.mono fun s hs ↦ ?_) (by simp [c])
    (hκ.mono fun s hs ↦ tendsto_partitionEntropyRate hs ha)
  have h := countablePartitionEntropy_iteratedPartitionLabel_le_mul hs ha n
  have hc : countablePartitionEntropy (κ s) a ≤ c := by
    simpa [c] using countablePartitionEntropy_le_ofReal_log_card
      (μ := κ s) ha (s := Finset.univ) (fun _ ↦ Finset.mem_univ _)
  calc
    _ ≤ (n * c) / n := ENNReal.div_le_div_right (h.trans (mul_le_mul_right hc _)) _
    _ ≤ c := by rw [mul_div_assoc]; exact ENNReal.mul_div_le

omit [Finite ι] in
private theorem lintegral_normalized_block_kernel_le [Countable ι] (hT : Measurable T)
    {a : X → ι} (ha : Measurable a) (n : ℕ) :
    (∫⁻ s, countablePartitionEntropy (κ s) (iteratedPartitionLabel T a n) / n ∂ρ) ≤
      countablePartitionEntropy (κ ∘ₘ ρ) (iteratedPartitionLabel T a n) / n := by
  have hA := measurable_iteratedPartitionLabel hT ha n
  simp only [div_eq_mul_inv, lintegral_mul_const _ (κ.measurable_countablePartitionEntropy hA)]
  exact mul_le_mul_left (lintegral_countablePartitionEntropy_le_countablePartitionEntropy_comp
    ρ κ hA) _

/-- The rate of a finite label under a measurable mixture of invariant probabilities is the
integral of its rates in the fibers. -/
private theorem partitionEntropyRate_kernel_comp_of_countablyGenerated [CountablyGenerated S]
    (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {a : X → ι} (ha : Measurable a) :
    partitionEntropyRate (κ ∘ₘ ρ) T a = ∫⁻ s, partitionEntropyRate (κ s) T a ∂ρ := by
  have hν := measurePreserving_kernel_comp_of_ae hT hκ
  have hlim := tendsto_lintegral_normalized_block_kernel hT hκ ha
  refine le_antisymm ?_ (le_of_tendsto_of_tendsto hlim (tendsto_partitionEntropyRate hν ha)
    (.of_forall (lintegral_normalized_block_kernel_le hT ha)))
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have h := partitionEntropyRate_le_lintegral_countablePartitionEntropy
    (hT.iterate n) (hκ.mono fun _ hs ↦ hs.iterate n) (measurable_iteratedPartitionLabel hT ha n)
  rw [partitionEntropyRate_iterate_iteratedPartitionLabel hν ha n, mul_comm] at h
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (κ.measurable_countablePartitionEntropy
    (measurable_iteratedPartitionLabel hT ha n)), ← div_eq_mul_inv]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  exact (ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))).2 h

/-- The rate formula when the state space is countably generated, so that the kernel can be
reindexed by the probability law of each fiber. -/
private theorem partitionEntropyRate_kernel_comp_of_countablyGenerated_state [CountablyGenerated X]
    (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {a : X → ι} (ha : Measurable a) :
    partitionEntropyRate (κ ∘ₘ ρ) T a = ∫⁻ s, partitionEntropyRate (κ s) T a ∂ρ := by
  -- Reindex by the probability law of each fiber. Its measurable space is countably
  -- generated by the canonical evaluation code.
  let g := κ.probabilityMeasure
  have hg : Measurable g := κ.measurable_probabilityMeasure
  let σ := ρ.map g
  let : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  let η := TauCeti.Probability.samplingKernel X
  have hg_inv : ∀ᵐ s ∂ρ, g s ∈ invariantProbabilities T :=
    hκ.mono fun _ hs ↦ mem_invariantProbabilities.2
      (by simpa only [g, Kernel.probabilityMeasure_toMeasure] using hs)
  have hν : ∀ᵐ ν ∂σ, ν ∈ invariantProbabilities T :=
    (ae_map_iff hg.aemeasurable (measurableSet_invariantProbabilities hT)).2 hg_inv
  have hη : ∀ᵐ ν ∂σ, MeasurePreserving T (η ν) (η ν) := by
    simpa only [η, TauCeti.Probability.samplingKernel_apply, mem_invariantProbabilities] using hν
  have hmix : η ∘ₘ σ = κ ∘ₘ ρ := by
    ext s hs
    rw [Measure.bind_apply hs η.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      lintegral_map (η.measurable_coe hs) hg]
    simp only [η, g, TauCeti.Probability.samplingKernel_apply, Kernel.probabilityMeasure_toMeasure]
  rw [← hmix, partitionEntropyRate_kernel_comp_of_countablyGenerated hT hη ha,
    lintegral_map (measurable_partitionEntropyRate_kernel hT ha) hg]
  simp only [η, g, TauCeti.Probability.samplingKernel_apply, Kernel.probabilityMeasure_toMeasure]

/-- For a finite measurable label, the entropy rate under a measurable mixture of invariant
probabilities is the integral of the rates in the fibers. -/
theorem partitionEntropyRate_kernel_comp (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) {a : X → ι} (ha : Measurable a) :
    partitionEntropyRate (κ ∘ₘ ρ) T a = ∫⁻ s, partitionEntropyRate (κ s) T a ∂ρ := by
  -- Pass to the itineraries `ℕ → ι` of the label, a countably generated space with the shift.
  let φ : X → ℕ → ι := fun x n ↦ a (T^[n] x)
  have hφ : Measurable φ := .of_eval fun n ↦ ha.comp (hT.iterate n)
  let σ : (ℕ → ι) → ℕ → ι := fun ω n ↦ ω (n + 1)
  have hσ : Measurable σ := .of_eval fun n ↦ measurable_pi_apply (n + 1)
  have he : Measurable fun ω : ℕ → ι ↦ ω 0 := measurable_pi_apply 0
  have hsemi : σ ∘ φ = φ ∘ T := by
    funext x n
    simp [σ, φ, Function.iterate_succ_apply]
  have hfac (μ : Measure X) (hμ : MeasurePreserving T μ μ) :
      MeasurePreserving σ (μ.map φ) (μ.map φ) ∧
        partitionEntropyRate (μ.map φ) σ (fun ω ↦ ω 0) = partitionEntropyRate μ T a := by
    have h : IsFactorMap φ T σ μ (μ.map φ) :=
      ⟨⟨hφ, rfl⟩, .of_forall fun x ↦ (congr_fun hsemi x).symm⟩
    refine ⟨⟨hσ, by rw [Measure.map_map hσ hφ, hsemi, ← Measure.map_map hφ hT, hμ.map_eq]⟩, ?_⟩
    rw [← h.partitionEntropyRate_comp hμ.quasiMeasurePreserving hσ he]
    rfl
  have := Kernel.IsMarkovKernel.map κ hφ
  have hκφ : ∀ᵐ s ∂ρ, MeasurePreserving σ (κ.map φ s) (κ.map φ s) := hκ.mono fun s hs ↦ by
    rw [Kernel.map_apply _ hφ]
    exact (hfac _ hs).1
  rw [← (hfac _ (measurePreserving_kernel_comp_of_ae hT hκ)).2, Measure.map_comp ρ κ hφ,
    partitionEntropyRate_kernel_comp_of_countablyGenerated_state hσ hκφ he]
  exact lintegral_congr_ae (hκ.mono fun s hs ↦ by
    simp only [Kernel.map_apply _ hφ]
    exact (hfac _ hs).2)

variable [CountablyGenerated X]

/-- **Jacobs' entropy formula.** The measure entropy of a measurable mixture of invariant
probabilities on a countably generated measurable space is the integral of their measure entropies.
The parameter space may carry any measurable structure, and the value may be infinite. -/
theorem measureEntropy_kernel_comp (hT : Measurable T)
    (hκ : ∀ᵐ s ∂ρ, MeasurePreserving T (κ s) (κ s)) :
    measureEntropy (κ ∘ₘ ρ) T = ∫⁻ s, measureEntropy (κ s) T ∂ρ := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure (κ ∘ₘ ρ)
  rw [measureEntropy_eq_iSup_partitionEntropyRate_finiteGeneratingLabel
    (measurePreserving_kernel_comp_of_ae hT hκ)]
  simp_rw [partitionEntropyRate_kernel_comp hT hκ (measurable_finiteGeneratingLabel X _)]
  rw [← lintegral_iSup
    (fun n ↦ measurable_partitionEntropyRate_kernel hT (measurable_finiteGeneratingLabel X n))
    (fun _ _ h s ↦ monotone_partitionEntropyRate_finiteGeneratingLabel h)]
  exact lintegral_congr_ae (hκ.mono fun _ hs ↦
    (measureEntropy_eq_iSup_partitionEntropyRate_finiteGeneratingLabel hs).symm)

end TauCeti
