/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# The hidden Markov joint trajectory law

The initial state emits its first observation. Each subsequent transition draws the next
hidden state and then emits from that new state. The resulting infinite trajectory projects to
the hidden Markov chain. At every finite horizon its joint prefix law is the hidden-prefix
marginal composed with the independent product of the emission rows.

The pair kernel and cylinder computations are adapted from the formalization on the
[HMM research branch](https://github.com/seshat1789/TauCeti/tree/e947561223afac1932fb142b7758d5cc6fc31191/research/hmm-pair-trajectory).

## References

* R. van Handel, *Hidden Markov Models*, lecture notes (2008), Definition 1.6 and Lemma 1.8.
-/
public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [MeasurableSpace Y] (M : HMM S Y)

/-- The probability kernel of emissions conditional on a hidden state. -/
def emitKernel : Kernel S Y :=
  Kernel.ofFunOfCountable fun s ↦ M.ref.withDensity (fun y ↦ (M.dens s y : ℝ≥0∞))

theorem emitKernel_apply (s : S) :
    M.emitKernel s = M.ref.withDensity (fun y ↦ (M.dens s y : ℝ≥0∞)) := by rfl

instance : IsMarkovKernel M.emitKernel :=
  ⟨fun s ↦ ⟨by
    rw [emitKernel_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      M.lintegral_dens]⟩⟩

/-- The Markov transition kernel of the hidden states. -/
def transKernel : Kernel S S := Kernel.ofPMF M.trans

instance : IsMarkovKernel M.transKernel := by unfold transKernel; infer_instance

@[simp] theorem transKernel_apply (s : S) : M.transKernel s = (M.trans s).toMeasure :=
  Kernel.ofPMF_apply _ _

@[simp↓] theorem transKernel_apply_singleton (s t : S) : M.transKernel s {t} = M.trans s t :=
  Kernel.ofPMF_apply_singleton _ _ _

section Constructors
variable (init : PMF S) (trans : S → PMF S)

@[simp] theorem emitKernel_ofPMF [DiscreteMeasurableSpace Y] (emit : S → PMF Y) :
    (ofPMF init trans emit).emitKernel = Kernel.ofPMF emit :=
  Kernel.ext fun s ↦ by rw [emitKernel_apply, Kernel.ofPMF_apply, withDensity_ofPMF_dens]

@[simp] theorem transKernel_ofPMF [DiscreteMeasurableSpace Y] (emit : S → PMF Y) :
    (ofPMF init trans emit).transKernel = Kernel.ofPMF trans := by
  simp only [transKernel, ofPMF_trans]

variable (ref : Measure Y) [SigmaFinite ref] (emit : S → Measure Y)
  [∀ s, IsProbabilityMeasure (emit s)] (hemit : ∀ s, emit s ≪ ref)

@[simp] theorem emitKernel_ofMeasure :
    (ofMeasure init trans ref emit hemit).emitKernel = Kernel.ofFunOfCountable emit :=
  Kernel.ext fun s ↦ by
    rw [emitKernel_apply, ofMeasure_ref, withDensity_ofMeasure_dens]
    rfl

@[simp] theorem transKernel_ofMeasure :
    (ofMeasure init trans ref emit hemit).transKernel = Kernel.ofPMF trans := by
  simp only [transKernel, ofMeasure_trans]

end Constructors

/-- Given the old pair, sample the next state and then emit from that new state. -/
def pairKernel : Kernel (S × Y) (S × Y) :=
  (M.transKernel.comap Prod.fst measurable_fst) ⊗ₖ
    (M.emitKernel.comap Prod.snd measurable_snd)

instance : IsMarkovKernel M.pairKernel := by unfold pairKernel; infer_instance

/-- The transition out of a pair depends only on its hidden state. -/
theorem pairKernel_apply (z : S × Y) :
    M.pairKernel z = M.transKernel z.1 ⊗ₘ M.emitKernel := by
  rw [pairKernel, Kernel.compProd_apply_eq_compProd_sectR, Kernel.comap_apply]
  congr 1

/-- The Ionescu–Tulcea law of the infinite hidden-state and observation pair process. -/
def jointLaw : Measure (ℕ → S × Y) :=
  TauCeti.Probability.markovChainLaw (M.init.toMeasure ⊗ₘ M.emitKernel) M.pairKernel

instance : IsProbabilityMeasure M.jointLaw := by unfold jointLaw; infer_instance

/-- The pair trajectory is the Markov chain from the initial pair law and the pair kernel. -/
theorem jointLaw_def :
    M.jointLaw = TauCeti.Probability.markovChainLaw (M.init.toMeasure ⊗ₘ M.emitKernel)
      M.pairKernel := by rfl

/-- The time-zero pair has the initial-state law followed by one emission. -/
theorem jointLaw_map_eval_zero :
    M.jointLaw.map (fun p ↦ p 0) = M.init.toMeasure ⊗ₘ M.emitKernel :=
  TauCeti.Probability.markovChainLaw_map_eval_zero _ _

/-- The successor pair extends a finite record by one step of the pair kernel at its last pair. -/
theorem jointLaw_map_prefix_succ_eq_compProd (n : ℕ) :
    M.jointLaw.map (fun p ↦ ((fun i : Fin (n + 1) ↦ p i.val), p (n + 1))) =
      (M.jointLaw.map fun p (i : Fin (n + 1)) ↦ p i.val) ⊗ₘ
        M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
          (measurable_pi_apply (Fin.last n)) :=
  TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd _ _ n

/-- The next-state singleton and observation event have the transition probability times
the emission probability in the new state. -/
@[simp] theorem pairKernel_apply_singleton_prod (z : S × Y) (s : S) {B : Set Y}
    (hB : MeasurableSet B) :
    M.pairKernel z ({s} ×ˢ B) = M.trans z.1 s * M.emitKernel s B := by
  rw [pairKernel_apply, Measure.compProd_apply_prod (measurableSet_singleton _) hB,
    lintegral_singleton, transKernel_apply_singleton, mul_comm]

/-- Under the initial pair law a state singleton is weighted by its own emission law. -/
@[simp] theorem compProd_emitKernel_apply_singleton_prod (s : S) {B : Set Y}
    (hB : MeasurableSet B) :
    (M.init.toMeasure ⊗ₘ M.emitKernel) ({s} ×ˢ B) = M.init s * M.emitKernel s B := by
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) hB, lintegral_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact mul_comm _ _

private def box {n : ℕ} (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y) :
    Set (Fin (n + 1) → S × Y) := univ.pi fun i ↦ {x i} ×ˢ B i

omit [Countable S] in
private theorem measurable_box {n : ℕ} (x : Fin (n + 1) → S) {B : Fin (n + 1) → Set Y}
    (hB : ∀ i, MeasurableSet (B i)) : MeasurableSet (box x B) :=
  MeasurableSet.univ_pi fun i ↦ (measurableSet_singleton _).prod (hB i)

/-- The mass assigned to a hidden state record by the initial and transition laws. -/
private def stateRecordMass {n : ℕ} (x : Fin (n + 1) → S) : ℝ≥0∞ :=
  M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)

private theorem prefix_box_zero (x : Fin 1 → S) (B : Fin 1 → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin 1) ↦ p i.val)) (box x B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  have he : (fun (p : ℕ → S × Y) (i : Fin 1) ↦ p i.val) =
      (fun z (_ : Fin 1) ↦ z) ∘ (fun p ↦ p 0) := by funext p i; simp
  have hpre : (fun z (_ : Fin 1) ↦ z) ⁻¹' box x B = {x 0} ×ˢ B 0 := by
    ext z
    simp [box]
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), jointLaw_map_eval_zero,
    Measure.map_apply (by fun_prop) (measurable_box x hB), hpre,
    compProd_emitKernel_apply_singleton_prod M _ (hB _)]
  simp [stateRecordMass]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
private theorem box_preimage {n : ℕ} (x : Fin (n + 2) → S) (B : Fin (n + 2) → Set Y) :
    (fun (p : ℕ → S × Y) (i : Fin (n + 2)) ↦ p i.val) ⁻¹' box x B =
      (fun p ↦ ((fun i : Fin (n + 1) ↦ p i.val), p (n + 1))) ⁻¹'
        (box (Fin.init x) (Fin.init B) ×ˢ ({x (Fin.last (n + 1))} ×ˢ B (Fin.last (n + 1)))) := by
  ext p
  simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_prod, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (n + 1))⟩,
    fun h i ↦ Fin.lastCases h.2 (fun j ↦ h.1 j) i⟩

private theorem prefix_box_step {n : ℕ} (x : Fin (n + 2) → S) (B : Fin (n + 2) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin (n + 2)) ↦ p i.val)) (box x B) =
      (M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ p i.val)) (box (Fin.init x) (Fin.init B)) *
        (M.trans (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) *
          M.emitKernel (x (Fin.last (n + 1))) (B (Fin.last (n + 1)))) := by
  let j := Fin.last (n + 1)
  let A := box (Fin.init x) (Fin.init B)
  have hA : MeasurableSet A := measurable_box _ fun i ↦ hB i.castSucc
  have hD := (measurableSet_singleton (x j)).prod (hB j)
  rw [Measure.map_apply (by fun_prop) (measurable_box x hB), box_preimage,
    ← Measure.map_apply (by fun_prop) (hA.prod hD), jointLaw_map_prefix_succ_eq_compProd,
    Measure.compProd_apply_prod hA hD]
  have hrow (z : Fin (n + 1) → S × Y) (hz : z ∈ A) :
      (M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
        (measurable_pi_apply _)) z ({x j} ×ˢ B j) =
        M.trans (x (Fin.last n).castSucc) (x j) * M.emitKernel (x j) (B j) := by
    have hzlast : (z (Fin.last n)).1 = x (Fin.last n).castSucc :=
      (Set.mem_univ_pi.mp hz (Fin.last n)).1
    rw [Kernel.comap_apply, pairKernel_apply_singleton_prod _ _ _ (hB j), hzlast]
  rw [setLIntegral_congr_fun hA hrow, setLIntegral_const, mul_comm]

private theorem prefix_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ p i.val)) (box x B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  induction n with
  | zero => exact prefix_box_zero M x B hB
  | succ n ih =>
    rw [prefix_box_step M x B hB, ih (Fin.init x) (Fin.init B) (fun i ↦ hB i.castSucc)]
    simp only [stateRecordMass, Fin.prod_univ_castSucc, Fin.init, Fin.castSucc_zero,
      Fin.succ_last, Fin.succ_castSucc]
    ac_rfl

/-- Joint finite state and observation records extracted from a pair trajectory. -/
def records (n : ℕ) (p : ℕ → S × Y) : (Fin (n + 1) → S) × (Fin (n + 1) → Y) :=
  (fun i ↦ (p i.val).1, fun i ↦ (p i.val).2)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
@[simp] theorem records_fst_apply (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) :
    (records n p).1 i = (p i.val).1 := by rfl

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
@[simp] theorem records_snd_apply (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) :
    (records n p).2 i = (p i.val).2 := by rfl

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
@[simp] theorem fst_comp_records (n : ℕ) :
    Prod.fst ∘ records n = fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).1 := by rfl

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [MeasurableSpace Y] in
@[simp] theorem snd_comp_records (n : ℕ) :
    Prod.snd ∘ records n = fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).2 := by rfl

omit [Countable S] [MeasurableSingletonClass S] in
@[fun_prop] theorem measurable_records (n : ℕ) : Measurable (records (S := S) (Y := Y) n) := by
  unfold records
  fun_prop

private theorem mapped_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    (M.jointLaw.map (records n)) ({x} ×ˢ univ.pi B) =
      M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  rw [← prefix_box M n x B hB,
    Measure.map_apply (measurable_records n) ((measurableSet_singleton _).prod
      (MeasurableSet.univ_pi hB)), Measure.map_apply (by fun_prop) (measurable_box x hB)]
  congr 1
  ext p
  simp [records, box, funext_iff, forall_and]

/-- Integrating out all emissions leaves the initial mass times the transition masses. -/
private theorem jointLaw_map_fst_prefix_apply_singleton {n : ℕ} (x : Fin (n + 1) → S) :
    M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).1) {x} =
      M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ) := by
  -- The first projection of records is the tuple of hidden coordinates.
  change M.jointLaw.map (Prod.fst ∘ records n) {x} = _
  rw [← Measure.map_map measurable_fst (measurable_records n),
    Measure.map_apply measurable_fst (measurableSet_singleton _)]
  rw [show (Prod.fst ⁻¹' {x} : Set (_ × (Fin (n + 1) → Y))) = {x} ×ˢ univ by ext; simp]
  simpa [stateRecordMass] using
    mapped_box M n x (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)

/-- The hidden sequence has the Markov path law with the HMM initial and transition weights. -/
theorem jointLaw_map_fst :
    M.jointLaw.map (fun p n ↦ (p n).1) =
      TauCeti.Probability.markovChainLaw M.init.toMeasure M.transKernel := by
  apply HasLaw.map_eq
  apply (TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _
    (X := fun n (p : ℕ → S × Y) ↦ (p n).1)
    (fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).aemeasurable)).2
  intro n x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simpa only [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
    transKernel_apply_singleton] using M.jointLaw_map_fst_prefix_apply_singleton x

/-- The state at time n has the n-step transition law applied to the initial distribution. -/
theorem jointLaw_map_fst_eval (n : ℕ) :
    M.jointLaw.map (fun p ↦ (p n).1) = (M.transKernel ^ n) ∘ₘ M.init.toMeasure := by
  rw [← Measure.markovChainLaw_map_eval, ← M.jointLaw_map_fst,
    Measure.map_map (measurable_pi_apply n) (by fun_prop)]
  simp only [Function.comp_def]

/-- Given a finite state record, draw its observations independently from the emission rows. -/
def recordEmissionKernel (n : ℕ) : Kernel (Fin (n + 1) → S) (Fin (n + 1) → Y) :=
  Kernel.ofFunOfCountable fun x ↦ Measure.pi fun i ↦ M.emitKernel (x i)

@[simp] theorem recordEmissionKernel_apply (n : ℕ) (x : Fin (n + 1) → S) :
    M.recordEmissionKernel n x = Measure.pi fun i ↦ M.emitKernel (x i) := by rfl

instance (n : ℕ) : IsMarkovKernel (M.recordEmissionKernel n) where
  isProbabilityMeasure x := by rw [recordEmissionKernel_apply]; infer_instance

/-- The mass of a hidden singleton and an observation box is the hidden record mass times
the product of its emission probabilities. -/
private theorem compProd_box (n : ℕ) (x : Fin (n + 1) → S) (B : Fin (n + 1) → Set Y)
    (hB : ∀ i, MeasurableSet (B i)) :
    ((M.jointLaw.map (fun p (i : Fin (n + 1)) ↦ (p i.val).1)) ⊗ₘ M.recordEmissionKernel n)
      ({x} ×ˢ univ.pi B) = M.stateRecordMass x * ∏ i, M.emitKernel (x i) (B i) := by
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) (MeasurableSet.univ_pi hB)]
  rw [lintegral_singleton, M.jointLaw_map_fst_prefix_apply_singleton, mul_comm,
    recordEmissionKernel_apply, Measure.pi_pi, stateRecordMass]

private theorem measure_prod_eq_of_singletons {X Z : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] [MeasurableSpace Z] {μ ν : Measure (X × Z)} {W : Set Z}
    (h : ∀ x : X, μ ({x} ×ˢ W) = ν ({x} ×ˢ W)) {A : Set X} (hA : MeasurableSet A) :
    μ (A ×ˢ W) = ν (A ×ˢ W) := by
  let fiber (μ : Measure (X × Z)) :=
    (μ.restrict (Prod.snd ⁻¹' W)).map Prod.fst
  have he (μ : Measure (X × Z)) (D : Set X)
      (hD : MeasurableSet D) : fiber μ D = μ (D ×ˢ W) := by
    dsimp only [fiber]
    rw [Measure.map_apply measurable_fst hD, Measure.restrict_apply (hD.preimage measurable_fst)]
    rw [Set.prod_eq]
  have hf : fiber μ = fiber ν :=
    Measure.ext_of_singleton fun x ↦ by
      rw [he _ _ (measurableSet_singleton _), he _ _ (measurableSet_singleton _)]
      exact h x
  rw [← he μ A hA, hf, he ν A hA]

/-- The joint prefix is the hidden-prefix law composed with independent emissions. -/
theorem jointLaw_map_records_eq_compProd (n : ℕ) :
    M.jointLaw.map (records n) =
      M.jointLaw.map (Prod.fst ∘ records n) ⊗ₘ M.recordEmissionKernel n := by
  apply Measure.ext_prod_pi
  intro A hA B hB
  exact measure_prod_eq_of_singletons
    (fun x ↦ (mapped_box M n x B hB).trans (compProd_box M n x B hB).symm) hA

/-- The regular conditional distribution of the observation record given the hidden record
equals the product emission kernel almost everywhere under the hidden-prefix law. -/
theorem condDistrib_ae_eq_recordEmissionKernel [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (Prod.snd ∘ records n) (Prod.fst ∘ records n)
      M.jointLaw =ᵐ[M.jointLaw.map (Prod.fst ∘ records n)]
        M.recordEmissionKernel n := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i.val))
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i.val))
  exact M.jointLaw_map_records_eq_compProd n

end TauCeti.HMM
