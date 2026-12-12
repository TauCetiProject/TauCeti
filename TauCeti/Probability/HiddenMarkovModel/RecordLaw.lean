/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.PathLaw
public import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Finite hidden and observation records

Under the hidden Markov path law, the joint law of the two finite records is the composition
product of the hidden-record law and the independent emission laws at its states. Consequently
the conditional distribution of the observation record is this emission kernel almost everywhere.

The cylinder computations adapt the
[HMM research branch](https://github.com/seshat1789/TauCeti/tree/e947561223afac1932fb142b7758d5cc6fc31191/research/hmm-pair-trajectory).

## References

* R. van Handel, *Hidden Markov Models*, lecture notes (2008), Definition 1.6 and Lemma 1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal

namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S]
  [MeasurableSpace Y] (M : HMM S Y)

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
  calc
    _ = (M.init.toMeasure ⊗ₘ M.emitKernel) ({x 0} ×ˢ B 0) := by
      rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), jointLaw_map_eval_zero,
        Measure.map_apply (by fun_prop) (measurable_box x hB), hpre]
    _ = _ := by
      rw [Measure.compProd_apply_singleton_prod _ _ _ (hB 0),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [stateRecordMass]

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
  have hsplit := preimage_prefixProj_succ_univ_pi (n + 1) (fun i ↦ {x i} ×ˢ B i)
  have he : (M.jointLaw.map (fun p (i : Fin (n + 2)) ↦ p i.val)) (box x B) =
      (M.jointLaw.map fun p ↦ ((fun i : Fin (n + 1) ↦ p i.val), p (n + 1)))
        (A ×ˢ ({x j} ×ˢ B j)) := by
    rw [Measure.map_apply (by fun_prop) (measurable_box x hB), Measure.map_apply (by fun_prop)
      (hA.prod hD)]
    -- prefixProj evaluates a path at i.val. By definition Fin.init restricts the
    -- product cylinder coordinatewise, giving box (Fin.init x) (Fin.init B).
    exact congrArg M.jointLaw hsplit
  rw [he, jointLaw_map_prefix_succ, Measure.compProd_apply_prod hA hD]
  have hrow (z : Fin (n + 1) → S × Y) (hz : z ∈ A) :
      (M.pairKernel.comap (fun w : Fin (n + 1) → S × Y ↦ w (Fin.last n))
        (measurable_pi_apply _)) z ({x j} ×ˢ B j) =
        M.trans (x (Fin.last n).castSucc) (x j) * M.emitKernel (x j) (B j) := by
    have hzlast : (z (Fin.last n)).1 = x (Fin.last n).castSucc :=
      (Set.mem_univ_pi.mp hz (Fin.last n)).1
    rw [Kernel.comap_apply, pairKernel_apply, Measure.compProd_apply_singleton_prod _ _ _ (hB j),
      transKernel_apply_singleton, hzlast]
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

omit [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S] [MeasurableSpace Y] in
@[simp] theorem records_fst_apply (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) :
    (records n p).1 i = (p i.val).1 := by rfl

omit [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S] [MeasurableSpace Y] in
@[simp] theorem records_snd_apply (n : ℕ) (p : ℕ → S × Y) (i : Fin (n + 1)) :
    (records n p).2 i = (p i.val).2 := by rfl

omit [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S] [MeasurableSpace Y] in
theorem fst_comp_records (n : ℕ) :
    Prod.fst ∘ records n = fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).1 := by rfl

omit [MeasurableSpace S] [Countable S] [DiscreteMeasurableSpace S] [MeasurableSpace Y] in
theorem snd_comp_records (n : ℕ) :
    Prod.snd ∘ records n = fun (p : ℕ → S × Y) (i : Fin (n + 1)) ↦ (p i.val).2 := by rfl

omit [Countable S] [DiscreteMeasurableSpace S] in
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
theorem jointLaw_map_fst_records_apply_singleton {n : ℕ} (x : Fin (n + 1) → S) :
    M.jointLaw.map (Prod.fst ∘ records n) {x} =
      M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ) := by
  rw [← Measure.map_map measurable_fst (measurable_records n),
    Measure.map_apply measurable_fst (measurableSet_singleton _), ← Set.prod_univ]
  simpa [stateRecordMass] using
    mapped_box M n x (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)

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
  rw [Measure.compProd_apply_singleton_prod _ _ _ (MeasurableSet.univ_pi hB),
    ← fst_comp_records, M.jointLaw_map_fst_records_apply_singleton,
    recordEmissionKernel_apply, Measure.pi_pi, stateRecordMass]

/-- The joint prefix is the hidden-prefix law composed with independent emissions. -/
theorem jointLaw_map_records_eq_compProd (n : ℕ) :
    M.jointLaw.map (records n) =
      M.jointLaw.map (Prod.fst ∘ records n) ⊗ₘ M.recordEmissionKernel n := by
  apply Measure.ext_prod_pi
  intro A hA B hB
  exact Measure.prod_apply_eq_of_singleton_prod_eq
    (fun x ↦ (mapped_box M n x B hB).trans (compProd_box M n x B hB).symm) hA

/-- The regular conditional distribution of the observation record given the hidden record
equals the product emission kernel almost everywhere under the hidden-prefix law. -/
theorem condDistrib_ae_eq_recordEmissionKernel [StandardBorelSpace Y] [Nonempty Y] (n : ℕ) :
    condDistrib (Prod.snd ∘ records n) (Prod.fst ∘ records n)
      M.jointLaw =ᵐ[M.jointLaw.map (Prod.fst ∘ records n)]
        M.recordEmissionKernel n := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_fst.comp (measurable_records n))
    (measurable_snd.comp (measurable_records n))
  exact M.jointLaw_map_records_eq_compProd n

end TauCeti.HMM
