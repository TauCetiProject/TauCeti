/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite-dimensional laws of hidden Markov models

`HMM.finiteRecordLaw` samples a finite state record with its initial and transition weights,
then samples emissions independently along that record. Its total mass is one.

## Main statements

* `HMM.finiteRecordLaw_singleton_prod` computes the probability of a fixed state record and
  an arbitrary measurable observation event.
* `HMM.finiteRecordLaw_eq_withDensity` identifies the joint density relative to counting measure
  on state records times the product observation reference measure.
* `HMM.finiteRecordLaw_map_snd` identifies the observation marginal density with the forward
  likelihood. Reference measures may have arbitrary mass and emission densities may vanish.

## References

* R. van Handel, *Hidden Markov Models*, lecture notes (2008), the joint density preceding
  Definition 2.8.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace TauCeti.HMM
variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- The mass assigned to a hidden state record by the initial and transition laws. -/
def stateRecordMass {n : ℕ} (x : Fin (n + 1) → S) : ℝ≥0∞ :=
  M.init (x 0) * ∏ i : Fin n, M.trans (x i.castSucc) (x i.succ)

private theorem stateRecordMass_snoc {n : ℕ} (x : Fin (n + 1) → S) (s : S) :
    M.stateRecordMass (Fin.snoc x s) = M.stateRecordMass x * M.trans (x (Fin.last n)) s := by
  simp [stateRecordMass, Fin.prod_univ_castSucc, ← Fin.castSucc_zero,
    ← Fin.castSucc_succ, mul_assoc]

/-- The state-record masses sum to one at every finite horizon. -/
theorem tsum_stateRecordMass (n : ℕ) : (∑' x : Fin (n + 1) → S, M.stateRecordMass x) = 1 := by
  induction n with
  | zero =>
    rw [← (Fin.snocEquiv (fun _ : Fin 1 ↦ S)).tsum_eq (M.stateRecordMass (n := 0))]
    change (∑' z : S × (Fin 0 → S), M.stateRecordMass (Fin.snoc z.2 z.1)) = 1
    rw [tsum_prod (f := fun s (x : Fin 0 → S) ↦ M.stateRecordMass (Fin.snoc x s))]
    simp [stateRecordMass, Fin.snoc]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ S)).tsum_eq (M.stateRecordMass (n := n + 1))]
    change (∑' z : S × (Fin (n + 1) → S), M.stateRecordMass (Fin.snoc z.2 z.1)) = 1
    rw [tsum_prod (f := fun s (x : Fin (n + 1) → S) ↦ M.stateRecordMass (Fin.snoc x s)),
      tsum_comm]
    simpa [stateRecordMass_snoc, ENNReal.tsum_mul_left, PMF.tsum_coe] using ih

/-- The density of a record factors into its state mass and its coordinate emission densities. -/
theorem jointDensity_eq_stateRecordMass_mul_prod {n : ℕ} (x : Fin (n + 1) → S)
    (w : Fin (n + 1) → Y) :
    M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n =
      M.stateRecordMass x * ∏ i, (M.dens (x i) (w i) : ℝ≥0∞) := by
  rw [jointDensity_def, ← Fin.prod_univ_eq_prod_range, Finset.prod_mul_distrib,
    Fin.prod_univ_succ (fun i ↦ (M.dens (x i) (w i) : ℝ≥0∞))]
  have hzero : Fin.clamp 0 n = 0 := by ext; simp [Fin.clamp]
  have hpre (i : Fin n) : Fin.clamp i n = i.castSucc := by
    ext; simp [Fin.clamp]
  have hpost (i : Fin n) : Fin.clamp (i + 1) n = i.succ := by
    ext; simp [Fin.clamp]
  simp only [stateRecordMass, hzero, hpre, hpost]
  ac_rfl



/-- The state-record mass multiplied by the product of its emission probability measures. -/
def stateRecordObservationLaw {n : ℕ} (x : Fin (n + 1) → S) :
    Measure (Fin (n + 1) → Y) :=
  M.stateRecordMass x • Measure.pi fun i ↦
    M.ref.withDensity (fun y ↦ (M.dens (x i) y : ℝ≥0∞))

private theorem emission_prob (s : S) :
    IsProbabilityMeasure (M.ref.withDensity fun y ↦ (M.dens s y : ℝ≥0∞)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, M.lintegral_dens]⟩

/-- Integrating out all observations recovers the mass of the state record. -/
theorem stateRecordObservationLaw_univ {n : ℕ} (x : Fin (n + 1) → S) :
    M.stateRecordObservationLaw x Set.univ = M.stateRecordMass x := by
  let (s : S) := emission_prob M s
  simp [stateRecordObservationLaw]

/-- The mass assigned to an observation event over the specified state record is given by
integrating the joint density against the product reference. -/
theorem stateRecordObservationLaw_apply [SigmaFinite M.ref] {n : ℕ} (x : Fin (n + 1) → S)
    {B : Set (Fin (n + 1) → Y)} (hB : MeasurableSet B) :
    M.stateRecordObservationLaw x B =
      ∫⁻ w in B, M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  let (s : S) := emission_prob M s
  rw [stateRecordObservationLaw, smul_apply, smul_eq_mul,
    TauCeti.pi_withDensity _ (fun i ↦ (M.measurable_dens (x i)).coe_nnreal_ennreal),
    withDensity_apply _ hB]
  simp_rw [jointDensity_eq_stateRecordMass_mul_prod]
  rw [lintegral_const_mul _ (by fun_prop)]

/-- The joint law of the two finite records, built by weighting each state record and then
sampling its independent emissions. -/
def finiteRecordLaw [MeasurableSpace S] (n : ℕ) :
    Measure ((Fin (n + 1) → S) × (Fin (n + 1) → Y)) :=
  Measure.sum fun x ↦ (M.stateRecordObservationLaw x).map (Prod.mk x)

instance [MeasurableSpace S] (n : ℕ) : IsProbabilityMeasure (M.finiteRecordLaw n) := by
  constructor
  rw [finiteRecordLaw, Measure.sum_apply _ MeasurableSet.univ]
  rw [← M.tsum_stateRecordMass n]
  apply tsum_congr
  intro x
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    stateRecordObservationLaw_univ]

/-- On every measurable event, the finite joint law sums the joint density over the
state records and integrates each observation section against the product reference. -/
theorem finiteRecordLaw_apply [MeasurableSpace S] [SigmaFinite M.ref] (n : ℕ)
    {B : Set ((Fin (n + 1) → S) × (Fin (n + 1) → Y))} (hB : MeasurableSet B) :
    M.finiteRecordLaw n B = ∑' x : Fin (n + 1) → S,
      ∫⁻ w in Prod.mk x ⁻¹' B,
        M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  rw [finiteRecordLaw, Measure.sum_apply _ hB]
  apply tsum_congr
  intro x
  rw [Measure.map_apply (by fun_prop) hB, stateRecordObservationLaw_apply _ _ (hB.preimage (by
    fun_prop))]

/-- Fixing the exact state record leaves one integral over the observed record. -/
theorem finiteRecordLaw_singleton_prod [MeasurableSpace S] [MeasurableSingletonClass S]
    [SigmaFinite M.ref] {n : ℕ} (x : Fin (n + 1) → S) {B : Set (Fin (n + 1) → Y)}
    (hB : MeasurableSet B) :
    M.finiteRecordLaw n ({x} ×ˢ B) = ∫⁻ w in B,
      M.jointDensity (fun t ↦ x (Fin.clamp t n)) (fun t ↦ w (Fin.clamp t n)) n
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ M.ref) := by
  rw [finiteRecordLaw_apply M n ((measurableSet_singleton x).prod hB), tsum_eq_single x]
  · rw [Set.mk_preimage_prod_right (Set.mem_singleton x)]
  · intro z hz
    simp [Set.mk_preimage_prod_right_eq_empty (Set.notMem_singleton_iff.mpr hz)]

/-- The observation marginal has the forward likelihood as its density relative to the
product of the emission reference measures. -/
theorem finiteRecordLaw_map_snd [MeasurableSpace S] [Countable S] [SigmaFinite M.ref] (n : ℕ) :
    (M.finiteRecordLaw n).map Prod.snd = (Measure.pi fun _ : Fin (n + 1) ↦ M.ref).withDensity
      (fun w ↦ M.likelihood (fun t ↦ w (Fin.clamp t n)) n) := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, finiteRecordLaw_apply M n (hB.preimage measurable_snd),
    withDensity_apply _ hB]
  simp_rw [likelihood_eq_tsum_jointDensity]
  rw [lintegral_tsum (fun x ↦ (M.measurable_jointDensity_clamp _ n).aemeasurable)]
  rfl

/-- The joint density uses counting measure for hidden records and the product emission
reference measure for observed records. -/
theorem finiteRecordLaw_eq_withDensity [MeasurableSpace S] [MeasurableSingletonClass S]
    [Countable S] [SigmaFinite M.ref] (n : ℕ) :
    M.finiteRecordLaw n =
      ((Measure.count (α := Fin (n + 1) → S)).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ M.ref)).withDensity fun z ↦
          M.jointDensity (fun t ↦ z.1 (Fin.clamp t n)) (fun t ↦ z.2 (Fin.clamp t n)) n := by
  ext B hB
  let d (z : (Fin (n + 1) → S) × (Fin (n + 1) → Y)) :=
    M.jointDensity (fun t ↦ z.1 (Fin.clamp t n)) (fun t ↦ z.2 (Fin.clamp t n)) n
  have hd : Measurable d :=
    measurable_from_prod_countable_right fun x ↦
      M.measurable_jointDensity_clamp (fun t ↦ x (Fin.clamp t n)) n
  rw [finiteRecordLaw_apply M n hB, withDensity_apply _ hB, ← lintegral_indicator hB d,
    lintegral_prod _ (hd.indicator hB).aemeasurable, lintegral_count]
  apply tsum_congr
  intro x
  rw [← lintegral_indicator (hB.preimage (by fun_prop : Measurable (Prod.mk x))) _]
  rfl

end TauCeti.HMM
