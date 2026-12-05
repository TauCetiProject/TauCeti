/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Restricting the reference measure of a hidden Markov model

The union of the positive sets of a countable family's emission densities carries a σ-finite
restriction of the reference measure. Replacing the reference measure by this restriction
preserves the density functions everywhere and the emission measures on all measurable sets.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- Observations with positive emission density in at least one hidden state. -/
def emissionSupport : Set Y := {y | ∃ s, M.dens s y ≠ 0}

theorem measurableSet_emissionSupport [Countable S] : MeasurableSet M.emissionSupport := by
  have he : M.emissionSupport = ⋃ s, {y | M.dens s y ≠ 0} := by ext; simp [emissionSupport]
  rw [he]
  exact MeasurableSet.iUnion fun s ↦ ((M.measurable_dens s) (measurableSet_singleton 0)).compl

instance [Countable S] : SigmaFinite (M.ref.restrict M.emissionSupport) := by
  let A (i : S × ℕ) := {y | (1 / (i.2 + 1) : ℝ≥0) ≤ M.dens i.1 y}
  have he : M.emissionSupport = ⋃ i, A i := by
    ext y
    simp only [emissionSupport, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos_iff_ne_zero.mpr hs)
      exact ⟨(s, n), hn.le⟩
    · rintro ⟨⟨s, n⟩, hn⟩
      exact ⟨s, (lt_of_lt_of_le (by positivity : 0 < (1 / (n + 1) : ℝ≥0)) hn).ne'⟩
  rw [he]
  apply Measure.sigmaFinite_restrict_iUnion
  intro i
  let c : ℝ≥0 := 1 / (i.2 + 1)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hb := meas_ge_le_lintegral_div (μ := M.ref)
    (f := fun y ↦ (M.dens i.1 y : ℝ≥0∞)) (by fun_prop)
    (show (c : ℝ≥0∞) ≠ 0 by exact_mod_cast hc) ENNReal.coe_ne_top
  rw [M.lintegral_dens] at hb
  simpa only [A, c, ENNReal.coe_le_coe] using
    hb.trans_lt (ENNReal.div_lt_top (by simp) (by exact_mod_cast hc))

/-- Restricting to the common emission support preserves every emission measure. -/
theorem withDensity_restrict_emissionSupport [Countable S] (s : S) :
    (M.ref.restrict M.emissionSupport).withDensity (fun y ↦ (M.dens s y : ℝ≥0∞)) =
      M.ref.withDensity (fun y ↦ (M.dens s y : ℝ≥0∞)) := by
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_restrict hB,
    ← lintegral_indicator (hB.inter M.measurableSet_emissionSupport), ← lintegral_indicator hB]
  apply lintegral_congr
  intro y
  by_cases hs : y ∈ M.emissionSupport
  · by_cases hB' : y ∈ B
    · rw [indicator_of_mem (show y ∈ B ∩ M.emissionSupport from ⟨hB', hs⟩),
        indicator_of_mem hB']
    · rw [indicator_of_notMem (show y ∉ B ∩ M.emissionSupport from fun h ↦ hB' h.1),
        indicator_of_notMem hB']
  · have hz : M.dens s y = 0 := by
      by_contra h
      exact hs ⟨s, h⟩
    simp [Set.indicator, hz]

/-- The same hidden Markov model with reference restricted to the common emission support. -/
def restrictEmissionSupport [Countable S] : HMM S Y :=
  { M with
    ref := M.ref.restrict M.emissionSupport
    lintegral_dens := fun s ↦ by
      have h := congrArg (fun μ : Measure Y ↦ μ univ) (M.withDensity_restrict_emissionSupport s)
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, M.lintegral_dens]
        using h }

instance [Countable S] : SigmaFinite M.restrictEmissionSupport.ref :=
  inferInstanceAs (SigmaFinite (M.ref.restrict M.emissionSupport))

@[simp] theorem restrictEmissionSupport_dens [Countable S] (s : S) (y : Y) :
    M.restrictEmissionSupport.dens s y = M.dens s y := by rfl

@[simp] theorem restrictEmissionSupport_init [Countable S] :
    M.restrictEmissionSupport.init = M.init := by rfl

@[simp] theorem restrictEmissionSupport_trans [Countable S] (s : S) :
    M.restrictEmissionSupport.trans s = M.trans s := by rfl

@[simp] theorem restrictEmissionSupport_jointDensity [Countable S] (x : ℕ → S) (y : ℕ → Y)
    (n : ℕ) : M.restrictEmissionSupport.jointDensity x y n = M.jointDensity x y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [jointDensity_succ, ih, restrictEmissionSupport_trans, restrictEmissionSupport_dens]

end TauCeti.HMM
