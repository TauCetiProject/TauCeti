/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Restricting the reference measure of a hidden Markov model

The union of the positive sets of a countable family's emission densities carries a σ-finite
restriction of the reference measure. Replacing the reference measure by this restriction
preserves the emission laws and densities, the initial and transition weights, and all finite
joint path densities. Thus every countable-state model admits a σ-finite reference with these
same quantities.

* `emissionSupport` consists of observations with positive density in some hidden state.
* `restrictEmissionSupport` restricts the model's reference to this set. For countably many
  hidden states the restricted reference has a `SigmaFinite` instance.
* `withDensity_restrict_emissionSupport` identifies each restricted emission law with the original.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- Observations with positive emission density in at least one hidden state. -/
def emissionSupport : Set Y := {y | ∃ s, M.dens s y ≠ 0}

@[simp] theorem mem_emissionSupport_iff (y : Y) :
    y ∈ M.emissionSupport ↔ ∃ s, M.dens s y ≠ 0 := Iff.rfl

theorem measurableSet_emissionSupport [Countable S] : MeasurableSet M.emissionSupport := by
  have he : M.emissionSupport = ⋃ s, {y | M.dens s y ≠ 0} := by ext; simp [emissionSupport]
  rw [he]
  exact MeasurableSet.iUnion fun s ↦ ((M.measurable_dens s) (measurableSet_singleton 0)).compl

instance [Countable S] : SigmaFinite (M.ref.restrict M.emissionSupport) := by
  let A (s : S) := {y | 0 < (M.dens s y : ℝ≥0∞)}
  have hA (s : S) : SigmaFinite (M.ref.restrict (A s)) :=
    TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (p := 1)
      (by fun_prop) one_pos (by simp [M.lintegral_dens])
  have he : M.emissionSupport = ⋃ s, A s := by
    ext y
    simp [A, pos_iff_ne_zero]
  rw [he]
  infer_instance

/-- Restricting to the common emission support preserves every emission measure. -/
@[simp] theorem withDensity_restrict_emissionSupport (s : S) :
    (M.ref.restrict M.emissionSupport).withDensity (fun y ↦ (M.dens s y : ℝ≥0∞)) =
      M.ref.withDensity (fun y ↦ (M.dens s y : ℝ≥0∞)) := by
  ext B hB
  rw [withDensity_apply _ hB, withDensity_apply _ hB, Measure.restrict_comm hB]
  apply setLIntegral_eq_of_support_subset
  intro y hy
  exact (M.mem_emissionSupport_iff y).2 ⟨s, fun hz ↦ hy (by simp [hz])⟩

/-- The same hidden Markov model with reference restricted to the common emission support. -/
def restrictEmissionSupport : HMM S Y :=
  { M with
    ref := M.ref.restrict M.emissionSupport
    lintegral_dens := fun s ↦ by
      have h := congrArg (fun μ : Measure Y ↦ μ univ) (M.withDensity_restrict_emissionSupport s)
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, M.lintegral_dens]
        using h }

@[simp] theorem restrictEmissionSupport_ref :
    M.restrictEmissionSupport.ref = M.ref.restrict M.emissionSupport := by rfl

instance [Countable S] : SigmaFinite M.restrictEmissionSupport.ref :=
  inferInstanceAs (SigmaFinite (M.ref.restrict M.emissionSupport))

@[simp] theorem restrictEmissionSupport_dens (s : S) (y : Y) :
    M.restrictEmissionSupport.dens s y = M.dens s y := by rfl

@[simp] theorem restrictEmissionSupport_init :
    M.restrictEmissionSupport.init = M.init := by rfl

@[simp] theorem restrictEmissionSupport_trans (s : S) :
    M.restrictEmissionSupport.trans s = M.trans s := by rfl

/-- Restricting the reference preserves every finite joint path density pointwise. -/
@[simp] theorem restrictEmissionSupport_jointDensity (x : ℕ → S) (y : ℕ → Y)
    (n : ℕ) : M.restrictEmissionSupport.jointDensity x y n = M.jointDensity x y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [jointDensity_succ, ih, restrictEmissionSupport_trans, restrictEmissionSupport_dens]

end TauCeti.HMM
