/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Reference.Basic
public import TauCeti.Probability.HiddenMarkovModel.Forward
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# A σ-finite reference for the reachable part of any hidden Markov model

A countable set contains the initial support and is closed under supported transitions.
Rows outside this set never affect a finite path score.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace TauCeti.HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-- Restricting the reference to emission support preserves all forward scores. -/
@[simp] theorem restrictEmissionSupport_forward :
    M.restrictEmissionSupport.forward = M.forward := by
  funext y n s
  simp only [forward_eq_tsum, restrictEmissionSupport_jointDensity]

/-- Restricting the reference to emission support preserves the likelihood of each record. -/
@[simp] theorem restrictEmissionSupport_likelihood :
    M.restrictEmissionSupport.likelihood = M.likelihood := by
  funext y n
  simp only [likelihood_def, restrictEmissionSupport_forward]

/-- For an arbitrary hidden state type, there is a countable set of hidden states containing
the initial support and closed under supported transitions. -/
theorem exists_countable_closed_support :
    ∃ R : Set S, R.Countable ∧ M.init.support ⊆ R ∧
      ∀ s ∈ R, (M.trans s).support ⊆ R := by
  let layer : ℕ → Set S := Nat.rec M.init.support fun _ T ↦ ⋃ s ∈ T, (M.trans s).support
  have hc (n : ℕ) : (layer n).Countable := by
    induction n with
    | zero => exact M.init.support_countable
    | succ n ih => exact ih.biUnion fun s _ ↦ (M.trans s).support_countable
  refine ⟨⋃ n, layer n, Set.countable_iUnion hc, fun _ hs ↦ Set.mem_iUnion.mpr ⟨0, hs⟩, ?_⟩
  intro s hs t ht
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
  exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion₂.mpr ⟨s, hn, ht⟩⟩

/-- For every model `M` there is a model `N` on the same states with a σ-finite reference,
the same initial and transition weights, and the same joint densities, forward scores and
likelihoods as `M`. Emission rows of states unreachable from the initial support may change. -/
theorem exists_sigmaFinite_ref_same_scores :
    ∃ N : HMM S Y, SigmaFinite N.ref ∧ N.init = M.init ∧ N.trans = M.trans ∧
      N.jointDensity = M.jointDensity ∧ N.forward = M.forward ∧ N.likelihood = M.likelihood := by
  classical
  obtain ⟨R, hc, hi, ht⟩ := M.exists_countable_closed_support
  obtain ⟨z, hz⟩ := M.init.support_nonempty
  let pick (s : S) : R := if h : s ∈ R then ⟨s, h⟩ else ⟨z, hi hz⟩
  let A (r : R) := {y | 0 < (M.dens r y : ℝ≥0∞)}
  have : Countable R := hc.to_subtype
  have hA (r : R) : SigmaFinite (M.ref.restrict (A r)) :=
    TauCeti.sigmaFinite_restrict_pos_of_lintegral_rpow_ne_top (p := 1)
      (by fun_prop) one_pos (by simp [M.lintegral_dens])
  let N : HMM S Y := { M with
    ref := M.ref.restrict (⋃ r, A r)
    dens := fun s ↦ M.dens (pick s)
    measurable_dens := fun _ ↦ M.measurable_dens _
    lintegral_dens := fun s ↦ by
      rw [setLIntegral_eq_of_support_subset]
      · exact M.lintegral_dens _
      · intro y hy
        exact Set.mem_iUnion.mpr ⟨pick s, pos_iff_ne_zero.mpr hy⟩ }
  have hd {s : S} (hs : s ∈ R) : N.dens s = M.dens s := by simp [N, pick, hs]
  have hj : N.jointDensity = M.jointDensity := by
    funext x y n
    suffices h : N.jointDensity x y n = M.jointDensity x y n ∧
        (x n ∉ R → M.jointDensity x y n = 0) from h.1
    induction n with
    | zero =>
      by_cases h : x 0 ∈ R
      · simp [jointDensity_zero, hd h, h, show N.init = M.init from rfl]
      · have hz' := (M.init.apply_eq_zero_iff _).2 (fun hs ↦ h (hi hs))
        simp [jointDensity_zero, show N.init = M.init from rfl, hz']
    | succ n ih =>
      simp only [jointDensity_succ, ih.1, show N.trans = M.trans from rfl]
      by_cases h : x (n + 1) ∈ R
      · simp [hd h, h]
      · by_cases hp : x n ∈ R
        · have hz' := ((M.trans (x n)).apply_eq_zero_iff _).2 (fun hs ↦ h (ht _ hp hs))
          simp [hz']
        · simp [ih.2 hp]
  have hf : N.forward = M.forward := by
    funext y n s
    simp only [forward_eq_tsum, hj]
  refine ⟨N, inferInstanceAs (SigmaFinite (M.ref.restrict (⋃ r, A r))), rfl, rfl, hj, hf, ?_⟩
  funext y n
  simp only [likelihood_def, hf]

end TauCeti.HMM
