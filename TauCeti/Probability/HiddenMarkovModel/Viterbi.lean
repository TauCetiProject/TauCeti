/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Max-product decoding for hidden Markov models

The Viterbi variable of a state is the supremum of the joint densities of paths ending in that
state. The recursion first maximizes over the previous state and then applies the emission
density at the new state. For finite state spaces a path attains each terminal supremum.
The extended-real max-sum recursion computes its logarithm, including at a zero score.

## References

* L. Rabiner, *A Tutorial on Hidden Markov Models and Selected Applications in Speech
  Recognition*, Proceedings of the IEEE **77** (1989), equations (30)–(33).
* R. van Handel, *Hidden Markov Models*, Princeton lecture notes (2008), Theorem 3.6.
-/

public section
noncomputable section
namespace TauCeti.HMM

open scoped ENNReal

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y) (y : ℕ → Y)

/-- The best joint density at a prescribed final state, computed by max-product recursion. -/
def viterbi : ℕ → S → ℝ≥0∞
  | 0, s => M.init s * M.dens s (y 0)
  | n + 1, s => (⨆ r, viterbi n r * M.trans r s) * M.dens s (y (n + 1))

@[simp] theorem viterbi_zero (s : S) : M.viterbi y 0 s = M.init s * M.dens s (y 0) := by rfl

@[simp] theorem viterbi_succ (n : ℕ) (s : S) :
    M.viterbi y (n + 1) s = (⨆ r, M.viterbi y n r * M.trans r s) * M.dens s (y (n + 1)) := by
  rfl

/-- The score of any individual path is bounded by the score at its terminal state. -/
theorem jointDensity_le_viterbi (x : ℕ → S) (n : ℕ) :
    M.jointDensity x y n ≤ M.viterbi y n (x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [jointDensity_succ, viterbi_succ]
    apply mul_le_mul_left
    exact (mul_le_mul_left ih _).trans
      (le_iSup (fun r ↦ M.viterbi y n r * M.trans r (x (n + 1))) (x n))

private theorem jointDensity_update_succ (x : ℕ → S) (s : S) (n : ℕ) :
    M.jointDensity (Function.update x (n + 1) s) y (n + 1) =
      M.jointDensity x y n * M.trans (x n) s * M.dens s (y (n + 1)) := by
  rw [jointDensity_succ, M.jointDensity_congr (x' := x) (y' := y)
    (fun t ht ↦ Function.update_of_ne (by omega) _ _) (fun _ _ ↦ rfl)]
  simp

/-- Maximizing over the paths with a fixed terminal state gives its Viterbi score. -/
theorem viterbi_eq_iSup_jointDensity (n : ℕ) (s : S) :
    M.viterbi y n s = ⨆ x : {x : ℕ → S // x n = s}, M.jointDensity x.val y n := by
  apply le_antisymm _ (iSup_le fun x ↦ by
    simpa only [x.property] using M.jointDensity_le_viterbi y x.val n)
  induction n generalizing s with
  | zero =>
    exact (le_iSup (fun x : {x : ℕ → S // x 0 = s} ↦ M.jointDensity x.val y 0)
      ⟨fun _ ↦ s, rfl⟩).trans_eq' (by simp)
  | succ n ih =>
    rw [viterbi_succ, ENNReal.iSup_mul]
    refine iSup_le fun r ↦ ?_
    calc
      _ ≤ ((⨆ x : {x : ℕ → S // x n = r}, M.jointDensity x.val y n) * M.trans r s) *
          M.dens s (y (n + 1)) := by gcongr; exact ih r
      _ ≤ _ := by
        rw [ENNReal.iSup_mul, ENNReal.iSup_mul]
        refine iSup_le fun x ↦ ?_
        let z : {z : ℕ → S // z (n + 1) = s} :=
          ⟨Function.update x.val (n + 1) s, Function.update_self ..⟩
        apply le_trans _ (le_iSup (fun z : {z : ℕ → S // z (n + 1) = s} ↦
          M.jointDensity z.val y (n + 1)) z)
        simp only [z, jointDensity_update_succ, x.property, le_refl]

/-- Over a finite state space every terminal state has a path attaining its score. -/
theorem exists_jointDensity_eq_viterbi [Finite S] (n : ℕ) (s : S) :
    ∃ x : ℕ → S, x n = s ∧ M.jointDensity x y n = M.viterbi y n s := by
  have : Nonempty S := ⟨s⟩
  induction n generalizing s with
  | zero => exact ⟨fun _ ↦ s, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := Finite.exists_max fun r ↦ M.viterbi y n r * M.trans r s
    obtain ⟨x, hx, hscore⟩ := ih r
    refine ⟨Function.update x (n + 1) s, Function.update_self .., ?_⟩
    rw [jointDensity_update_succ, hx, hscore, viterbi_succ,
      le_antisymm (iSup_le hr) (le_iSup (fun i ↦ M.viterbi y n i * M.trans i s) r)]

/-- On finite state spaces a Viterbi score is finite, including for unbounded emission densities. -/
theorem viterbi_ne_top [Finite S] (n : ℕ) (s : S) : M.viterbi y n s ≠ ∞ := by
  obtain ⟨x, _, hx⟩ := M.exists_jointDensity_eq_viterbi y n s
  exact hx ▸ M.jointDensity_ne_top x y n

/-- The extended-real max-sum recursion, with logarithmic initial, transition and emission
weights. An impossible state or transition has logarithmic weight `⊥`. -/
def viterbiLog : ℕ → S → EReal
  | 0, s => ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0))
  | n + 1, s => (⨆ r, viterbiLog n r + ENNReal.log (M.trans r s)) +
      ENNReal.log (M.dens s (y (n + 1)))

@[simp] theorem viterbiLog_zero (s : S) :
    M.viterbiLog y 0 s = ENNReal.log (M.init s) + ENNReal.log (M.dens s (y 0)) := by rfl

@[simp] theorem viterbiLog_succ (n : ℕ) (s : S) :
    M.viterbiLog y (n + 1) s = (⨆ r, M.viterbiLog y n r + ENNReal.log (M.trans r s)) +
      ENNReal.log (M.dens s (y (n + 1))) := by rfl

/-- Max-sum decoding is the extended-real logarithm of max-product decoding. -/
theorem viterbiLog_eq_log_viterbi (n : ℕ) (s : S) :
    M.viterbiLog y n s = ENNReal.log (M.viterbi y n s) := by
  induction n generalizing s with
  | zero => simp only [viterbiLog_zero, viterbi_zero, ENNReal.log_mul_add]
  | succ n ih =>
    rw [viterbiLog_succ, viterbi_succ, ENNReal.log_mul_add]
    congr 1
    simpa only [ENNReal.logOrderIso_apply, ENNReal.log_mul_add, ih] using
      (ENNReal.logOrderIso.map_iSup (fun r ↦ M.viterbi y n r * M.trans r s)).symm

end TauCeti.HMM
