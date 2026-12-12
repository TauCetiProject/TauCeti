/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Baum's auxiliary function

The auxiliary function compares two models at the same observed record. A support-preserving
increase in its value implies an increase in the forward likelihood.
-/

public section
noncomputable section
open Finset
open scoped ENNReal
namespace TauCeti.HMM

variable {S Y : Type*} [Fintype S] [MeasurableSpace Y] (M N : HMM S Y)

private abbrev pathMass (M : HMM S Y) (y : ℕ → Y) (n : ℕ) (x : Fin (n + 1) → S) :=
  (M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal

/-- Baum's auxiliary function, weighted by joint path densities at the source model. -/
@[expose] def auxiliary (y : ℕ → Y) (n : ℕ) : ℝ :=
  ∑ x : Fin (n + 1) → S, (M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal *
    Real.log (N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n).toReal

/-- Every path given positive weight by the source model also has positive candidate weight. -/
@[expose] def KeepsPaths (y : ℕ → Y) (n : ℕ) : Prop :=
  ∀ x : Fin (n + 1) → S, M.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0 →
    N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n ≠ 0

private theorem toReal_likelihood_eq_sum (y : ℕ → Y) (n : ℕ) :
    (M.likelihood y n).toReal = ∑ x, pathMass M y n x := by
  rw [M.likelihood_eq_tsum, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ M.jointDensity_ne_top _ _ _)]

/-- Baum's inequality for finite hidden state spaces and arbitrary observation spaces. -/
theorem auxiliary_sub_le (y : ℕ → Y) (n : ℕ) (h : M.KeepsPaths N y n) :
    M.auxiliary N y n - M.auxiliary M y n ≤ (M.likelihood y n).toReal *
      (Real.log (N.likelihood y n).toReal - Real.log (M.likelihood y n).toReal) := by
  classical
  let a := pathMass M y n
  let b := pathMass N y n
  have ha (x) : 0 ≤ a x := ENNReal.toReal_nonneg
  have hb (x) : 0 ≤ b x := ENNReal.toReal_nonneg
  have hzero (x) (hx : b x = 0) : a x = 0 := by
    have hbx : N.jointDensity (fun i ↦ x (Fin.clamp i n)) y n = 0 := by
      simpa [b, pathMass, ENNReal.toReal_eq_zero_iff] using hx
    by_contra hax
    apply h x _ hbx
    intro hmx
    exact hax (by simp [a, pathMass, hmx])
  have hs := TauCeti.sum_mul_log_div_le_of_nonneg (s := univ)
    (fun x _ ↦ ha x) (fun x _ ↦ hb x) (fun x _ ↦ hzero x)
  rw [M.toReal_likelihood_eq_sum, N.toReal_likelihood_eq_sum]
  change (∑ x, a x * Real.log (b x)) - ∑ x, a x * Real.log (a x) ≤
    (∑ x, a x) * (Real.log (∑ x, b x) - Real.log (∑ x, a x))
  by_cases hz : ∀ x, a x = 0
  · simp [hz]
  obtain ⟨j, hj⟩ := not_forall.mp hz
  have hA := sum_pos' (fun x (_ : x ∈ univ) ↦ ha x) ⟨j, mem_univ _, (ha j).lt_of_ne' hj⟩
  have hB := sum_pos' (fun x (_ : x ∈ univ) ↦ hb x)
    ⟨j, mem_univ _, (hb j).lt_of_ne' (mt (hzero j) hj)⟩
  have hterms (x) : a x * Real.log (a x / b x) =
      a x * Real.log (a x) - a x * Real.log (b x) := by
    by_cases hx : a x = 0
    · simp [hx]
    rw [Real.log_div hx (mt (hzero x) hx), mul_sub]
  simp_rw [hterms] at hs
  rw [sum_sub_distrib, Real.log_div hA.ne' hB.ne'] at hs
  linarith only [hs]

/-- A support-preserving improvement of Baum's auxiliary function increases the likelihood. -/
theorem likelihood_le_of_auxiliary_le (y : ℕ → Y) (n : ℕ) (h : M.KeepsPaths N y n)
    (haux : M.auxiliary M y n ≤ M.auxiliary N y n) :
    M.likelihood y n ≤ N.likelihood y n := by
  by_cases hz : M.likelihood y n = 0
  · simp [hz]
  have hA := ENNReal.toReal_pos hz (M.likelihood_ne_top y n)
  have hn : N.likelihood y n ≠ 0 := by
    intro hn
    rw [M.likelihood_eq_tsum] at hz
    rw [N.likelihood_eq_tsum, tsum_eq_zero_iff] at hn
    apply hz
    rw [tsum_eq_zero_iff]
    intro x
    by_contra hx
    exact h x hx (hn x)
  have hB := ENNReal.toReal_pos hn (N.likelihood_ne_top y n)
  have hg := M.auxiliary_sub_le N y n h
  have hd := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr haux).trans hg) hA
  exact (ENNReal.toReal_le_toReal (M.likelihood_ne_top y n) (N.likelihood_ne_top y n)).mp
    ((Real.log_le_log_iff hA hB).mp (sub_nonneg.mp hd))

end TauCeti.HMM
