/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Certified Taylor remainder bounds

A boundary norm bound for a holomorphic function controls the truncation error of its Taylor
partial sum uniformly on a smaller disk. The main result is `norm_sub_taylor_partialSum_le`.
-/

public section

namespace TauCetiRoadmap.CertifiedFourierApproximation

open scoped BigOperators

noncomputable section

/-- Uniform Taylor remainder on a smaller disk, including the empty partial sum. -/
theorem norm_sub_taylor_partialSum_le (H : ℂ → ℂ) (ρ M r : ℝ)
    (hH : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) ρ))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖H z‖ ≤ M)
    (hrρ : r < ρ) (N : ℕ) (q : ℂ) (hq : ‖q‖ ≤ r) :
    ‖H q - ∑ n ∈ Finset.range N,
      (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
  have hr : 0 ≤ r := (norm_nonneg q).trans hq
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hM0 : 0 ≤ M := by
    refine (norm_nonneg (H (ρ : ℂ))).trans (hM (ρ : ℂ) ?_)
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  let a : ℕ → ℂ := fun n ↦
    (iteratedDeriv n H 0 / (n.factorial : ℂ)) * q ^ n
  have hqρ : ‖q‖ < ρ := hq.trans_lt hrρ
  have hqball : q ∈ Metric.ball (0 : ℂ) ρ := by
    exact mem_ball_zero_iff.mpr hqρ
  have hseries : HasSum a (H q) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hH.differentiableOn hqball
    simpa [a, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hs
  have htail : HasSum (fun n ↦ a (n + N))
      (H q - ∑ n ∈ Finset.range N, a n) :=
    (hasSum_nat_add_iff' N).2 hseries
  have ht0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have ht1 : r / ρ < 1 := (div_lt_one hρ).2 hrρ
  have hgeom : HasSum (fun n : ℕ ↦ M * (r / ρ) ^ N * (r / ρ) ^ n)
      (M * (r / ρ) ^ N / (1 - r / ρ)) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (hasSum_geometric_of_lt_one ht0 ht1).mul_left (M * (r / ρ) ^ N)
  have hterm (k : ℕ) : ‖a k‖ ≤ M * (r / ρ) ^ k := by
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      k hρ hH hM
    have _hkfac : 0 < (k.factorial : ℝ) := by positivity
    calc
      ‖a k‖ = ‖iteratedDeriv k H 0‖ / k.factorial * ‖q‖ ^ k := by
        simp [a]
      _ ≤ (k.factorial * M / ρ ^ k) / k.factorial * r ^ k := by
        gcongr
      _ = M * (r / ρ) ^ k := by
        rw [div_pow]
        field_simp [hρ.ne']
  have htail_bound : ‖H q - ∑ n ∈ Finset.range N, a n‖ ≤
      M * (r / ρ) ^ N / (1 - r / ρ) := by
    apply htail.norm_le_of_bounded hgeom
    intro n
    simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hterm (n + N)
  simpa [a] using htail_bound

end

end TauCetiRoadmap.CertifiedFourierApproximation
