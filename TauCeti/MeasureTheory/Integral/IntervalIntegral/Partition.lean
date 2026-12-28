/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval integrals over a prefix of a partition

`Monotone.integral_eq_sum_add` splits the integral of an interval-integrable function
at an initial segment of a nondecreasing sequence of knots. The sum uses the indices of the
original partition.
-/

public section

open Finset MeasureTheory TauCeti

/-- For nondecreasing knots `t` and `τ ≥ tᵢ`, split the integral of an interval-integrable
function on `[t₀, τ]` into the complete cells before `i` and the integral from `tᵢ` to `τ`.
The endpoint can lie beyond the last knot. -/
theorem Monotone.integral_eq_sum_add {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : Monotone t) {i : Fin N}
    {τ : ℝ} (hτ : t i.castSucc ≤ τ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {μ : Measure ℝ} (hf : IntervalIntegrable f μ (t 0) τ) :
    ∫ s in t 0..τ, f s ∂μ =
      (∑ k ∈ univ.filter (· < i), ∫ s in t k.castSucc..t k.succ, f s ∂μ) +
        ∫ s in t i.castSucc..τ, f s ∂μ := by
  have hi := Set.mem_uIcc_of_le (ht (Fin.zero_le _)) hτ
  let u (k : Fin (i.val + 1)) := t (k.castLE (Nat.succ_le_succ i.isLt.le))
  have hu (k : Fin (i.val + 1)) : u k ∈ Set.uIcc (t 0) τ := by
    refine Set.mem_uIcc_of_le (ht (Fin.zero_le _)) ((ht ?_).trans hτ)
    simpa only [Fin.le_def, Fin.val_castLE, Fin.val_castSucc] using Nat.le_of_lt_succ k.isLt
  have hprev := intervalIntegral.sum_integral_adjacent_intervals_fin u fun k ↦
    hf.mono_set (Set.uIcc_subset_uIcc (hu k.castSucc) (hu k.succ))
  have hzero : u 0 = t 0 := by simp [u]
  have hlast : u (Fin.last i.val) = t i.castSucc := congrArg t (Fin.ext (by simp))
  rw [hzero, hlast] at hprev
  simp only [Fin.lt_def, ← prefixSum_def, prefixSum_eq_sum_castLE i.isLt.le]
  -- Casting the two endpoints of each prefix cell into the full mesh commutes with
  -- `castSucc` and `succ`: the underlying indices are still k and k + 1.
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (Set.uIcc_subset_uIcc_left hi)) (hf.mono_set (Set.uIcc_subset_uIcc_right hi)),
    ← hprev]
  simp [u]
