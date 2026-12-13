/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Monotonicity of dyadically weighted `ℓ^q` sequences

This file records monotonicity of `Memℓp` for real sequences weighted by powers `2 ^ (s * j)` of
dyadic scales.

## Main declarations

* `Memℓp.two_rpow_mul_mono` and `Memℓp.two_rpow_mul_of_lt`: for a real sequence `a`,
  `(2^{js} aⱼ)ⱼ ∈ ℓ^q` implies `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` when `s' ≤ s` and `q ≤ q'`, or when
  `s' < s` and `q' ≠ 0`; the monotonicity of the Besov scale, both on Euclidean space and on the
  torus, is this statement for `aⱼ = ‖Δⱼ u‖_p`.
-/

public section

open scoped ENNReal

/-- **Monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real sequence
`a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' ≤ s` and `q ≤ q'`. -/
theorem Memℓp.two_rpow_mul_mono {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' ≤ s) (hq : q ≤ q') :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  refine (h.of_exponent_ge hq).mono' fun j ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)]
  gcongr
  exact one_le_two

/-- **Strict monotonicity of dyadically weighted sequences.** If `(2^{js} aⱼ)ⱼ ∈ ℓ^q` for a real
sequence `a`, then `(2^{js'} aⱼ)ⱼ ∈ ℓ^{q'}` for `s' < s`, every `q` and every `q' ≠ 0`: the
weighted sequence for `s'` decays geometrically. -/
theorem Memℓp.two_rpow_mul_of_lt {a : ℕ → ℝ} {s s' : ℝ} {q q' : ℝ≥0∞}
    (h : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s * j) * a j) q) (hs : s' < s) (hq' : q' ≠ 0) :
    Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ (s' * j) * a j) q' := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (h.of_exponent_ge le_top)
  refine Memℓp.of_norm_le_geometric (C := C) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)) (fun j ↦ ?_) hq'
  have hj : ‖(2 : ℝ) ^ (s * j) * a j‖ ≤ C := hC ⟨j, rfl⟩
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s * j)) (by positivity)] at hj
  rw [norm_mul, Real.norm_of_nonneg (r := (2 : ℝ) ^ (s' * j)) (by positivity),
    ← Real.rpow_sub_pow_mul_rpow_mul_natCast two_pos s' s j, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left hj (by positivity)
