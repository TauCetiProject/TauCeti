/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Norm majorants for finite families of scalar power series

These bounds depend only on finite-index norm, power, and convolution data. They are extracted
from the all-order Frobenius estimates, so other scalar-series constructions can reuse them.
-/

public noncomputable section

open Finset
open scoped BigOperators

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The lower powers occurring in an order-`s` equation grow at most like `n^(s-1)`.
This is the one-power saving that makes the Frobenius majorant retain the full coefficient
radius rather than merely a smaller positive radius. -/
theorem norm_add_nat_pow_fin_le {s : ℕ} (α : 𝕜) (j : Fin s)
    {k n : ℕ} (hkn : k ≤ n) :
    ‖(α + k) ^ (j : ℕ)‖ ≤ ((‖α‖ + 1) * (n + 1)) ^ (s - 1) := by
  rw [norm_pow]
  have hbase : ‖α + k‖ ≤ (‖α‖ + 1) * (n + 1) := by
    calc
      ‖α + k‖ ≤ ‖α‖ + ‖(k : 𝕜)‖ := norm_add_le _ _
      _ ≤ ‖α‖ + k := add_le_add le_rfl (by simpa using (Nat.norm_cast_le (α := 𝕜) k))
      _ ≤ (‖α‖ + 1) * (n + 1) := by
        have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
        nlinarith [norm_nonneg α]
  calc
    ‖α + k‖ ^ (j : ℕ) ≤ ((‖α‖ + 1) * (n + 1)) ^ (j : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) hbase _
    _ ≤ ((‖α‖ + 1) * (n + 1)) ^ (s - 1) :=
      pow_le_pow_right₀ (by nlinarith [norm_nonneg α]) (by omega)

/-- A single convolution summand, after multiplying by the radius weight, has the expected
`n^(s-1)` bound. -/
theorem norm_frobenius_summand_mul_pow_le {s : ℕ} {u c : ℕ → 𝕜}
    {α : 𝕜} (j : Fin s) {t M D : ℝ} {k n : ℕ} (ht : 0 ≤ t)
    (hu : ∀ m, ‖u m‖ * t ^ m ≤ M) (hkn : k ≤ n)
    (hc : ‖c k‖ * t ^ k ≤ D) :
    ‖u (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
      M * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
  rw [← pow_sub_mul_pow t (by omega : k ≤ n + 1), norm_mul, norm_mul]
  calc
    ‖u (n + 1 - k)‖ * ‖(α + k) ^ (j : ℕ)‖ *
          ‖c k‖ *
        (t ^ (n + 1 - k) * t ^ k) =
        (‖u (n + 1 - k)‖ * t ^ (n + 1 - k)) * ‖(α + k) ^ (j : ℕ)‖ *
          (‖c k‖ * t ^ k) := by ring
    _ ≤ M * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
      have hM : 0 ≤ M := (by positivity : 0 ≤ ‖u 0‖ * t ^ 0).trans (hu 0)
      exact mul_le_mul
        (mul_le_mul (hu _) (norm_add_nat_pow_fin_le α j hkn) (norm_nonneg _) hM)
        hc (by positivity) (mul_nonneg hM (by positivity))

/-- Summing the preceding estimate over all lower Euler powers only sums their coefficient
bounds. -/
theorem norm_sum_frobenius_summand_mul_pow_le {s : ℕ}
    {u : Fin s → ℕ → 𝕜} {c : ℕ → 𝕜} {M : Fin s → ℝ} {α : 𝕜}
    {t D : ℝ} {k n : ℕ} (ht : 0 ≤ t) (hu : ∀ j m, ‖u j m‖ * t ^ m ≤ M j)
    (hkn : k ≤ n) (hc : ‖c k‖ * t ^ k ≤ D) :
    ‖∑ j : Fin s, u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) ≤
      (∑ j, M j) * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
  calc
    ‖∑ j : Fin s, u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1)
        ≤ (∑ j : Fin s, ‖u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖) *
            t ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ = ∑ j : Fin s,
        ‖u j (n + 1 - k) * (α + k) ^ (j : ℕ) * c k‖ * t ^ (n + 1) := by
      rw [Finset.sum_mul]
    _ ≤ ∑ j : Fin s, M j * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D :=
      Finset.sum_le_sum fun j _ ↦
        norm_frobenius_summand_mul_pow_le j ht (hu j) hkn hc
    _ = (∑ j, M j) * ((‖α‖ + 1) * (n + 1)) ^ (s - 1) * D := by
      rw [Finset.sum_mul, Finset.sum_mul]

/-- Lower-order indicial terms have at most degree `s - 1`. -/
theorem norm_lower_eulerIndicial_le {s : ℕ} {c : Fin s → 𝕜} {z : 𝕜}
    (hz : 1 ≤ ‖z‖) :
    ‖∑ j : Fin s, c j * z ^ (j : ℕ)‖ ≤
      (∑ j : Fin s, ‖c j‖) * ‖z‖ ^ (s - 1) := by
  calc
    ‖∑ j : Fin s, c j * z ^ (j : ℕ)‖ ≤
        ∑ j : Fin s, ‖c j * z ^ (j : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin s, ‖c j‖ * ‖z‖ ^ (s - 1) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hz (by omega)) (norm_nonneg _)
    _ = (∑ j : Fin s, ‖c j‖) * ‖z‖ ^ (s - 1) := by rw [Finset.sum_mul]

end TauCeti
