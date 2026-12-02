/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.UnitCircle

/-!
# A lower bound for harmonic cosine sums

Pomerance's uniform lower bound for `∑ j ∈ Finset.Icc 1 n, cos (j * θ) / j` is an input to
explicit bounds for harmonic sums of absolute sines and hence to parity-sensitive
Pólya–Vinogradov inequalities.

The proof uses the logarithmic cosine series with its explicit remainder. Close to zero,
every term is nonnegative. Elsewhere, concavity of `log y - y / (n + 1)` bounds the remainder
estimate by its endpoint values, with `y = 1 / sin (θ / 2)`.

See C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11 (2011), 531–542,
Lemma 2. This proof uses the logarithmic-series remainder rather than the location of the
minimum of the cosine polynomial.
-/

public section

open Finset Real

namespace Real

private theorem cosine_harmonic_lower_of_mem {θ : ℝ} {n : ℕ}
    (hθπ : θ ≤ π) (hθn : π / 2 ≤ n * θ) :
    -log 2 - 2 / (n + 1 : ℝ) ≤ ∑ j ∈ Icc 1 n, cos (j * θ) / j := by
  have hθ₀ : 0 < θ := by nlinarith [pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn₀ : (0 : ℝ) < n := by nlinarith [pi_pos]
  have hn : 0 < n := by exact_mod_cast hn₀
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs₀ : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hs : 1 / (2 * n : ℝ) ≤ sin (θ / 2) := by
    have h := mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ π / 2)
    have hdiv : 1 / (2 * n : ℝ) ≤ θ / π := by
      rw [div_le_div_iff₀ (by positivity) pi_pos]
      nlinarith
    exact hdiv.trans (by convert h using 1; ring)
  have hy₁ : 1 ≤ (sin (θ / 2))⁻¹ := (one_le_inv₀ hs₀).mpr (sin_le_one _)
  have hy₂ : (sin (θ / 2))⁻¹ ≤ 2 * n := by
    simpa using (inv_anti₀ (by positivity : 0 < 1 / (2 * n : ℝ)) hs)
  have hlog : 2 * (n - 1 : ℝ) / (n + 1) ≤ log n := by
    have h := sum_range_le_log_div
      (x := (n - 1 : ℝ) / (n + 1)) (by positivity) (by
        rw [div_lt_one (by positivity : (0 : ℝ) < n + 1)]; linarith) 1
    have heq : (1 + (n - 1 : ℝ) / (n + 1)) / (1 - (n - 1 : ℝ) / (n + 1)) = n := by
      field_simp
      ring
    simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one, div_one,
      heq] at h
    rw [mul_div_assoc]
    linarith
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (fun y : ℝ ↦ log y - y / (n + 1)) :=
    strictConcaveOn_log_Ioi.concaveOn.sub (by
      simpa only [smul_eq_mul, id_eq, mul_comm, div_eq_mul_inv] using
        (convexOn_id (convex_Ioi (0 : ℝ))).smul (by positivity : 0 ≤ (n + 1 : ℝ)⁻¹))
  have htwo : (0 : ℝ) < 2 * n := by positivity
  have hmin := hconc.ge_on_segment (x := 1) (y := 2 * n)
    (by norm_num) htwo (z := (sin (θ / 2))⁻¹) (by
      rw [segment_eq_Icc (by linarith : (1 : ℝ) ≤ 2 * n)]; exact ⟨hy₁, hy₂⟩)
  have hend : -2 / (n + 1 : ℝ) ≤ min (log 1 - 1 / (n + 1))
      (log (2 * n) - (2 * n) / (n + 1)) := by
    rw [le_min_iff, log_one, log_mul (by norm_num) (by positivity)]
    constructor
    · simp only [div_eq_mul_inv, zero_sub]
      nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ (n + 1 : ℝ))]
    · have hlog₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
      have heq : -2 / (n + 1 : ℝ) + (2 * n) / (n + 1) = 2 * (n - 1 : ℝ) / (n + 1) := by ring
      linarith
  have htail := abs_sub_sum_Icc_cos_mul_div_le θ ⟨hθ₀, by linarith [pi_pos]⟩ n
  rw [log_mul (by norm_num) hs₀.ne', neg_add] at htail
  have hkernel := hend.trans hmin
  rw [log_inv, neg_div] at hkernel
  have heq : 1 / ((n + 1 : ℝ) * sin (θ / 2)) = (sin (θ / 2))⁻¹ / (n + 1) := by
    simp [mul_comm, div_eq_mul_inv]
  rw [heq] at htail
  linarith [(le_abs_self _).trans htail]

/-- **Pomerance's lower bound for harmonic cosine sums.** For every real angle and every
number of terms (including the empty sum), `∑ j ∈ Icc 1 n, cos (j * θ) / j > -log 2 - 2 / n`.
See Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Lemma 2. -/
theorem neg_log_two_sub_two_div_lt_sum_Icc_cos_mul_div (θ : ℝ) (n : ℕ) :
    -log 2 - 2 / (n : ℝ) < ∑ j ∈ Icc 1 n, cos (j * θ) / j := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using log_pos (by norm_num : (1 : ℝ) < 2)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound {t : ℝ} (ht : t ∈ Set.Icc 0 π) :
      -log 2 - 2 / (n : ℝ) < ∑ j ∈ Icc 1 n, cos (j * t) / j := by
    by_cases hsmall : n * t ≤ π / 2
    · have hsum : 0 ≤ ∑ j ∈ Icc 1 n, cos (j * t) / j := by
        refine sum_nonneg fun j hj ↦ div_nonneg (cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
          (Nat.cast_nonneg j)
        · nlinarith [pi_pos, mul_nonneg (Nat.cast_nonneg j) ht.1]
        · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hj).2) ht.1).trans hsmall
      have : 0 < log 2 + 2 / (n : ℝ) := add_pos_of_nonneg_of_pos
        (log_nonneg (by norm_num)) (by positivity)
      linarith
    · have h := cosine_harmonic_lower_of_mem ht.2 (le_of_not_ge hsmall)
      have hdiv : 2 / (n + 1 : ℝ) < 2 / (n : ℝ) := by
        exact div_lt_div_of_pos_left (by norm_num) hn₀ (by linarith)
      linarith
  -- Reduce modulo the period, then use evenness to reach `[0, π]`.
  have hper : Function.Periodic (fun t : ℝ ↦ ∑ j ∈ Icc 1 n, cos (j * t) / j) (2 * π) := by
    intro t
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, (cos_periodic.nat_mul j) (j * t)]
  obtain ⟨t, ht, heq⟩ := hper.exists_mem_Ico two_pi_pos θ (-π)
  have habs : |t| ∈ Set.Icc 0 π := ⟨abs_nonneg _, abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩⟩
  have heven : (∑ j ∈ Icc 1 n, cos (j * |t|) / j) = ∑ j ∈ Icc 1 n, cos (j * t) / j := by
    refine sum_congr rfl fun j _ ↦ ?_
    simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)] using
      congrArg (· / (j : ℝ)) (cos_abs ((j : ℝ) * t))
  rw [heq, ← heven]
  exact hbound habs

end Real
