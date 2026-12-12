/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import TauCeti.Analysis.MeanInequalities

/-!
# Schur's test with weights for double series

For a matrix `k : ι → κ → ℝ≥0∞`, conjugate exponents `p` and `q`, and weights
`u v : ι → κ → ℝ≥0∞` with `u i j ^ p⁻¹ * v i j ^ q⁻¹ = 1`, bounds `A` on the weighted row sums
`∑' j, k i j * u i j` and `B` on the weighted column sums `∑' i, k i j * v i j` give
`∑' i, ∑' j, k i j * a i * b j ≤ A ^ p⁻¹ * B ^ q⁻¹ * ‖a‖_p * ‖b‖_q`
(`ENNReal.tsum_tsum_mul_mul_le_of_tsum_le`). With `u = v = 1` this is Schur's test for the
counting measures; the classical weighted test is the case `u i j = (s j / r i) ^ p`,
`v i j = (r i / s j) ^ q` for positive finite `r` and `s`.

The sharper bound `ENNReal.tsum_tsum_mul_mul_le_rpow_mul_rpow` retains the weighted row and
column sums inside the two norm factors. It allows strict inequalities in individual rows or
columns to yield strictness of the bilinear bound.

The proof writes `k a b = ((k u) ^ p⁻¹ a) ((k v) ^ q⁻¹ b)` and applies Hölder's inequality
`ENNReal.inner_le_Lp_mul_Lq_tsum` on `ι × κ`. Everything is in `ℝ≥0∞`, so no summability is
assumed and both sides may be infinite.

## References

* G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  proof of Theorem 318, pp. 228–229, and Theorem 319, p. 230.
-/

public section

namespace ENNReal

open scoped ENNReal

/-- Weighted Hölder bound for a double series, retaining the weighted row and column sums
inside the two factors. This form also detects strict improvements in individual rows. -/
theorem tsum_tsum_mul_mul_le_rpow_mul_rpow {ι κ : Type*} (k : ι → κ → ℝ≥0∞)
    (a : ι → ℝ≥0∞) (b : κ → ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {u v : ι → κ → ℝ≥0∞} (huv : ∀ i j, u i j ^ p⁻¹ * v i j ^ q⁻¹ = 1) :
    ∑' i, ∑' j, k i j * a i * b j ≤
      (∑' i, a i ^ p * ∑' j, k i j * u i j) ^ p⁻¹ *
        (∑' j, b j ^ q * ∑' i, k i j * v i j) ^ q⁻¹ := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  -- The two factors of Hölder's inequality on `ι × κ`.
  set F : ι × κ → ℝ≥0∞ := fun z ↦ (k z.1 z.2 * u z.1 z.2) ^ p⁻¹ * a z.1
  set G : ι × κ → ℝ≥0∞ := fun z ↦ (k z.1 z.2 * v z.1 z.2) ^ q⁻¹ * b z.2
  have hFG (i : ι) (j : κ) : k i j * a i * b j = F (i, j) * G (i, j) := by
    have hk : k i j ^ p⁻¹ * k i j ^ q⁻¹ = k i j := by
      rw [← rpow_add_of_nonneg _ _ hpq.inv_nonneg hpq.symm.inv_nonneg, hpq.inv_add_inv_eq_one,
        rpow_one]
    simp only [F, G, mul_rpow_of_nonneg _ _ hpq.inv_nonneg,
      mul_rpow_of_nonneg _ _ hpq.symm.inv_nonneg]
    calc k i j * a i * b j
        = k i j ^ p⁻¹ * k i j ^ q⁻¹ * (u i j ^ p⁻¹ * v i j ^ q⁻¹) * a i * b j := by
          rw [hk, huv, mul_one]
      _ = _ := by ring
  have hF (i : ι) (j : κ) : F (i, j) ^ p = a i ^ p * (k i j * u i j) := by
    simp only [F]
    rw [mul_rpow_of_nonneg _ _ hp.le, ← rpow_mul, inv_mul_cancel₀ hp.ne', rpow_one, mul_comm]
  have hG (i : ι) (j : κ) : G (i, j) ^ q = b j ^ q * (k i j * v i j) := by
    simp only [G]
    rw [mul_rpow_of_nonneg _ _ hq.le, ← rpow_mul, inv_mul_cancel₀ hq.ne', rpow_one, mul_comm]
  have hFsum : ∑' z, F z ^ p = ∑' i, a i ^ p * ∑' j, k i j * u i j := by
    simp only [_root_.tsum_prod', hF, ENNReal.tsum_mul_left]
  have hGsum : ∑' z, G z ^ q = ∑' j, b j ^ q * ∑' i, k i j * v i j := by
    rw [_root_.tsum_prod', _root_.tsum_comm]
    simp only [hG, ENNReal.tsum_mul_left]
  calc ∑' i, ∑' j, k i j * a i * b j = ∑' z, F z * G z := by
        rw [_root_.tsum_prod']
        exact tsum_congr fun i ↦ tsum_congr fun j ↦ hFG i j
    _ ≤ (∑' z, F z ^ p) ^ (1 / p) * (∑' z, G z ^ q) ^ (1 / q) :=
        inner_le_Lp_mul_Lq_tsum F G hpq
    _ = _ := by rw [one_div, one_div, hFsum, hGsum]

/-- **Schur's test with weights for double series.** Let `p` and `q` be conjugate exponents and
let the weights `u`, `v` satisfy `u i j ^ p⁻¹ * v i j ^ q⁻¹ = 1`. If the weighted row sums
`∑' j, k i j * u i j` are at most `A` and the weighted column sums `∑' i, k i j * v i j` are at
most `B`, then `∑' i, ∑' j, k i j * a i * b j ≤ A ^ p⁻¹ * B ^ q⁻¹ * ‖a‖_p * ‖b‖_q`. -/
theorem tsum_tsum_mul_mul_le_of_tsum_le {ι κ : Type*} (k : ι → κ → ℝ≥0∞) (a : ι → ℝ≥0∞)
    (b : κ → ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q) {u v : ι → κ → ℝ≥0∞}
    (huv : ∀ i j, u i j ^ p⁻¹ * v i j ^ q⁻¹ = 1) {A B : ℝ≥0∞}
    (hA : ∀ i, ∑' j, k i j * u i j ≤ A) (hB : ∀ j, ∑' i, k i j * v i j ≤ B) :
    ∑' i, ∑' j, k i j * a i * b j ≤
      A ^ p⁻¹ * B ^ q⁻¹ * (∑' i, a i ^ p) ^ p⁻¹ * (∑' j, b j ^ q) ^ q⁻¹ := by
  calc _ ≤ (∑' i, a i ^ p * ∑' j, k i j * u i j) ^ p⁻¹ *
        (∑' j, b j ^ q * ∑' i, k i j * v i j) ^ q⁻¹ :=
          tsum_tsum_mul_mul_le_rpow_mul_rpow k a b hpq huv
    _ ≤ ((∑' i, a i ^ p) * A) ^ p⁻¹ * ((∑' j, b j ^ q) * B) ^ q⁻¹ := by
        simp only [← ENNReal.tsum_mul_right]
        exact mul_le_mul'
          (rpow_le_rpow (tsum_le_tsum fun i ↦ mul_le_mul_right (hA i) _) hpq.inv_nonneg)
          (rpow_le_rpow (tsum_le_tsum fun j ↦ mul_le_mul_right (hB j) _) hpq.symm.inv_nonneg)
    _ = _ := by
        rw [mul_rpow_of_nonneg _ _ hpq.inv_nonneg, mul_rpow_of_nonneg _ _ hpq.symm.inv_nonneg]
        ring

end ENNReal
