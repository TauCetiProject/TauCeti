/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
import TauCeti.NumberTheory.LSeries.Term

/-!
# Gaussian cutoffs for Dirichlet series

On the circle of radius `1 / X`, the real part of the quadratic term in the Gaussian
weight shifts the logarithmic cutoff `U` by a real number in `[0, X²]`. This gives a
common majorant at a real reference point `1 + v` for two sums used in the short-window
prime argument: the initial Dirichlet polynomial on the left of that point and
the tail beyond the window on its right.

The comparison uses absolute convergence at the reference point. In the tail
application it also supplies absolute convergence of the restricted series.

## Main definitions and results

* `TauCeti.LSeries.gaussianShift`: the displacement `X ^ 2 / 2 * (1 + X * z.re)` induced by the
  Gaussian weight on the circle `‖X * z‖ = 1`, with defining equation `gaussianShift_def`.
* `TauCeti.LSeries.gaussianShift_mem_Icc`: on `‖X * z‖ ≤ 1`, `gaussianShift X z ∈ [0, X²]`.
* `TauCeti.LSeries.norm_exp_gaussian_eq`: on `‖X * z‖ = 1`, the Gaussian norm is
  `exp ((U + gaussianShift X z) * z.re - 2)`.
* `TauCeti.LSeries.exists_hasSum_term_gaussian_bound`: majorizes a Gaussian-weighted restricted
  Dirichlet series by its absolute sum at `1 + v` times the Gaussian at the shifted cutoff.
* `TauCeti.LSeries.norm_gaussian_mul_tsum_term_le`: on the scaled unit circle, with `X² ≤ U`
  and the shifted cutoff condition, the absolutely convergent restricted sum at `1 + 1/U`
  bounds the Gaussian-weighted sum.

## References

* L. Alpöge, Lean formalization of the Riemann hypothesis for Dirichlet `L`-functions,
  `New.norm_sub_mul_sum_term_le` and the Gaussian cutoff steps in `src/Lib/Analytic/Primes.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
-/

public section

open Complex

namespace TauCeti.LSeries

/-- The displacement of the logarithmic cutoff induced by the Gaussian on the circle
`‖X * z‖ = 1`. -/
noncomputable def gaussianShift (X : ℝ) (z : ℂ) : ℝ :=
  X ^ 2 / 2 * (1 + X * z.re)

/-- Defining formula for `gaussianShift`. -/
theorem gaussianShift_def (X : ℝ) (z : ℂ) :
    gaussianShift X z = X ^ 2 / 2 * (1 + X * z.re) :=
  (rfl)

/-- The displacement stays within the window of width `X²` on the scaled unit disc. -/
theorem gaussianShift_mem_Icc {X : ℝ} {z : ℂ} (hz : ‖(X : ℂ) * z‖ ≤ 1) :
    gaussianShift X z ∈ Set.Icc 0 (X ^ 2) := by
  have hre : |X * z.re| ≤ 1 := by
    simpa using (((X : ℂ) * z).abs_re_le_norm.trans hz)
  obtain ⟨hl, hu⟩ := abs_le.mp hre
  exact ⟨mul_nonneg (by positivity) (by linarith), by rw [gaussianShift_def]; nlinarith⟩

/-- When `X² ≤ U`, the Gaussian factor at the reference point `1 + 1/U` is at most one
on the scaled unit disc. -/
theorem exp_gaussian_reference_le_one {X U : ℝ} {z : ℂ}
    (hz : ‖(X : ℂ) * z‖ ≤ 1) (hU : X ^ 2 ≤ U) :
    Real.exp ((U + gaussianShift X z) * U⁻¹ - 2) ≤ 1 := by
  obtain rfl | hUpos := ((sq_nonneg X).trans hU).eq_or_lt
  · norm_num [Real.exp_le_one_iff]
  rw [Real.exp_le_one_iff, ← div_eq_mul_inv, sub_nonpos, div_le_iff₀ hUpos]
  linarith [(gaussianShift_mem_Icc hz).2]

/-- On the scaled unit circle the norm of the Gaussian is its exponential at the shifted cutoff. -/
theorem norm_exp_gaussian_eq {X : ℝ} {z : ℂ} (hz : ‖(X : ℂ) * z‖ = 1) (U : ℝ) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2)‖ =
      Real.exp ((U + gaussianShift X z) * z.re - 2) := by
  rw [norm_exp]
  congr 1
  -- `‖X * z‖ = 1` says `X² (z.re² + z.im²) = 1`.
  have hnorm : X ^ 2 * (z.re ^ 2 + z.im ^ 2) = 1 := by
    have h := Complex.normSq_eq_norm_sq ((X : ℂ) * z)
    rw [hz, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply] at h
    linear_combination h
  -- Write the coefficient `X / 4` as a real number, so that the real part splits termwise.
  have h4 : (X : ℂ) / 4 * (1 + X * z) ^ 2 = ((X / 4 : ℝ) : ℂ) * ((1 + X * z) * (1 + X * z)) := by
    push_cast
    ring
  rw [h4, sub_re, add_re, re_ofReal_mul, re_ofReal_mul, mul_re, add_re, add_im, one_re, one_im,
    re_ofReal_mul, im_ofReal_mul, re_ofNat, gaussianShift_def]
  linear_combination -(X / 4) * hnorm

/-- Compare a Gaussian-weighted term on the scaled unit circle with its absolute value at
`1 + v`. Its log index must be below the shifted cutoff if `z.re ≤ v` and above if `v ≤ z.re`;
there is no restriction on the index if the real parts agree. -/
theorem norm_gaussian_mul_term_le (a : ℕ → ℂ) (n : ℕ) {X U v : ℝ} {z : ℂ}
    (hz : ‖(X : ℂ) * z‖ = 1)
    (hcut : (Real.log n - (U + gaussianShift X z)) * (v - z.re) ≤ 0) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) *
      _root_.LSeries.term a (1 + z) n‖ ≤
      Real.exp ((U + gaussianShift X z) * v - 2) * ‖_root_.LSeries.term a (1 + (v : ℂ)) n‖ := by
  let C := U + gaussianShift X z
  have hb : ‖_root_.LSeries.term a (1 + z) n‖ ≤
      Real.exp (C * (v - z.re)) * ‖_root_.LSeries.term a (1 + (v : ℂ)) n‖ := by
    apply norm_term_le_exp_mul
    simp only [add_re, one_re, ofReal_re, add_sub_add_left_eq_sub]
    dsimp only [C]
    linarith only [hcut]
  rw [norm_mul, norm_exp_gaussian_eq hz]
  refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- A restricted Dirichlet series with absolute sum `B` at `1 + v` converges at `1 + z` and
has a Gaussian majorant if the shifted cutoff separates the log indices according to
which way the real part moves. -/
theorem exists_hasSum_term_gaussian_bound (a : ℕ → ℂ) (S : Set ℕ) {X U v B : ℝ} {z : ℂ}
    (hz : ‖(X : ℂ) * z‖ = 1)
    (hcut : ∀ n ∈ S, (Real.log n - (U + gaussianShift X z)) * (v - z.re) ≤ 0)
    (hB : HasSum (fun n : S ↦ ‖_root_.LSeries.term a (1 + (v : ℂ)) n‖) B) :
    ∃ L, HasSum (fun n : S ↦ _root_.LSeries.term a (1 + z) n) L ∧
      ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) * L‖ ≤
        Real.exp ((U + gaussianShift X z) * v - 2) * B := by
  let G := Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2)
  have hG : G ≠ 0 := Complex.exp_ne_zero _
  have hb (n : S) := norm_gaussian_mul_term_le a n hz (hcut n n.prop)
  have hmajor := hB.mul_left (Real.exp ((U + gaussianShift X z) * v - 2))
  have hsum := hmajor.summable.of_norm_bounded hb
  have h := hsum.hasSum
  rw [tsum_mul_left] at h
  exact ⟨_, (hasSum_mul_left_iff hG).mp h, h.norm_le_of_bounded hmajor hb⟩

/-- If the restricted series converges absolutely at `1 + 1/U` with absolute sum `B`, then
`B` bounds the Gaussian-weighted sum on the scaled unit circle, provided `X² ≤ U` and the
shifted cutoff condition holds. -/
theorem norm_gaussian_mul_tsum_term_le (a : ℕ → ℂ) (S : Set ℕ) {X U B : ℝ} {z : ℂ}
    (hz : ‖(X : ℂ) * z‖ = 1) (hU : X ^ 2 ≤ U)
    (hcut : ∀ n ∈ S, (Real.log n - (U + gaussianShift X z)) * (U⁻¹ - z.re) ≤ 0)
    (hB : HasSum (fun n : S ↦ ‖_root_.LSeries.term a (1 + (U⁻¹ : ℝ)) n‖) B) :
    ‖Complex.exp ((U : ℂ) * z + (X : ℂ) / 4 * (1 + X * z) ^ 2 - 2) *
        ∑' n : S, _root_.LSeries.term a (1 + z) n‖ ≤ B := by
  obtain ⟨L, hL, hle⟩ := exists_hasSum_term_gaussian_bound a S hz hcut hB
  have hB₀ : 0 ≤ B := by rw [← hB.tsum_eq]; exact tsum_nonneg fun _ ↦ norm_nonneg _
  rw [hL.tsum_eq]
  exact hle.trans (mul_le_of_le_one_left hB₀ (exp_gaussian_reference_le_one hz.le hU))

end TauCeti.LSeries
