/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator

/-!
# Clipped Mangoldt sums twisted by Jacobi symbols

The weight `Λ(n) min(1, x/n)` changes slope at `x = n`. On a finite set of indices, the
increment of the twisted sum is therefore the interval integral of a step function supported
termwise where `x < n`. For positive `x`, multiplying the step function by `x` recovers the
original sum with its coefficients masked by `x < n`. This lets a pointwise mean-square estimate
uniform in the coefficients also control the energy of the step function in a window.

The use of the clipped sum and its slope in quadratic twist selection is from L. Alpöge's Lean
formalization of the Riemann hypothesis for Dirichlet L-functions
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open MeasureTheory Set
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- The Jacobi-twisted Mangoldt sum on `S` with weight `Λ(n) min(1, x/n)` and coefficients `κ`. -/
noncomputable def clippedJacobiSum (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ S, ((Λ n * min 1 (x / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ)

/-- The finite sum defining `clippedJacobiSum`. -/
theorem clippedJacobiSum_def (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (x : ℝ) :
    clippedJacobiSum S q κ x =
      ∑ n ∈ S, ((Λ n * min 1 (x / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ) :=
  (rfl)

/-- The slope step function for the clipped Jacobi sum: it retains the weights `Λ(n)/n`
on indices strictly above `x`. -/
noncomputable def clippedJacobiSlope (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) : ℝ → ℂ :=
  ∑ n ∈ S, (Iio (n : ℝ)).indicator
    (fun _ ↦ ((Λ n / n : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ))

/-- The slope step function is the weighted tail of the finite Jacobi sum. -/
theorem clippedJacobiSlope_def (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (x : ℝ) :
    clippedJacobiSlope S q κ x =
      ∑ n ∈ S, (Iio (n : ℝ)).indicator
        (fun _ ↦ ((Λ n / n : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ)) x := by
  rw [clippedJacobiSlope, Finset.sum_apply]

/-- The slope of a finite clipped Jacobi sum is interval integrable, for any two endpoints. -/
theorem intervalIntegrable_clippedJacobiSlope (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (a b : ℝ) :
    IntervalIntegrable (clippedJacobiSlope S q κ) volume a b := by
  have h (n : ℕ) : IntervalIntegrable ((Iio (n : ℝ)).indicator
      (fun _ ↦ ((Λ n / n : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ))) volume a b :=
    intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Iio)
  rw [clippedJacobiSlope]
  exact IntervalIntegrable.sum S fun n _ ↦ h n

/-- A clipped Jacobi sum is the primitive of its slope step function up to an additive
constant. The formula holds across all knots and for either orientation of the interval. -/
theorem clippedJacobiSum_sub_eq_integral (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (a b : ℝ) :
    clippedJacobiSum S q κ b - clippedJacobiSum S q κ a =
      ∫ x in a..b, clippedJacobiSlope S q κ x := by
  simp_rw [clippedJacobiSlope_def, clippedJacobiSum_def]
  rw [intervalIntegral.integral_finsetSum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [TauCeti.intervalIntegral.integral_indicator_Iio_const]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hclip (x : ℝ) : min 1 (x / n) = min x n / n := by
      conv_lhs => rw [← div_self (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
      rw [min_div_div_right (Nat.cast_nonneg n), min_comm]
    simp only [hclip, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div]
    ring
  · exact fun n _ ↦ intervalIntegrable_iff.mpr
      ((intervalIntegrable_iff.mp intervalIntegrable_const).indicator measurableSet_Iio)

/-- Multiplying the slope by the scale `x` gives the clipped sum with coefficients set to zero
at indices `n ≤ x`. This is the masking identity used to estimate the slope's second moment. -/
theorem smul_clippedJacobiSlope_eq (S : Finset ℕ) (q : ℕ) (κ : ℕ → ℂ) (x : ℝ) :
    x • clippedJacobiSlope S q κ x =
      clippedJacobiSum S q (fun n ↦ if x < (n : ℝ) then κ n else 0) x := by
  classical
  rw [clippedJacobiSlope_def, clippedJacobiSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hx : x < (n : ℝ)
  · rw [ite_eq_left hx, indicator_of_mem (mem_Iio.mpr hx) _]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [min_eq_right ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr hx.le)]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
    ring
  · rw [ite_eq_right hx, indicator_of_notMem (fun h ↦ hx (mem_Iio.mp h)) _]
    simp

/-- A second-moment bound uniform over coefficients of norm at most one also controls the
second moment of the slope at the same nonzero scale. -/
theorem sum_norm_clippedJacobiSlope_sq_le {P S : Finset ℕ} {x B : ℝ} (hx : x ≠ 0)
    (h : ∀ κ : ℕ → ℂ, (∀ n ∈ S, ‖κ n‖ ≤ 1) →
      ∑ q ∈ P, ‖clippedJacobiSum S q κ x‖ ^ 2 ≤ B)
    {κ : ℕ → ℂ} (hκ : ∀ n ∈ S, ‖κ n‖ ≤ 1) :
    ∑ q ∈ P, ‖clippedJacobiSlope S q κ x‖ ^ 2 ≤ B / x ^ 2 := by
  classical
  have hmasked := h (fun n ↦ if x < (n : ℝ) then κ n else 0) fun n hn ↦ by
    by_cases hn' : x < (n : ℝ) <;> simp [hn', hκ n hn]
  rw [le_div_iff₀ (sq_pos_of_ne_zero hx), mul_comm, Finset.mul_sum]
  simpa only [← smul_clippedJacobiSlope_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    using hmasked

end TauCeti
