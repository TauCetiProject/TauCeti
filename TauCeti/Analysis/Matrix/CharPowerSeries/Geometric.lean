/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CharPowerSeries.Diagonal
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Fredholm coefficients of a geometric diagonal

For the diagonal with entries `q ^ i` starting at `1`, removing the first entry rescales
the variable of the Fredholm series by `q`. This gives Euler's expansion of the infinite
q-Pochhammer product directly in the ring of power series. In contrast with the leading
principal minor, the full coefficient includes the factor `1 / (q; q)ₙ`.

* `Matrix.charCoeff_diagonal_pow_mul_qPochhammer` gives the identity without division
  over a complete ultrametric ring whenever the powers of `q` tend to zero.
* `Matrix.charCoeff_diagonal_pow` gives the quotient over a field.
-/

public section

open Filter Topology PowerSeries TauCeti

namespace Matrix

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

/-- The Fredholm series of a geometric diagonal satisfies `H(T) = (1 - T) H(qT)`. -/
theorem charPowerSeries_diagonal_pow {q : R}
    (hq : Tendsto (q ^ ·) atTop (𝓝 0)) :
    (diagonal (q ^ ·)).charPowerSeries =
      (1 - X) * rescale q (diagonal (q ^ ·)).charPowerSeries := by
  have ht : (fun i : ℕ ↦ q ^ (i + 1)) = q • (q ^ ·) := funext fun i ↦ pow_succ' q i
  nth_rw 1 [charPowerSeries_diagonal_succ hq]
  rw [pow_zero, map_one, one_mul, ht, diagonal_smul]
  rw [← Nat.cofinite_eq_atTop] at hq
  rw [charPowerSeries_smul q (summable_principalMinor (norm_diagonal_apply_le _)
    (tendsto_norm_zero.comp hq))]

/-- Successive principal-minor sums of a geometric diagonal obey Euler's recurrence. -/
theorem charCoeff_diagonal_pow_succ {q : R}
    (hq : Tendsto (q ^ ·) atTop (𝓝 0)) (n : ℕ) :
    (diagonal (q ^ ·)).charCoeff (n + 1) * (1 - q ^ (n + 1)) =
      -(q ^ n * (diagonal (q ^ ·)).charCoeff n) := by
  have h := congrArg (coeff (n + 1)) (charPowerSeries_diagonal_pow hq)
  rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at h
  simp only [coeff_rescale, coeff_charPowerSeries] at h
  linear_combination h

/-- Euler's coefficient formula for a geometric diagonal, with the denominator cleared. -/
theorem charCoeff_diagonal_pow_mul_qPochhammer {q : R}
    (hq : Tendsto (q ^ ·) atTop (𝓝 0)) (n : ℕ) :
    (diagonal (q ^ ·)).charCoeff n * qPochhammer q q n = (-1) ^ n * q ^ n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, ← pow_succ', mul_left_comm, charCoeff_diagonal_pow_succ hq]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    linear_combination -q ^ n * ih

/-- The exact Fredholm coefficient of the diagonal `1, q, q², …` over an ultrametric field. -/
theorem charCoeff_diagonal_pow {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) (n : ℕ) :
    (diagonal (q ^ ·)).charCoeff n = (-1) ^ n * q ^ n.choose 2 / qPochhammer q q n :=
  (eq_div_iff (qPochhammer_ne_zero_of_norm_lt_one hq hq.le n)).2
    (charCoeff_diagonal_pow_mul_qPochhammer (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) n)

/-- The denominator of Euler's formula does not change the norm of the leading minor. -/
theorem norm_charCoeff_diagonal_pow {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {q : K} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(diagonal (q ^ ·)).charCoeff n‖ = ‖q‖ ^ n.choose 2 := by
  have hD : ‖qPochhammer q q n‖ = 1 := by
    rw [qPochhammer_self, norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ norm_one_sub_of_norm_lt_one
      (norm_pow_lt_one hq i.succ_ne_zero)
  rw [charCoeff_diagonal_pow hq, norm_div, hD, div_one, norm_mul]
  simp [norm_pow]

end Matrix
