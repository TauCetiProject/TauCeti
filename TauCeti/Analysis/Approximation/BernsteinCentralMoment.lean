/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.Polynomial.Bernstein.Basic
-- Proof-only: `linear_combination`, continuity of polynomials and compactness of `[0, 1]`.
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Central moments of the Bernstein basis

The central moments of the Bernstein basis `bₙ,ₖ = bernsteinPolynomial R n k` are the polynomials
`Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ`. On `[0, 1]`, `Tₙ,ₛ(x)` is the `s`-th central moment of a
binomial distribution with parameters `n` and `x`. They satisfy `Tₙ,₀ = 1`, `Tₙ,₁ = 0` and the
recurrence `Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`, which follows from
`X (1 - X) b'ₙ,ₖ = (k - n X) bₙ,ₖ`. By induction on `s`, `Tₙ,ₛ` is a polynomial in `n` of degree
at most `⌊s/2⌋` whose coefficients are polynomials in `X` that do not depend on `n`; hence
`|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` for all `n` and all `x ∈ [0, 1]`.

## Main definitions

* `TauCeti.bernsteinCentralMoment R n s`: the polynomial `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ`.

## Main statements

* `TauCeti.bernsteinCentralMoment_add_two`: `Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`.
* `TauCeti.bernsteinCentralMoment_two`: `Tₙ,₂ = n X (1 - X)`.
* `TauCeti.exists_bernsteinCentralMoment_eq_sum`: `Tₙ,ₛ = ∑_{j ≤ ⌊s/2⌋} nʲ Pₛ,ⱼ` with polynomials
  `Pₛ,ⱼ` independent of `n`.
* `TauCeti.exists_abs_eval_bernsteinCentralMoment_le`: `|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` on `[0, 1]`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 10, §1, Theorem 1.1, pp. 303-304, (1.5), p. 304, and (2.1), p. 305.
-/

public section

noncomputable section

open Polynomial Finset

namespace TauCeti

variable (R : Type*) [CommRing R]

/-- The central moments `Tₙ,ₛ = ∑_{k ≤ n} (k - n X)ˢ bₙ,ₖ` of the Bernstein basis
`bₙ,ₖ = bernsteinPolynomial R n k`. -/
def bernsteinCentralMoment (n s : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), (C (k : R) - C (n : R) * X) ^ s * bernsteinPolynomial R n k

theorem bernsteinCentralMoment_def (n s : ℕ) :
    bernsteinCentralMoment R n s =
      ∑ k ∈ range (n + 1), (C (k : R) - C (n : R) * X) ^ s * bernsteinPolynomial R n k := (rfl)

/-- `Tₙ,₀ = 1`: the Bernstein basis is a partition of unity. -/
@[simp]
theorem bernsteinCentralMoment_zero_right (n : ℕ) : bernsteinCentralMoment R n 0 = 1 := by
  simp only [bernsteinCentralMoment_def, pow_zero, one_mul, bernsteinPolynomial.sum]

/-- `Tₙ,₁ = 0`: the Bernstein basis has mean `n X`. -/
@[simp]
theorem bernsteinCentralMoment_one_right (n : ℕ) : bernsteinCentralMoment R n 1 = 0 := by
  simp only [bernsteinCentralMoment_def, pow_one, sub_mul, sum_sub_distrib, ← mul_sum,
    bernsteinPolynomial.sum, mul_one, map_natCast, ← nsmul_eq_mul, bernsteinPolynomial.sum_smul,
    sub_self]

/-- `T₀,ₛ = 0ˢ`. -/
@[simp]
theorem bernsteinCentralMoment_zero_left (s : ℕ) : bernsteinCentralMoment R 0 s = 0 ^ s := by
  simp [bernsteinCentralMoment_def, bernsteinPolynomial]

/-- **The recurrence of the central moments**:
`Tₙ,ₛ₊₂ = X (1 - X) (T'ₙ,ₛ₊₁ + n (s + 1) Tₙ,ₛ)`. -/
theorem bernsteinCentralMoment_add_two (n s : ℕ) :
    bernsteinCentralMoment R n (s + 2) = X * (1 - X) *
      (derivative (bernsteinCentralMoment R n (s + 1)) +
        C ((n : R) * (s + 1)) * bernsteinCentralMoment R n s) := by
  simp only [bernsteinCentralMoment_def, derivative_sum, mul_sum, ← sum_add_distrib, mul_add]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := bernsteinPolynomial.X_mul_one_sub_X_mul_derivative R n k
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_natCast, derivative_X,
    zero_sub, zero_mul, zero_add, mul_one, map_mul, map_add, map_natCast, map_one, Nat.cast_add,
    Nat.cast_one, Nat.add_sub_cancel] at h ⊢
  linear_combination (-((k : R[X]) - (n : R[X]) * X) ^ (s + 1)) * h

/-- `Tₙ,₂ = n X (1 - X)`: the variance of the Bernstein basis. -/
theorem bernsteinCentralMoment_two (n : ℕ) :
    bernsteinCentralMoment R n 2 = C (n : R) * X * (1 - X) := by
  rw [bernsteinCentralMoment_add_two R n 0, bernsteinCentralMoment_one_right,
    bernsteinCentralMoment_zero_right, Polynomial.derivative_zero, zero_add, Nat.cast_zero,
    zero_add, mul_one, mul_one]
  ring

/-- `Tₙ,ₛ` is a polynomial in `n` of degree at most `⌊s/2⌋` whose coefficients `Pₛ,ⱼ` are
polynomials in `X` that do not depend on `n`: `Tₙ,ₛ = ∑_{j ≤ ⌊s/2⌋} nʲ Pₛ,ⱼ`, with `Pₛ,ⱼ = 0` for
`j > ⌊s/2⌋`. -/
theorem exists_bernsteinCentralMoment_eq_sum (s : ℕ) :
    ∃ P : ℕ → R[X], (∀ j, s / 2 < j → P j = 0) ∧
      ∀ n : ℕ, bernsteinCentralMoment R n s = ∑ j ∈ range (s / 2 + 1), C ((n : R) ^ j) * P j := by
  induction s using Nat.twoStepInduction with
  | zero =>
    exact ⟨fun j ↦ if j = 0 then 1 else 0, fun j hj ↦ ite_eq_right (by omega), fun n ↦ by simp⟩
  | one => exact ⟨0, fun _ _ ↦ rfl, fun n ↦ by simp⟩
  | more s ih₀ ih₁ =>
    obtain ⟨P₀, hP₀, hT₀⟩ := ih₀
    obtain ⟨P₁, hP₁, hT₁⟩ := ih₁
    refine ⟨fun j ↦ X * (1 - X) * (derivative (P₁ j) +
      C ((s : R) + 1) * if j = 0 then 0 else P₀ (j - 1)), fun j hj ↦ ?_, fun n ↦ ?_⟩
    · beta_reduce
      rw [hP₁ j (by omega), ite_eq_right (by omega), hP₀ (j - 1) (by omega),
        Polynomial.derivative_zero, mul_zero, add_zero, mul_zero]
    -- The `P₁`-part: extend the range of the sum by the vanishing terms.
    have h₁ : ∑ j ∈ range (s / 2 + 2), C ((n : R) ^ j) * derivative (P₁ j) =
        derivative (bernsteinCentralMoment R n (s + 1)) := by
      rw [hT₁ n, derivative_sum]
      refine (sum_subset (range_subset_range.2 (by omega)) fun j hj hj' ↦ ?_).symm.trans
        (sum_congr rfl fun j _ ↦ (derivative_C_mul _ _).symm)
      rw [mem_range] at hj hj'
      rw [hP₁ j (by omega), Polynomial.derivative_zero, mul_zero]
    -- The `P₀`-part: shift the index by one.
    have h₀ : ∑ j ∈ range (s / 2 + 2),
        C ((n : R) ^ j) * (C ((s : R) + 1) * if j = 0 then 0 else P₀ (j - 1)) =
          C ((n : R) * (s + 1)) * bernsteinCentralMoment R n s := by
      rw [sum_range_succ', ite_eq_left rfl, mul_zero, mul_zero, add_zero, hT₀ n, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel, pow_succ, map_mul, map_mul]
      ring
    rw [bernsteinCentralMoment_add_two, show (s + 2) / 2 + 1 = s / 2 + 2 by omega, ← h₁, ← h₀,
      ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring

/-- **The growth of the central moments.** For each `s` there is `Aₛ` with
`|Tₙ,ₛ(x)| ≤ Aₛ n^⌊s/2⌋` for all `n` and all `x ∈ [0, 1]`. -/
theorem exists_abs_eval_bernsteinCentralMoment_le (s : ℕ) :
    ∃ A : ℝ, ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(bernsteinCentralMoment ℝ n s).eval x| ≤ A * (n : ℝ) ^ (s / 2) := by
  obtain ⟨P, -, hT⟩ := exists_bernsteinCentralMoment_eq_sum ℝ s
  choose M hM using fun j ↦
    isCompact_Icc.exists_bound_of_continuousOn (P j).continuous.continuousOn (f := fun x ↦
      (P j).eval x) (s := Set.Icc (0 : ℝ) 1)
  refine ⟨1 + ∑ j ∈ range (s / 2 + 1), |M j|, fun n x hx ↦ ?_⟩
  have hA : 0 ≤ ∑ j ∈ range (s / 2 + 1), |M j| := sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases n.eq_zero_or_pos with rfl | hn
  · rcases s.eq_zero_or_pos with rfl | hs
    · rw [bernsteinCentralMoment_zero_right, eval_one, abs_one, Nat.zero_div, pow_zero, mul_one]
      linarith
    · rw [bernsteinCentralMoment_zero_left, zero_pow hs.ne', eval_zero, abs_zero]
      exact mul_nonneg (by linarith) (pow_nonneg (Nat.cast_nonneg 0) _)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  rw [hT n, eval_finsetSum]
  calc |∑ j ∈ range (s / 2 + 1), ((C ((n : ℝ) ^ j)) * P j).eval x|
      ≤ ∑ j ∈ range (s / 2 + 1), (n : ℝ) ^ (s / 2) * |M j| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
        rw [eval_mul, eval_C, abs_mul, abs_pow, Nat.abs_cast]
        exact mul_le_mul (pow_le_pow_right₀ hn1 (Nat.lt_succ_iff.1 (mem_range.1 hj)))
          ((Real.norm_eq_abs _ ▸ hM j x hx).trans (le_abs_self _)) (abs_nonneg _)
          (by positivity)
    _ ≤ (1 + ∑ j ∈ range (s / 2 + 1), |M j|) * (n : ℝ) ^ (s / 2) := by
        rw [← mul_sum, mul_comm]
        gcongr
        linarith

end TauCeti
