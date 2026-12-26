/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The quotient `(1 - exp (-a)) / a`

This basic file packages the power series representing `(1 - exp (-a)) / a` without requiring `a`
to be invertible. In a complete normed algebra over a normed characteristic-zero field the series is
summable at every point. It is the analytic factor in the differential of a Lie-group exponential
map.

## Main results

* `oneSubExpNegDivSelf`: the series `∑ n, (n + 1)!⁻¹ • (-a)ⁿ`.
* `summable_norm_oneSubExpNegDivSelf`, `summable_oneSubExpNegDivSelf`: the series is absolutely
  summable, hence summable in a complete normed algebra.
* `commute_oneSubExpNegDivSelf`: the series commutes with its argument.
* `mul_oneSubExpNegDivSelf`: multiplying the series by `a` gives `1 - exp (-a)`.
* `oneSubExpNegDivSelf_mul`: the corresponding right-multiplication identity.
* `exp_mul_oneSubExpNegDivSelf`: the reflection formula `exp a * φ a = φ (-a)` for
  `φ a = (1 - exp (-a)) / a`, which does not need `a` to be invertible.
* `map_oneSubExpNegDivSelf`: continuous ring homomorphisms preserve the series.
* `norm_oneSubExpNegDivSelf_sub_one_le`: over `ℝ` or `ℂ`, the series differs from `1` by at most
  `exp ‖a‖ - 1`.
* `isUnit_oneSubExpNegDivSelf`: consequently it is a unit when `‖a‖ < log 2`.
* `Real.tsum_pow_div_factorial_succ`: over `ℝ`, `∑ yⁿ / (n + 1)! = (exp y - 1) / y` for `y ≠ 0`.

## References

* Mathlib's `exp_mem_spectrum_exp`, whose proof supplies the shifted-exponential series argument
  adapted here.
-/

public section

open NormedSpace

noncomputable section

section Topological

variable {𝕂 A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
  [IsTopologicalRing A]

variable (𝕂) in
/-- The value of `(1 - exp (-a)) / a` with its removable singularity filled in, defined by a power
series. The series is summable everywhere in the complete normed-algebra setting below. -/
def oneSubExpNegDivSelf (a : A) : A :=
  FormalMultilinearSeries.ofScalarsSum (E := A) (fun n ↦ ((n + 1).factorial⁻¹ : 𝕂)) (-a)

/-- The defining series for `oneSubExpNegDivSelf`. -/
theorem oneSubExpNegDivSelf_eq_tsum (a : A) :
    oneSubExpNegDivSelf 𝕂 a = ∑' n : ℕ, ((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n :=
  FormalMultilinearSeries.ofScalars_sum_eq _ _

/-- The quotient with its removable singularity filled in takes the value `1` at zero. -/
@[simp]
theorem oneSubExpNegDivSelf_zero : oneSubExpNegDivSelf 𝕂 (0 : A) = 1 := by
  simp [oneSubExpNegDivSelf]

variable [T2Space A]

/-- The filled-in quotient commutes with its argument. -/
theorem commute_oneSubExpNegDivSelf (a : A) : Commute a (oneSubExpNegDivSelf 𝕂 a) := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  exact Commute.tsum_right _ fun n ↦ ((Commute.refl a).neg_right.pow_right n).smul_right _

end Topological

section Normed

variable {𝕂 A : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
  [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- The series defining `oneSubExpNegDivSelf` is absolutely summable. -/
theorem summable_norm_oneSubExpNegDivSelf (a : A) :
    Summable fun n : ℕ ↦ ‖((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n‖ := by
  -- Each term is `(n + 1)⁻¹` times an exponential-series term, and `‖(n + 1)⁻¹‖ < 1` eventually.
  have h : ∀ᶠ n : ℕ in Filter.atTop, ‖((n + 1 : ℕ) : 𝕂)⁻¹‖ < 1 := by
    refine Filter.Tendsto.eventually_lt_const zero_lt_one ?_
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp
      (Filter.tendsto_add_atTop_nat 1)).norm
  refine .of_norm_bounded_eventually (norm_expSeries_summable' (𝕂 := 𝕂) (-a)) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ h] with n hn
  rw [norm_norm, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hn.le

/-- The series defining `oneSubExpNegDivSelf` is summable in a complete normed algebra. -/
theorem summable_oneSubExpNegDivSelf (a : A) :
    Summable fun n : ℕ ↦ ((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n :=
  (summable_norm_oneSubExpNegDivSelf a).of_norm

/-- Multiplying the filled-in quotient on the left by its argument recovers its numerator. -/
@[simp]
theorem mul_oneSubExpNegDivSelf (a : A) :
    a * oneSubExpNegDivSelf 𝕂 a = 1 - exp (-a) := by
  -- Split off the constant term of the exponential series; the tail is `-a` times the quotient.
  rw [← (exp_series_hasSum_exp' (𝕂 := 𝕂) (-a)).tsum_eq,
    (expSeries_summable' (𝕂 := 𝕂) (-a)).tsum_eq_zero_add, oneSubExpNegDivSelf_eq_tsum,
    ← (summable_oneSubExpNegDivSelf a).tsum_mul_left]
  simp [← tsum_neg, pow_succ']

/-- Multiplying the filled-in quotient on the right by its argument recovers its numerator. -/
@[simp]
theorem oneSubExpNegDivSelf_mul (a : A) :
    oneSubExpNegDivSelf 𝕂 a * a = 1 - exp (-a) := by
  rw [← (commute_oneSubExpNegDivSelf a).eq, mul_oneSubExpNegDivSelf]

/-- The coefficients of the Cauchy product of the exponential series with the series
`∑ (n + 1)!⁻¹ (-x)ⁿ`: `∑_{i + j = n} (i!)⁻¹ ((j + 1)!)⁻¹ (-1)ʲ = ((n + 1)!)⁻¹`. -/
private theorem sum_antidiagonal_inv_factorial_mul_inv_factorial_succ_mul_neg_one_pow
    {𝕂 : Type*} [DivisionRing 𝕂] [CharZero 𝕂] (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      (p.1.factorial : 𝕂)⁻¹ * (((p.2 + 1).factorial : 𝕂)⁻¹ * (-1) ^ p.2) =
        ((n + 1).factorial : 𝕂)⁻¹ := by
  -- All terms are rational, so it suffices to prove the identity in `ℚ`.
  suffices hℚ : ∑ p ∈ Finset.antidiagonal n,
      (p.1.factorial : ℚ)⁻¹ * (((p.2 + 1).factorial : ℚ)⁻¹ * (-1) ^ p.2) =
        ((n + 1).factorial : ℚ)⁻¹ by
    simpa using congrArg (Rat.cast : ℚ → 𝕂) hℚ
  -- Multiplied by `(n + 1)!`, the term of index `(n - k, k)` is
  -- `-(-1)^(k + 1) (n + 1).choose (k + 1)`, and the alternating sum of these binomial coefficients
  -- is `1`, since the full alternating sum of binomial coefficients vanishes.
  have h := congrArg (Int.cast : ℤ → ℚ) (Int.alternating_sum_range_choose_of_ne n.succ_ne_zero)
  rw [Finset.sum_range_succ'] at h
  push_cast at h
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n - k).factorial : ℚ)⁻¹ * (((k + 1).factorial : ℚ)⁻¹ * (-1) ^ k) =
        -(((n + 1).factorial : ℚ)⁻¹ * ((-1) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ))) := by
    intro k hk
    have hk' : k + 1 ≤ n + 1 := Nat.add_le_add_right (Finset.mem_range_succ_iff.1 hk) 1
    rw [Nat.cast_choose ℚ hk', Nat.add_sub_add_right]
    field_simp
    ring
  rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, eq_neg_of_add_eq_zero_left h]
  simp

/-- **Reflection formula.** For `φ a = (1 - exp (-a)) / a`, with the singularity at `a = 0` removed,
`exp a * φ a = φ (-a)`. -/
theorem exp_mul_oneSubExpNegDivSelf (a : A) :
    exp a * oneSubExpNegDivSelf 𝕂 a = oneSubExpNegDivSelf 𝕂 (-a) := by
  -- Expand both sides as series in `a`; the Cauchy product has the coefficients of
  -- `sum_antidiagonal_inv_factorial_mul_inv_factorial_succ_mul_neg_one_pow`.
  rw [← (exp_series_hasSum_exp' (𝕂 := 𝕂) a).tsum_eq, oneSubExpNegDivSelf_eq_tsum,
    oneSubExpNegDivSelf_eq_tsum, neg_neg, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (norm_expSeries_summable' (𝕂 := 𝕂) a) (summable_norm_oneSubExpNegDivSelf a)]
  refine tsum_congr fun n ↦ ?_
  rw [← sum_antidiagonal_inv_factorial_mul_inv_factorial_succ_mul_neg_one_pow,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hneg : (-a) ^ p.2 = (-1 : 𝕂) ^ p.2 • a ^ p.2 := by rw [← smul_pow, neg_one_smul]
  rw [hneg, smul_smul, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]

/-- At an invertible argument, the filled-in quotient is left division by that argument. -/
theorem oneSubExpNegDivSelf_eq_invOf_mul (a : A) [Invertible a] :
    oneSubExpNegDivSelf 𝕂 a = ⅟ a * (1 - exp (-a)) := by
  rw [← mul_oneSubExpNegDivSelf (𝕂 := 𝕂), ← mul_assoc, invOf_mul_self, one_mul]

/-- At an invertible argument, the filled-in quotient is right division by that argument. -/
theorem oneSubExpNegDivSelf_eq_mul_invOf (a : A) [Invertible a] :
    oneSubExpNegDivSelf 𝕂 a = (1 - exp (-a)) * ⅟ a := by
  rw [← oneSubExpNegDivSelf_mul (𝕂 := 𝕂), mul_assoc, mul_invOf_self, mul_one]

end Normed

section Map

variable {𝕂 A B : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
  [ContinuousSMul ℚ 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Ring B] [Algebra 𝕂 B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]

/-- Any continuous ring homomorphism commutes with `oneSubExpNegDivSelf`. -/
theorem map_oneSubExpNegDivSelf {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (f : F) (hf : Continuous f) (a : A) :
    f (oneSubExpNegDivSelf 𝕂 a) = oneSubExpNegDivSelf 𝕂 (f a) := by
  rw [oneSubExpNegDivSelf_eq_tsum, oneSubExpNegDivSelf_eq_tsum,
    (summable_oneSubExpNegDivSelf a).map_tsum f hf]
  simp only [map_inv_natCast_smul f 𝕂 𝕂, map_pow, map_neg]

end Map

section Bound

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

/-- The filled-in quotient differs from `1` by at most `exp ‖a‖ - 1`: its series is `1` plus terms
dominated by those of `exp ‖a‖ - 1`. -/
theorem norm_oneSubExpNegDivSelf_sub_one_le (a : A) :
    ‖oneSubExpNegDivSelf 𝕂 a - 1‖ ≤ Real.exp ‖a‖ - 1 := by
  rw [oneSubExpNegDivSelf_eq_tsum, (summable_oneSubExpNegDivSelf a).tsum_eq_zero_add]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul,
    add_sub_cancel_left]
  -- The real exponential series without its constant term sums to `exp ‖a‖ - 1`.
  have hexp : HasSum (fun n : ℕ ↦ ‖a‖ ^ (n + 1) / (n + 1).factorial) (Real.exp ‖a‖ - 1) := by
    simpa [div_eq_inv_mul, Real.exp_eq_exp_ℝ] using hasSum_exp_sub_one ℝ ‖a‖
  refine tsum_of_norm_bounded hexp fun n ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul ?_ ((norm_pow_le' _ n.succ_pos).trans_eq (by rw [norm_neg]))
    (norm_nonneg _) (by positivity)
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))

/-- For `‖a‖ < log 2` the filled-in quotient is a unit, since it then lies within distance `1`
of `1`. -/
theorem isUnit_oneSubExpNegDivSelf {a : A} (ha : ‖a‖ < Real.log 2) :
    IsUnit (oneSubExpNegDivSelf 𝕂 a) := by
  have h : ‖1 - oneSubExpNegDivSelf 𝕂 a‖ < 1 := by
    rw [norm_sub_rev]
    refine (norm_oneSubExpNegDivSelf_sub_one_le a).trans_lt ?_
    have := Real.exp_lt_exp.2 ha
    rw [Real.exp_log two_pos] at this
    linarith
  exact sub_sub_self 1 (oneSubExpNegDivSelf 𝕂 a) ▸ (Units.oneSub _ h).isUnit

end Bound

section Real

/-- Over `ℝ`, the series `∑_{n ≥ 0} yⁿ / (n + 1)!` of `oneSubExpNegDivSelf` at `-y` sums to
`(exp y - 1) / y` for `y ≠ 0`. -/
theorem Real.tsum_pow_div_factorial_succ {y : ℝ} (hy : y ≠ 0) :
    ∑' n : ℕ, y ^ n / ((n + 1).factorial : ℝ) = (Real.exp y - 1) / y := by
  have h := mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-y)
  rw [oneSubExpNegDivSelf_eq_tsum, neg_neg, ← Real.exp_eq_exp_ℝ] at h
  simp only [smul_eq_mul, inv_mul_eq_div] at h
  rw [eq_div_iff hy]
  linear_combination -h

end Real
