/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.NumberTheory.ArithmeticFunction.RepeatedFactors

/-!
# Repeated prime factors of a uniform positive integer

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, …, N}`. Put `D(n) = Ω n - ω n`, with casts to `ℝ` before the subtraction. Here
`D` is a local expression and not a new definition.

The finite prime-power expansion of `D` gives the exact mean
`∫ D ∂μ_N = ∑_{p ≤ N prime} ∑_{2 ≤ j ≤ N} ⌊N / p ^ j⌋ / N`. Each inner sum is at most
`1 / (p (p - 1)) = 1 / (p - 1) - 1 / p`, and the telescoping sum over `2 ≤ r ≤ N` gives the
uniform bound `0 ≤ ∫ D ∂μ_N ≤ 1 - 1 / N`. No infinite series is used.

The mean bound gives a tail bound `μ_N {t ≤ D} ≤ (1 - 1 / N) / t` for `t > 0`, and an `L¹` bound
`∫ |D / s| ∂μ_N ≤ (1 - 1 / N) / s` for `s ≥ 0`. With the same center `b` and scale `s`, put
`X = (ω - b) / s` and `Y = (Ω - b) / s`. For `s ≥ 0`, `μ {Y ≤ x} ≤ μ {X ≤ x}` holds for every
finite measure `μ` on `ℕ`. For `s ≥ 0` and `δ > 0` the tail bound gives the opposite bound
`μ_N {X ≤ x - δ} - (1 - 1 / N) / (s δ) ≤ μ_N {Y ≤ x}`. Both bounds are finite
inequalities: they need no continuity assumption and they are not a convergence theorem.

## Main statements

All names are in the namespace `TauCeti.Probability`.

* `integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors`:
  the exact mean of `D` under `μ_N`.
* `integral_cardFactors_sub_cardDistinctFactors_nonneg`: `0 ≤ ∫ D ∂μ`.
* `integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le`:
  `∫ D ∂μ_N ≤ 1 - 1 / N`.
* `empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le`:
  `μ_N {t ≤ D} ≤ (1 - 1 / N) / t` for `t > 0`.
* `integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le`:
  `∫ |D / s| ∂μ_N ≤ (1 - 1 / N) / s` for `s ≥ 0`.
* `measureReal_cardFactors_sub_div_le_le`: `μ {Y ≤ x} ≤ μ {X ≤ x}`.
* `empiricalMeasure_add_one_real_cardDistinctFactors_sub_div_le_sub_le`:
  `μ_N {X ≤ x - δ} - (1 - 1 / N) / (s δ) ≤ μ_N {Y ≤ x}`.

## References

* T. Tao, *254A, Notes 1: Elementary multiplicative number theory*, lecture notes (2014),
  Section 4.
-/

public section

noncomputable section

open MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace TauCeti

namespace Probability

/-- The mean of `Ω n - ω n` under the uniform probability measure on `{1, …, N}` is
`∑_{p ≤ N prime} ∑_{2 ≤ j ≤ N} ⌊N / p ^ j⌋ / N`. -/
theorem integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors (m : ℕ) :
    ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ p ∈ (m + 1).primesLE, ∑ j ∈ Icc 2 (m + 1), ((m + 1) / p ^ j : ℕ) / (m + 1 : ℝ) := by
  have h (k : ℕ) (hk : k ∈ range (m + 1)) : (Ω (k + 1) : ℝ) - ω (k + 1) =
      ∑ p ∈ (m + 1).primesLE, ∑ j ∈ Icc 2 (m + 1), if p ^ j ∣ k + 1 then (1 : ℝ) else 0 :=
    natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primesLE k.add_one_ne_zero
      (Nat.add_one_le_of_lt (mem_range.1 hk))
  rw [integral_empiricalMeasure_add_one, smul_eq_mul, sum_congr rfl h, sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_ite_dvd_add_one, inv_mul_eq_div]

/-- The mean of `Ω n - ω n` is nonnegative under every measure on `ℕ`. -/
theorem integral_cardFactors_sub_cardDistinctFactors_nonneg (μ : Measure ℕ) :
    0 ≤ ∫ n, ((Ω n : ℝ) - ω n) ∂μ :=
  integral_nonneg natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg

/-- For `p ≥ 2`, the sum over `2 ≤ j ≤ N` of the probabilities that `p ^ j` divides the sample is
at most `1 / (p (p - 1)) = 1 / (p - 1) - 1 / p`. -/
private lemma sum_Icc_two_empiricalMeasure_add_one_real_pow_dvd_le (m : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ j ∈ Icc 2 (m + 1), (empiricalMeasure (· + 1) m : Measure ℕ).real {n | p ^ j ∣ n} ≤
      ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  -- the divisibility probability of `p ^ j` is at most `(1 / p) ^ j`
  calc _ ≤ ∑ j ∈ Ico 2 (m + 1 + 1), (p : ℝ)⁻¹ ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc]
        refine sum_le_sum fun j _ => ?_
        rw [inv_pow, ← Nat.cast_pow]
        exact empiricalMeasure_add_one_real_dvd_le_inv m _
    _ ≤ (p : ℝ)⁻¹ ^ 2 / (1 - (p : ℝ)⁻¹) :=
        geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    _ = ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- The mean of `Ω n - ω n` under the uniform probability measure on `{1, …, N}` is at most
`1 - 1 / N`. -/
theorem integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le (m : ℕ) :
    ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤ 1 - (m + 1 : ℝ)⁻¹ := by
  rw [integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors]
  calc _ ≤ ∑ p ∈ (m + 1).primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := by
        refine sum_le_sum fun p hp => ?_
        simp_rw [← empiricalMeasure_add_one_real_dvd]
        exact sum_Icc_two_empiricalMeasure_add_one_real_pow_dvd_le m (Nat.two_le_of_mem_primesLE hp)
    _ ≤ ∑ r ∈ Ico 2 (m + 2), (((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun r hr _ => ?_
        · have := Nat.mem_primesLE.1 hp
          exact mem_Ico.2 ⟨this.2.two_le, by omega⟩
        · have : (2 : ℝ) ≤ r := by exact_mod_cast (mem_Ico.1 hr).1
          exact sub_nonneg.2 (inv_anti₀ (by linarith) (by linarith))
    _ = 1 - (m + 1 : ℝ)⁻¹ := by
        -- the sum telescopes: the term at `r` is `F r - F (r + 1)` with `F r = 1 / (r - 1)`
        have hF (r : ℕ) : ((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹ =
            -(((r + 1 : ℕ) : ℝ) - 1)⁻¹ - -((r : ℝ) - 1)⁻¹ := by
          push_cast
          ring
        rw [sum_congr rfl fun r _ => hF r,
          sum_Ico_sub (fun r : ℕ => -((r : ℝ) - 1)⁻¹) (by omega : 2 ≤ m + 2)]
        push_cast
        ring

/-- **Tail bound for repeated prime factors.** Under the uniform probability measure on
`{1, …, N}`, the probability of `t ≤ Ω n - ω n` is at most `(1 - 1 / N) / t` for `t > 0`. -/
theorem empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le (m : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | t ≤ (Ω n : ℝ) - ω n} ≤
      (1 - (m + 1 : ℝ)⁻¹) / t := by
  rw [le_div_iff₀' ht]
  refine le_trans ?_ (integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le m)
  -- Markov's inequality on the finite sample: `t * 1_{t ≤ D(n)} ≤ D(n)` at each sample point
  rw [measureReal_def, empiricalMeasure_apply_toReal (.of_discrete),
    integral_empiricalMeasure_add_one, smul_eq_mul, mul_left_comm, mul_sum, Nat.cast_add_one]
  gcongr with k
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  split_ifs with hk
  · rwa [mul_one]
  · rw [mul_zero]
    exact natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg _

/-- Under the uniform probability measure on `{1, …, N}`, the mean of `|(Ω n - ω n) / s|` is at
most `(1 - 1 / N) / s` for `s ≥ 0`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le (m : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ n, |((Ω n : ℝ) - ω n) / s| ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      (1 - (m + 1 : ℝ)⁻¹) / s := by
  have h : (fun n => |((Ω n : ℝ) - ω n) / s|) = fun n => ((Ω n : ℝ) - ω n) / s :=
    funext fun n =>
      abs_of_nonneg (div_nonneg (natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg n) hs)
  rw [h, integral_div]
  exact div_le_div_of_nonneg_right
    (integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le m) hs

/-- With the same center `b` and scale `s ≥ 0`, the event `(Ω n - b) / s ≤ x` is at most as
likely as the event `(ω n - b) / s ≤ x`, under every finite measure on `ℕ`. -/
theorem measureReal_cardFactors_sub_div_le_le (μ : Measure ℕ) [IsFiniteMeasure μ] {b s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) :
    μ.real {n | ((Ω n : ℝ) - b) / s ≤ x} ≤ μ.real {n | ((ω n : ℝ) - b) / s ≤ x} :=
  measureReal_mono fun n (hn : ((Ω n : ℝ) - b) / s ≤ x) =>
    (div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.2 (cardDistinctFactors_le_cardFactors n)) b) hs).trans hn

/-- **Finite ω-to-Ω distribution comparison.** With the same center `b`, a scale `s ≥ 0` and
`δ > 0`, under the uniform probability measure on `{1, …, N}`, the probability of
`(ω n - b) / s ≤ x - δ`, minus `(1 - 1 / N) / (s δ)`, is at most the probability of
`(Ω n - b) / s ≤ x`. -/
theorem empiricalMeasure_add_one_real_cardDistinctFactors_sub_div_le_sub_le (m : ℕ) {b s δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (x : ℝ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ((ω n : ℝ) - b) / s ≤ x - δ} -
        (1 - (m + 1 : ℝ)⁻¹) / (s * δ) ≤
      (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ((Ω n : ℝ) - b) / s ≤ x} := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [div_zero, zero_mul, sub_zero]
    refine measureReal_mono fun _ hn => ?_
    rw [Set.mem_ofPred_eq] at hn ⊢
    linarith
  -- if `X n ≤ x - δ` and `x < Y n`, then `δ < Y n - X n = D(n) / s`
  have hsub : {n | ((ω n : ℝ) - b) / s ≤ x - δ} ⊆
      {n | ((Ω n : ℝ) - b) / s ≤ x} ∪ {n | s * δ ≤ (Ω n : ℝ) - ω n} := by
    intro n hn
    rw [Set.mem_ofPred_eq] at hn
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← le_div_iff₀' hs]
    have hD : ((Ω n : ℝ) - b) / s - ((ω n : ℝ) - b) / s = ((Ω n : ℝ) - ω n) / s := by ring
    rcases le_or_gt (((Ω n : ℝ) - b) / s) x with hY | hY
    · exact Or.inl hY
    · exact Or.inr (by linarith)
  rw [sub_le_iff_le_add]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
    (empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le m (mul_pos hs hδ))))

end Probability

end TauCeti
