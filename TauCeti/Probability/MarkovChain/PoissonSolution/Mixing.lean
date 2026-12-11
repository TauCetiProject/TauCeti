/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Mixing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral

/-!
# The Poisson solution under a mixing-time bound

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, `π` a stationary
probability with stationary matrix `Π`, and suppose the mixing time `t_mix(1/4)` is at most `T`.
The distance between starts `D(t)` then decays geometrically over blocks of length `T`:
`D(k T) ≤ D(T) ^ k ≤ (2 d(T)) ^ k ≤ 2⁻ᵏ`, so `Σ_t D(t) ≤ 2 T`. The entries of `P ^ t - Π` are
at most `d(t) ≤ D(t)`, so the series `W = Σ_t (P ^ t - Π)` converges, and telescoping gives
`(1 - P + Π) (W + Π) = 1`. Hence `1 - P + Π` is invertible, without any irreducibility or
aperiodicity assumption, and the fundamental matrix `Z = (1 - P + Π)⁻¹ - Π` is the sum `W`.

For a function `f` of oscillation at most `c`, each term of `g = Z f = Σ_t (P ^ t - Π) f` is at
most `c d(t)` in absolute value, and each term of `g x - g y` at most `c D(t)`, so `|g x| ≤ 2 T c`
and `|g x - g y| ≤ 2 T c`. With the results of `TauCeti.Probability.MarkovChain.FundamentalMatrix`
and `TauCeti.Probability.MarkovChain.AsymptoticVariance`, `g` solves the Poisson equation
`g - P g = f - E_π f` and `σ²(f) = Σ_x π {x} (g x ^ 2 - (P g) x ^ 2)`.

## Main results

* `Antitone.summable_of_le_half_pow`, `Antitone.tsum_le_of_le_half_pow`: an antitone sequence
  with `u (k T) ≤ 2⁻ᵏ` has sum at most `2 T`, and is summable if it is nonnegative.
* `ProbabilityTheory.Kernel.tsum_tvBetweenStarts_le`: under `t_mix(1/4) ≤ T`, `Σ_t D(t) ≤ 2 T`.
* `ProbabilityTheory.Kernel.abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le`:
  `|(P ^ t - Π) x y| ≤ d(t)`.
* `ProbabilityTheory.Kernel.hasSum_transitionMatrix_pow_sub_stationaryMatrix`: under
  `t_mix(1/4) ≤ T`, `1 - P + Π` is invertible and `Σ_t (P ^ t - Π) = Z`.
* `ProbabilityTheory.Kernel.fundamentalMatrix_of_mixingTime_le`: the Poisson solution `Z f`,
  its sup and oscillation bounds `2 T c`, and the asymptotic variance in terms of it.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.2.2, (2.6), for the fundamental matrix as the sum `Σ_t (P ^ t - Π)`.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, §4.5, for the submultiplicativity of the
  distance between starts.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Matrix

/-- **Block decay bounds the partial sums.** If `u` is antitone and `u (k * T) ≤ 2⁻ᵏ` for every
`k`, then the partial sums of `u` are at most `2 T`. For `T = 0` the hypothesis forces `u ≤ 0`. -/
theorem Antitone.sum_range_le_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) {T : ℕ}
    (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) (n : ℕ) :
    ∑ t ∈ range n, u t ≤ 2 * T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT0
  · -- `u 0 ≤ 2⁻ᵏ` for every `k`, so `u 0 ≤ 0` and `u ≤ 0`.
    have hu0 : u 0 ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using (hT k).trans_lt hk
    simpa using sum_nonpos fun t _ ↦ (hu (Nat.zero_le t)).trans hu0
  -- `u t ≤ v t = 2^(-⌊t / T⌋)`, and `v` sums to `T` on each block `[k T, (k + 1) T)`.
  set v : ℕ → ℝ := fun t ↦ (1 / 2) ^ (t / T) with hv
  have huv (t : ℕ) : u t ≤ v t := (hu (Nat.div_mul_le_self t T)).trans (hT (t / T))
  have hblock : ∀ K, ∑ t ∈ range (K * T), v t = ∑ k ∈ range K, T * (1 / 2 : ℝ) ^ k := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
      congr 1
      have hdiv (j : ℕ) (hj : j ∈ range T) : (K * T + j) / T = K := by
        rw [add_comm, Nat.add_mul_div_right _ _ hT0, Nat.div_eq_of_lt (mem_range.1 hj), zero_add]
      rw [sum_congr rfl fun j hj ↦ show v (K * T + j) = (1 / 2) ^ K by simp only [hv, hdiv j hj]]
      simp
  calc ∑ t ∈ range n, u t ≤ ∑ t ∈ range n, v t := sum_le_sum fun t _ ↦ huv t
    _ ≤ ∑ t ∈ range (n * T), v t :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_mul_of_pos_right n hT0))
          fun t _ _ ↦ by positivity
    _ = T * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by rw [hblock, mul_sum]
    _ ≤ T * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (Nat.cast_nonneg T)
    _ = 2 * T := mul_comm _ _

/-- **Block decay gives a summable sequence.** If `u` is antitone and nonnegative and
`u (k * T) ≤ 2⁻ᵏ` for every `k`, then `u` is summable. -/
theorem Antitone.summable_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) (h0 : ∀ t, 0 ≤ u t)
    {T : ℕ} (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) : Summable u :=
  summable_of_sum_range_le h0 (hu.sum_range_le_of_le_half_pow hT)

/-- **Block decay bounds the sum.** If `u` is antitone and `u (k * T) ≤ 2⁻ᵏ` for every `k`, then
`Σ_t u t ≤ 2 T` (the sum is the junk value `0` if `u` is not summable). -/
theorem Antitone.tsum_le_of_le_half_pow {u : ℕ → ℝ} (hu : Antitone u) {T : ℕ}
    (hT : ∀ k, u (k * T) ≤ (1 / 2) ^ k) : ∑' t, u t ≤ 2 * T := by
  by_cases hs : Summable u
  · exact hs.tsum_le_of_sum_range_le (hu.sum_range_le_of_le_half_pow hT)
  · rw [tsum_eq_zero_of_not_summable hs]
    positivity

/-- On a finite space with measurable singletons, if `|f x - f y| ≤ c` for all points, the
means of `f` under two probability measures differ by at most `c` times half their total
variation distance. -/
theorem MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le
    {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : S → ℝ} {c : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c) : |∫ y, f y ∂μ - ∫ y, f y ∂ν| ≤ c * (tvDist μ ν / 2) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  have := Fintype.ofFinite S
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨x₁, -, hx₁⟩ := exists_max_image univ f univ_nonempty
  have hmem (y : S) : f y ∈ Set.Icc (f x₀) (f x₁) := ⟨hx₀ y (mem_univ y), hx₁ y (mem_univ y)⟩
  have hfm : AEStronglyMeasurable f μ := Measurable.of_discrete.aestronglyMeasurable
  refine (abs_integral_sub_integral_le_mul_tvDist_div_two (by simp) hfm
    Measurable.of_discrete.aestronglyMeasurable (.of_forall hmem) (.of_forall hmem)).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hf x₁ x₀))
    (div_nonneg tvDist_nonneg zero_le_two)

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] {T : ℕ}

/-! ### Summing the distances -/

section Distances

variable [Finite S]

/-- Under `t_mix(1/4) ≤ T`, the distance between starts after `k T` steps is at most `2⁻ᵏ`. -/
theorem tvBetweenStarts_mul_le_half_pow (hT : κ.mixingTime π (1 / 4) ≤ T) (k : ℕ) :
    κ.tvBetweenStarts (k * T) ≤ (1 / 2) ^ k := by
  have hd : κ.tvToStationary π T ≤ 1 / 4 := by
    have : Nonempty S := nonempty_of_isProbabilityMeasure π
    exact mixingTime_le_iff.1 hT
  refine (tvBetweenStarts_mul_le k).trans (pow_le_pow_left₀ tvBetweenStarts_nonneg ?_ k)
  linarith [tvBetweenStarts_le_two_mul_tvToStationary (κ := κ) (π := π) (t := T)]

/-- Under `t_mix(1/4) ≤ T`, the distances between starts are summable. -/
theorem summable_tvBetweenStarts (hT : κ.mixingTime π (1 / 4) ≤ T) :
    Summable κ.tvBetweenStarts :=
  tvBetweenStarts_antitone.summable_of_le_half_pow (fun _ ↦ tvBetweenStarts_nonneg)
    (tvBetweenStarts_mul_le_half_pow hT)

/-- Under `t_mix(1/4) ≤ T`, the distances between starts sum to at most `2 T`. -/
theorem tsum_tvBetweenStarts_le (hT : κ.mixingTime π (1 / 4) ≤ T) :
    ∑' t, κ.tvBetweenStarts t ≤ 2 * T :=
  tvBetweenStarts_antitone.tsum_le_of_le_half_pow (tvBetweenStarts_mul_le_half_pow hT)

/-- For a stationary probability `π` with `t_mix(1/4) ≤ T`, the distances to stationarity are
summable. -/
theorem summable_tvToStationary (hπ : κ.Invariant π) (hT : κ.mixingTime π (1 / 4) ≤ T) :
    Summable (κ.tvToStationary π) :=
  (summable_tvBetweenStarts hT).of_nonneg_of_le (fun _ ↦ tvToStationary_nonneg)
    fun _ ↦ tvToStationary_le_tvBetweenStarts κ hπ

end Distances

/-! ### Entries and averages of the centred powers -/

variable [Fintype S] [DecidableEq S]

omit [IsProbabilityMeasure π] in
/-- The `(x, y)` entry of `P ^ t - Π` is `κ ^ t (x, {y}) - π {y}`. -/
theorem transitionMatrix_pow_sub_stationaryMatrix_apply (t : ℕ) (x y : S) :
    (κ.transitionMatrix ^ t - π.stationaryMatrix) x y = ((κ ^ t) x).real {y} - π.real {y} := by
  rw [Matrix.sub_apply, ← transitionMatrix_pow, transitionMatrix_apply,
    Measure.stationaryMatrix_apply]

/-- The entries of `P ^ t - Π` are at most the distance to stationarity `d(t)`. -/
theorem abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le (t : ℕ) (x y : S) :
    |(κ.transitionMatrix ^ t - π.stationaryMatrix) x y| ≤ κ.tvToStationary π t := by
  rw [transitionMatrix_pow_sub_stationaryMatrix_apply]
  exact (abs_measureReal_sub_le_tvDist_div_two (by simp) _).trans
    (κ.tvDist_pow_apply_div_two_le_tvToStationary x)

/-- `(P ^ t - Π) f` at `x` is the difference of the means of `f` under `κ ^ t (x, ·)` and `π`. -/
theorem transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply (t : ℕ) (f : S → ℝ) (x : S) :
    ((κ.transitionMatrix ^ t - π.stationaryMatrix) *ᵥ f) x =
      ∫ y, f y ∂(κ ^ t) x - ∫ y, f y ∂π := by
  rw [Matrix.sub_mulVec, ← transitionMatrix_pow, transitionMatrix_mulVec,
    Measure.stationaryMatrix_mulVec, Pi.sub_apply]

/-- For `f` of oscillation at most `c`, `|(P ^ t - Π) f| ≤ c d(t)`. -/
theorem abs_transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply_le {f : S → ℝ} {c : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c) (t : ℕ) (x : S) :
    |((κ.transitionMatrix ^ t - π.stationaryMatrix) *ᵥ f) x| ≤ c * κ.tvToStationary π t := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf x x)
  rw [transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply]
  exact (abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le hf).trans
    (mul_le_mul_of_nonneg_left (κ.tvDist_pow_apply_div_two_le_tvToStationary x) hc)

/-- For `f` of oscillation at most `c`, `|(P ^ t f) x - (P ^ t f) y| ≤ c D(t)`. -/
theorem abs_transitionMatrix_pow_mulVec_sub_le {f : S → ℝ} {c : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ c) (t : ℕ) (x y : S) :
    |(κ.transitionMatrix ^ t *ᵥ f) x - (κ.transitionMatrix ^ t *ᵥ f) y| ≤
      c * κ.tvBetweenStarts t := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf x x)
  rw [← transitionMatrix_pow, transitionMatrix_mulVec]
  exact (abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le hf).trans
    (mul_le_mul_of_nonneg_left (κ.tvDist_pow_apply_div_two_le_tvBetweenStarts x y) hc)

/-! ### The fundamental matrix as a series -/

/-- `(1 - P + Π) (P ^ t - Π) = (P ^ t - Π) - (P ^ (t + 1) - Π)` for a stationary probability. -/
private theorem one_sub_add_mul_pow_sub (hπ : κ.Invariant π) (t : ℕ) :
    (1 - κ.transitionMatrix + π.stationaryMatrix) *
        (κ.transitionMatrix ^ t - π.stationaryMatrix) =
      (κ.transitionMatrix ^ t - π.stationaryMatrix) -
        (κ.transitionMatrix ^ (t + 1) - π.stationaryMatrix) := by
  have hPiP : π.stationaryMatrix * κ.transitionMatrix ^ t = π.stationaryMatrix := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← mul_assoc, ih, hπ.stationaryMatrix_mul_transitionMatrix]
  rw [mul_sub, add_mul, sub_mul, one_mul, add_mul, sub_mul, one_mul,
    transitionMatrix_mul_stationaryMatrix, Measure.stationaryMatrix_mul_self, hPiP, ← pow_succ']
  abel

/-- **The fundamental matrix as a series.** For a stationary probability `π` with
`t_mix(1/4) ≤ T`, the matrix `1 - P + Π` is invertible and the series `Σ_t (P ^ t - Π)` converges
to the fundamental matrix `Z`. Neither irreducibility nor aperiodicity is assumed. -/
theorem hasSum_transitionMatrix_pow_sub_stationaryMatrix (hπ : κ.Invariant π)
    (hT : κ.mixingTime π (1 / 4) ≤ T) :
    IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix) ∧
      HasSum (fun t : ℕ ↦ κ.transitionMatrix ^ t - π.stationaryMatrix)
        (κ.fundamentalMatrix π) := by
  set a : ℕ → Matrix S S ℝ := fun t ↦ κ.transitionMatrix ^ t - π.stationaryMatrix with ha
  set A := 1 - κ.transitionMatrix + π.stationaryMatrix with hA
  have hsum : Summable a := Matrix.summable_iff.2 fun x y ↦
    (summable_tvToStationary hπ hT).of_norm_bounded fun t ↦
      abs_transitionMatrix_pow_sub_stationaryMatrix_apply_le t x y
  set W := ∑' t, a t
  -- Telescoping: `A (P ^ t - Π) = a t - a (t + 1)`, so `A W = a 0 = 1 - Π`.
  have hAW : A * W = 1 - π.stationaryMatrix := by
    have h0 : HasSum (fun t ↦ a (t + 1)) (W - a 0) := by
      simpa using (hasSum_nat_add_iff' 1).2 hsum.hasSum
    have h1 : HasSum (fun t ↦ a t - a (t + 1)) (W - (W - a 0)) := hsum.hasSum.sub h0
    have h2 := hsum.hasSum.mul_left A
    simp only [ha, hA, one_sub_add_mul_pow_sub hπ] at h2
    rw [h2.unique h1, sub_sub_cancel]
    simp [ha]
  have hAPi : A * π.stationaryMatrix = π.stationaryMatrix := by
    rw [hA, add_mul, sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix,
      Measure.stationaryMatrix_mul_self, sub_self, zero_add]
  have hinv : A * (W + π.stationaryMatrix) = 1 := by
    rw [mul_add, hAW, hAPi, sub_add_cancel]
  refine ⟨(Matrix.isUnit_iff_isUnit_det A).2 (Matrix.isUnit_det_of_right_inverse hinv), ?_⟩
  rw [fundamentalMatrix_def, ← hA, Matrix.inv_eq_right_inv hinv, add_sub_cancel_right]
  exact hsum.hasSum

/-- **The Poisson solution under a mixing-time bound.** Let `π` be a stationary probability of a
Markov kernel on a finite state space with `t_mix(1/4) ≤ T`, and let `|f x - f y| ≤ c` for all
states. Then `1 - P + Π` is invertible, the series `Σ_t (P ^ t - Π)` converges to the
fundamental matrix `Z`, `g = Z f` solves `g - P g = f - E_π f`, `|g x| ≤ 2 T c` and
`|g x - g y| ≤ 2 T c` for all states, and `σ²(f) = Σ_x π {x} (g x ^ 2 - (P g) x ^ 2)`. Neither
irreducibility nor aperiodicity is assumed. -/
theorem fundamentalMatrix_of_mixingTime_le (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {T : ℕ} (hT : κ.mixingTime π (1 / 4) ≤ T)
    (f : S → ℝ) {c : ℝ} (hf : ∀ x y, |f x - f y| ≤ c) :
    IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix) ∧
      HasSum (fun t : ℕ ↦ κ.transitionMatrix ^ t - π.stationaryMatrix) (κ.fundamentalMatrix π) ∧
      (∀ x, (κ.fundamentalMatrix π *ᵥ f) x -
          (κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f)) x = f x - ∫ y, f y ∂π) ∧
      (∀ x, |(κ.fundamentalMatrix π *ᵥ f) x| ≤ 2 * T * c) ∧
      (∀ x y, |(κ.fundamentalMatrix π *ᵥ f) x - (κ.fundamentalMatrix π *ᵥ f) y| ≤ 2 * T * c) ∧
      κ.asymptoticVariance π f = ∑ x, π.real {x} * ((κ.fundamentalMatrix π *ᵥ f) x ^ 2 -
        (κ.transitionMatrix *ᵥ (κ.fundamentalMatrix π *ᵥ f)) x ^ 2) := by
  obtain ⟨hA, hZ⟩ := hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ hT
  have hc : 0 ≤ c := by
    have : Nonempty S := nonempty_of_isProbabilityMeasure π
    obtain ⟨x⟩ := this
    exact (abs_nonneg _).trans (hf x x)
  have hpois := fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f
  -- `g x` is the sum of the terms `((P ^ t - Π) f) x`.
  have hg : ∀ x, HasSum (fun t ↦ ((κ.transitionMatrix ^ t - π.stationaryMatrix) *ᵥ f) x)
      ((κ.fundamentalMatrix π *ᵥ f) x) := fun x ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      hasSum_sum fun y _ ↦ (Matrix.hasSum_iff.1 hZ x y).mul_right (f y)
  have hD := (summable_tvBetweenStarts hT).hasSum.mul_left c
  have hDle : c * ∑' t, κ.tvBetweenStarts t ≤ 2 * T * c := by
    nlinarith [tsum_tvBetweenStarts_le hT]
  refine ⟨hA, hZ, fun x ↦ by simpa using congrFun hpois x, fun x ↦ ?_, fun x y ↦ ?_,
    asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA hpois⟩
  · refine ((hg x).norm_le_of_bounded hD fun t ↦ ?_).trans hDle
    exact (abs_transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply_le hf t x).trans
      (mul_le_mul_of_nonneg_left (tvToStationary_le_tvBetweenStarts κ hπ) hc)
  · refine (((hg x).sub (hg y)).norm_le_of_bounded hD fun t ↦ ?_).trans hDle
    rw [Real.norm_eq_abs, Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply,
      Measure.stationaryMatrix_mulVec, sub_sub_sub_cancel_right]
    exact abs_transitionMatrix_pow_mulVec_sub_le hf t x y

end ProbabilityTheory.Kernel
