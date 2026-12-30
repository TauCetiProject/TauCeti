/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Cutoff
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Asymptotics.NatCeil
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.OneAddExpNegPow
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.FiniteGroup.BooleanCube

/-!
# Cutoff for the nearest-neighbour walk on the hypercube

The *nearest-neighbour walk* on the group `Fin n → ZMod 2` stays put with probability `1/(n + 1)`
and moves to each of its `n` neighbours with probability `1/(n + 1)`. Compared with the lazy walk
`TauCeti.Probability.hypercubeWalk n`, which stays put with probability `1/2`, it wastes almost no
steps, and it mixes about twice as fast. The holding probability `1/(n + 1)` is still needed: the
walk that never stays put changes the parity of the number of ones at every step and does not
converge.

The Fourier coefficient of the increment law at a set `S` of coordinates is `1 - 2 #S / (n + 1)`.
These numbers are symmetric about `0`: the sets of size `k` and `n + 1 - k` have opposite
coefficients. Adding up the two contributions turns the upper bound lemma for the cube of dimension
`n` into a sum with the binomial coefficients of `n + 1`, which the binomial theorem evaluates.

As for the lazy walk, the lower bound comes from the sum of the coordinate signs. The two bounds
show that the walk has a cutoff at `((n + 1)/4) log (n + 1)` with a window of order `n + 1`, so its
mixing time is asymptotic to `(1/4) n log n`, against `(1/2) n log n` for the lazy walk.

## Main definitions

* `TauCeti.Probability.hypercubeNeighborLaw n`: the increment law of the walk, uniform on `0` and
  the `n` unit vectors.

## Main results

* `TauCeti.Probability.hypercubeNeighborLaw_singleton_zero`,
  `TauCeti.Probability.hypercubeNeighborLaw_singleton_single`,
  `TauCeti.Probability.hypercubeNeighborLaw_singleton_ne_zero_iff`: the point masses `1/(n + 1)` of
  the increment law, and its support.
* `TauCeti.Probability.integral_walsh_hypercubeNeighborLaw`: the Fourier coefficients
  `1 - 2 #S / (n + 1)`.
* `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeNeighborLaw_le`: `4 d(t) ^ 2 ≤
  exp (exp (-4 c)) - 1` for `t ≥ ((n + 1)/4) log (n + 1) + c (n + 1)`.
* `TauCeti.Probability.le_tvToStationary_hypercubeNeighborLaw`: `d(t) ≥ 1 - 8 exp (2 - 4 α)` for
  `t ≤ ((n + 1)/4) log (n + 1) - α (n + 1)`.
* `TauCeti.Probability.mixingTime_hypercubeNeighborLaw_window`: **cutoff**: for `0 < ε < 1` the
  mixing time is `((n + 1)/4) log (n + 1)` up to a bounded multiple of `n + 1`.
* `TauCeti.Probability.isEquivalent_mixingTime_hypercubeNeighborLaw`: consequently the mixing time
  is asymptotic to `(1/4) n log n`.
* `TauCeti.Probability.tendsto_mixingTime_hypercubeWalk_div_hypercubeNeighborLaw`: the ratio of the
  mixing time of the lazy walk to that of this walk tends to `2`.

## References

* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 7.14 and Example 12.19 for the
  lazy walk, whose proofs are adapted here.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace TauCeti.Probability

/-! ### The increment law and its Fourier coefficients -/

/-- The increment law of the nearest-neighbour walk on `Fin n → ZMod 2`: the increment is `0` or one
of the `n` unit vectors, each with probability `1/(n + 1)`. -/
noncomputable def hypercubeNeighborLaw (n : ℕ) : Measure (Fin n → ZMod 2) :=
  (n + 1 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + ∑ j, Measure.dirac (Pi.single j 1))

theorem hypercubeNeighborLaw_def (n : ℕ) : hypercubeNeighborLaw n =
    (n + 1 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + ∑ j, Measure.dirac (Pi.single j 1)) := (rfl)

instance (n : ℕ) : IsProbabilityMeasure (hypercubeNeighborLaw n) := by
  refine ⟨?_⟩
  simp only [hypercubeNeighborLaw_def, smul_apply, add_apply, sum_apply,
    measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [add_comm (1 : ℝ≥0∞)]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The nearest-neighbour walk stays put with probability `1/(n + 1)`. -/
@[simp]
theorem hypercubeNeighborLaw_singleton_zero (n : ℕ) :
    hypercubeNeighborLaw n {0} = (n + 1 : ℝ≥0∞)⁻¹ := by
  simp [hypercubeNeighborLaw_def]

/-- The nearest-neighbour walk changes the coordinate `j` with probability `1/(n + 1)`. -/
@[simp]
theorem hypercubeNeighborLaw_singleton_single {n : ℕ} (j : Fin n) :
    hypercubeNeighborLaw n {Pi.single j 1} = (n + 1 : ℝ≥0∞)⁻¹ := by
  have h (i : Fin n) : (Pi.single i 1 : Fin n → ZMod 2) = Pi.single j 1 ↔ i = j :=
    ⟨fun h ↦ by simpa [Pi.single_apply] using congrFun h i, fun h ↦ h ▸ rfl⟩
  simp [hypercubeNeighborLaw_def, Pi.single_apply, h]

/-- The increments of positive probability of the nearest-neighbour walk are `0` and the `n` unit
vectors. -/
theorem hypercubeNeighborLaw_singleton_ne_zero_iff {n : ℕ} {x : Fin n → ZMod 2} :
    hypercubeNeighborLaw n {x} ≠ 0 ↔ x = 0 ∨ ∃ j, Pi.single j 1 = x := by
  simp [hypercubeNeighborLaw_def, or_iff_not_imp_left, eq_comm (a := x)]

/-- **The Fourier coefficients of the nearest-neighbour walk.** The increment law has the Fourier
coefficient `1 - 2 #S / (n + 1)` at a set `S` of coordinates. -/
@[simp]
theorem integral_walsh_hypercubeNeighborLaw (n : ℕ) (S : Finset (Fin n)) :
    ∫ x, walsh S x ∂(hypercubeNeighborLaw n) = 1 - 2 * #S / (n + 1) := by
  have hsum : ∑ j : Fin n, (if j ∈ S then -1 else 1 : ℝ) = n - 2 * #S := by
    have h (j : Fin n) : (if j ∈ S then -1 else 1 : ℝ) = 1 - 2 * if j ∈ S then 1 else 0 := by
      split_ifs <;> norm_num
    simp [h, mul_comm]
  rw [hypercubeNeighborLaw_def, integral_smul_measure, integral_add_measure .of_finite .of_finite,
    integral_finsetSum_measure fun _ _ ↦ .of_finite]
  simp only [integral_dirac, walsh_zero, walsh_single_one, hsum, ENNReal.toReal_inv, smul_eq_mul]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast, ENNReal.toReal_one]
  field_simp
  ring

/-! ### The upper bound -/

/-- The distance to stationarity of the nearest-neighbour walk is bounded by the powers of its
Fourier coefficients: there are `n.choose k` coefficients equal to `1 - 2 k / (n + 1)`. -/
theorem four_mul_sq_tvToStationary_hypercubeNeighborLaw_le_sum (n t : ℕ) :
    4 * (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      ∑ k ∈ Icc 1 n, n.choose k * (1 - 2 * k / (n + 1) : ℝ) ^ (2 * t) := by
  have h := four_mul_sq_tvDist_div_two_le_sum_choose_mul_sq
    ((hypercubeNeighborLaw n).convolutionPower t) (f := fun k ↦ (1 - 2 * k / (n + 1)) ^ t)
    fun S _ ↦ by simp
  simpa only [Measure.tvToStationary_additiveWalk, Fintype.card_fin, ← pow_mul'] using h

/-- The distance to stationarity of the nearest-neighbour walk satisfies
`4 d(t) ^ 2 ≤ (1 + exp (-4 t / (n + 1))) ^ (n + 1) - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeNeighborLaw_le_one_add_exp_pow (n t : ℕ) :
    4 * (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      (1 + Real.exp (-(4 * t / (n + 1)))) ^ (n + 1) - 1 := by
  set x := Real.exp (-(4 * t / (n + 1))) with hx
  have hpow (k : ℕ) : Real.exp (-(4 * t / (n + 1)) * k) = x ^ k := by
    rw [hx, ← Real.exp_natCast_mul, mul_comm]
  calc 4 * (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t ^ 2
      ≤ ∑ k ∈ Icc 1 n, n.choose k * (1 - 2 * k / (n + 1) : ℝ) ^ (2 * t) :=
        four_mul_sq_tvToStationary_hypercubeNeighborLaw_le_sum n t
    _ ≤ ∑ k ∈ Icc 1 n, n.choose k * (x ^ k + x ^ (n + 1 - k)) := by
        refine sum_le_sum fun k hk ↦ ?_
        gcongr
        rw [← hpow, ← hpow, Nat.cast_sub ((mem_Icc.1 hk).2.trans n.le_succ), Nat.cast_add_one,
          ← (even_two_mul t).pow_abs]
        refine (Real.abs_one_sub_pow_le_exp_add_exp _ _).trans_eq ?_
        push_cast
        congr 2 <;> field_simp <;> ring
    _ = ∑ k ∈ Icc 1 n, (n + 1).choose k * x ^ k := by
        simpa only [nsmul_eq_mul] using Nat.sum_Icc_choose_nsmul_add_reflect n (x ^ ·)
    _ ≤ ∑ k ∈ Icc 1 (n + 1), (n + 1).choose k * x ^ k :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right n.le_succ) fun _ _ _ ↦ by positivity
    _ = (1 + x) ^ (n + 1) - 1 := by
        rw [add_comm 1 x, add_pow, sum_range_eq_add_Ico _ (Nat.succ_pos _)]
        simp [Ico_add_one_right_eq_Icc, mul_comm]

/-- **Upper bound for the nearest-neighbour walk.** For `t ≥ ((n + 1)/4) log (n + 1) + c (n + 1)`,
the distance to stationarity satisfies `4 d(t) ^ 2 ≤ exp (exp (-4 c)) - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeNeighborLaw_le (n : ℕ) {c : ℝ} {t : ℕ}
    (ht : (n + 1) / 4 * Real.log (n + 1) + c * (n + 1) ≤ t) :
    4 * (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      Real.exp (Real.exp (-(4 * c))) - 1 := by
  have hs : Real.log (n + 1 : ℕ) + 4 * c ≤ 4 * t / (n + 1) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  exact (four_mul_sq_tvToStationary_hypercubeNeighborLaw_le_one_add_exp_pow n t).trans
    (sub_le_sub_right (Real.one_add_exp_neg_pow_le_exp_exp_neg hs) 1)

/-! ### The lower bound -/

/-- **Lower bound for the nearest-neighbour walk through the coordinate signs.** For `n ≥ 2`, the
distance to stationarity satisfies `d(t) ≥ 1 - 8 / (n (1 - 2/(n + 1)) ^ (2 t))`. For `n = 1` and
`t ≥ 1` the denominator vanishes. -/
theorem one_sub_eight_div_le_tvToStationary_hypercubeNeighborLaw {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 - 8 / (n * (1 - 2 / (n + 1) : ℝ) ^ (2 * t)) ≤
      (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb₀ : (0 : ℝ) < 1 - 2 / (n + 1) := sub_pos.2 ((div_lt_one (by positivity)).2 (by linarith))
  have hb₁ : (1 - 2 / (n + 1) : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  rcases hn.eq_or_lt with rfl | hn₃
  · -- For `n = 2` the left side is negative.
    refine le_trans ?_ Kernel.tvToStationary_nonneg
    rw [sub_nonpos, one_le_div (by positivity)]
    have := pow_le_one₀ (n := 2 * t) hb₀.le hb₁
    push_cast at this ⊢
    linarith
  have h := one_sub_eight_div_le_tvDist_uniformOn_div_two
    ((hypercubeNeighborLaw n).convolutionPower t) (pow_pos hb₀ t).ne' (fun i ↦ by simp)
    fun i j hij ↦ by
      rw [integral_walsh_convolutionPower, integral_walsh_hypercubeNeighborLaw, card_pair hij,
        ← pow_mul, mul_comm t, pow_mul]
      have hn₃' : (3 : ℝ) ≤ n := by exact_mod_cast hn₃
      gcongr
      · rw [sub_nonneg, div_le_one (by positivity)]
        push_cast
        linarith
      · have := sq_nonneg (2 / (n + 1) : ℝ)
        push_cast
        linear_combination this
  simpa only [Measure.tvToStationary_additiveWalk, Fintype.card_fin, ← pow_mul'] using h

/-- Up to the time `((n + 1)/4) log (n + 1) - α (n + 1)`, the exponent that bounds the squared mean
`(1 - 2/(n + 1)) ^ (2 t)` of a coordinate sign from below is at most `log n + (2 - 4 α)`. -/
private theorem two_mul_mul_div_one_sub_le_log_add {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 1 / 2 < α)
    {t : ℕ} (ht : t ≤ (n + 1) / 4 * Real.log (n + 1) - α * (n + 1)) :
    ((2 * t : ℕ) * (2 / (n + 1) / (1 - 2 / (n + 1))) : ℝ) ≤ Real.log n + (2 - 4 * α) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (0 : ℝ) < n - 1 := by linarith
  have hlog : Real.log (n + 1) ≤ n := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 1)]
  -- `log n` is close to `log (n + 1)`.
  have hlogn : Real.log (n + 1) - 1 / n ≤ Real.log n := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 1) / n)
    rw [Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at h
    linarith
  have hrate : ((2 * t : ℕ) * (2 / (n + 1) / (1 - 2 / (n + 1))) : ℝ) = 4 * t / (n - 1) := by
    have : (n + 1 - 2 : ℝ) ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  have hinv : 1 / (n : ℝ) * (n - 1) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  rw [hrate, div_le_iff₀ hn₁]
  nlinarith [mul_le_mul_of_nonneg_right hlogn hn₁.le]

/-- **Lower bound for the nearest-neighbour walk.** For `t ≤ ((n + 1)/4) log (n + 1) - α (n + 1)`,
the distance to stationarity is at least `1 - 8 exp (2 - 4 α)`. -/
theorem le_tvToStationary_hypercubeNeighborLaw (n : ℕ) {α : ℝ} {t : ℕ}
    (ht : t ≤ (n + 1) / 4 * Real.log (n + 1) - α * (n + 1)) :
    1 - 8 * Real.exp (2 - 4 * α) ≤
      (hypercubeNeighborLaw n).additiveWalk.tvToStationary (uniformOn Set.univ) t := by
  -- For `α ≤ 1/2` the left side is negative.
  rcases le_or_gt α (1 / 2) with hα | hα
  · have : 1 ≤ Real.exp (2 - 4 * α) := Real.one_le_exp (by linarith)
    linarith [Kernel.tvToStationary_nonneg (κ := (hypercubeNeighborLaw n).additiveWalk)
      (π := uniformOn Set.univ) (t := t)]
  -- For `n ≤ 1` no time satisfies the hypothesis.
  have hn : 2 ≤ n := by
    by_contra! h
    have hn₁ : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 h
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n + 1)
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    nlinarith
  refine le_trans (sub_le_sub_left ?_ 1)
    (one_sub_eight_div_le_tvToStationary_hypercubeNeighborLaw hn t)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_eq_mul_inv]
  gcongr
  exact Real.inv_mul_one_sub_pow_le_exp ((div_lt_one (by positivity)).2 (by linarith))
    (two_mul_mul_div_one_sub_le_log_add hn hα ht)

/-! ### Cutoff -/

/-- **Cutoff for the nearest-neighbour walk on the hypercube.** For `0 < ε < 1` the mixing time
`t_mix(ε)` is `((n + 1)/4) log (n + 1)` up to an error of at most `C (n + 1)`, where `C` depends
only on `ε`. -/
theorem mixingTime_hypercubeNeighborLaw_window {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      (⌈(n + 1) / 4 * Real.log (n + 1) - C * (n + 1)⌉₊ : ℕ∞) ≤
          (hypercubeNeighborLaw n).additiveWalk.mixingTime (uniformOn Set.univ) ε ∧
        (hypercubeNeighborLaw n).additiveWalk.mixingTime (uniformOn Set.univ) ε ≤
          ⌈(n + 1) / 4 * Real.log (n + 1) + C * (n + 1)⌉₊ :=
  exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil_of_exp four_pos
    (fun _ n _ ht ↦ four_mul_sq_tvToStationary_hypercubeNeighborLaw_le n ht)
    (fun _ n _ ht ↦ le_tvToStationary_hypercubeNeighborLaw n ht) hε₀ hε₁

/-! ### Comparison with the lazy walk -/

/-- **The mixing time of the nearest-neighbour walk is asymptotic to `(1/4) n log n`**, for every
`0 < ε < 1`. -/
theorem isEquivalent_mixingTime_hypercubeNeighborLaw {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (fun n : ℕ ↦ (((hypercubeNeighborLaw n).additiveWalk.mixingTime
      (uniformOn Set.univ) ε).toNat : ℝ)) ~[atTop] fun n ↦ n / 4 * Real.log n := by
  obtain ⟨C, hC⟩ := mixingTime_hypercubeNeighborLaw_window hε₀ hε₁
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsucc : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop := hcast.atTop_add tendsto_const_nhds
  refine (isEquivalent_toNat_div_mul_log hsucc four_pos (.of_forall fun n ↦ (hC n).1)
    (.of_forall fun n ↦ (hC n).2)).trans ?_
  -- Replacing `n + 1` by `n` does not change the asymptotics.
  have hequiv : (fun n : ℕ ↦ (n + 1 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop (tendsto_norm_atTop_atTop.comp hcast)
  exact (hequiv.div .refl).mul (hequiv.log hcast)

/-- **The nearest-neighbour walk mixes twice as fast as the lazy walk.** For every `0 < ε < 1`, the
ratio of the mixing time of the lazy walk on the hypercube to that of the nearest-neighbour walk
tends to `2` as the dimension tends to infinity. -/
theorem tendsto_mixingTime_hypercubeWalk_div_hypercubeNeighborLaw {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) :
    Tendsto (fun n : ℕ ↦ (((hypercubeWalk n).mixingTime (uniformOn Set.univ) ε).toNat : ℝ) /
      ((hypercubeNeighborLaw n).additiveWalk.mixingTime (uniformOn Set.univ) ε).toNat)
      atTop (𝓝 2) := by
  refine ((isEquivalent_mixingTime_hypercubeWalk hε₀ hε₁).div
    (isEquivalent_mixingTime_hypercubeNeighborLaw hε₀ hε₁)).symm.tendsto_nhds ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp
  norm_num

end TauCeti.Probability
