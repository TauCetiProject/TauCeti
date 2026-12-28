/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Data.ZMod.Two
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.MeasureTheory.Measure.TotalVariation.Variance
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.FiniteGroup.BooleanCube

/-!
# Cutoff for the lazy random walk on the hypercube

Under the bijection `Bool ≃ ZMod 2` in every coordinate, the lazy walk
`TauCeti.Probability.hypercubeWalk n` on the hypercube `Fin n → Bool` becomes the random walk on the
group `Fin n → ZMod 2` whose increment `TauCeti.Probability.hypercubeIncrementLaw n` is `0` with
probability `1/2` and each of the `n` unit vectors with probability `1/(2n)`. The Fourier
coefficient of this law at a set `S` of coordinates is `1 - #S / n`, which bounds the distance to
stationarity `d(t)` on both sides:

* the upper bound lemma gives `4 d(t) ^ 2 ≤ ∑ k ∈ Icc 1 n, (n.choose k) (1 - k / n) ^ (2 t)`;
* the sum of the `n` coordinate signs has mean `n (1 - 1/n) ^ t` after `t` steps from a vertex and
  mean `0` under the uniform law, with variance at most `n` under both, so
  `d(t) ≥ 1 - 8 / (n (1 - 1/n) ^ (2 t))`.

Both bounds become effective around `t = (1/2) n log n`: within a window of order `n` around this
time, the distance to stationarity falls from near `1` to near `0`. This is the *cutoff phenomenon*.
The coupon collector's bound `TauCeti.Probability.mixingTime_hypercubeWalk_le` is larger by a factor
of two.

## Main definitions

* `TauCeti.Probability.hypercubeIncrementLaw n`: the increment law of the walk on `Fin n → ZMod 2`.

## Main results

* `TauCeti.Probability.map_hypercubeWalk_apply`: the walk is the random walk on `Fin n → ZMod 2`
  driven by `hypercubeIncrementLaw n`.
* `TauCeti.Probability.integral_walsh_hypercubeIncrementLaw`: the Fourier coefficients
  `1 - #S / n`.
* `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le_sum`: the bound of `d(t)` by the
  Fourier coefficients.
* `TauCeti.Probability.four_mul_sq_tvToStationary_hypercubeWalk_le`: `4 d(t) ^ 2 ≤ exp (exp (-2 c))
  - 1` for `t ≥ (1/2) n log n + c n`.
* `TauCeti.Probability.one_sub_eight_div_le_tvToStationary_hypercubeWalk`,
  `TauCeti.Probability.le_tvToStationary_hypercubeWalk`: the lower bounds; the second one is
  `d(t) ≥ 1 - 8 exp (2 - 2 α)` for `t ≤ (1/2) n log n - α n`.
* `TauCeti.Probability.mixingTime_hypercubeWalk_window`: **cutoff**: for `0 < ε < 1` the mixing time
  `t_mix(ε)` is `(1/2) n log n` up to a bounded multiple of `n`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 7.14, Example 12.19 and
  Theorem 18.3.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-! ### The walk as a random walk on a group -/

/-- The law of `Pi.single j a` for a uniform pair of a coordinate `j` and an element `a` of
`ZMod 2`: the increment of the lazy random walk on the hypercube, seen as the group
`Fin n → ZMod 2`. -/
noncomputable def hypercubeIncrementLaw (n : ℕ) : Measure (Fin n → ZMod 2) :=
  (uniformOn (Set.univ : Set (Fin n × ZMod 2))).map fun p ↦ Pi.single p.1 p.2

theorem hypercubeIncrementLaw_def (n : ℕ) : hypercubeIncrementLaw n =
    (uniformOn (Set.univ : Set (Fin n × ZMod 2))).map fun p ↦ Pi.single p.1 p.2 := (rfl)

instance (n : ℕ) : IsFiniteMeasure (hypercubeIncrementLaw n) := by
  rw [hypercubeIncrementLaw_def]
  infer_instance

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (hypercubeIncrementLaw n) := by
  rw [hypercubeIncrementLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

/-- The increment of the lazy walk is `0` with probability `1/2` and each of the `n` unit vectors
with probability `1/(2n)`. -/
theorem hypercubeIncrementLaw_eq_dirac_add_sum (n : ℕ) [NeZero n] :
    hypercubeIncrementLaw n = (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 +
      ∑ j, (2 * n : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single j 1) := by
  have hn : (n : ℝ≥0∞) * (n * 2 : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [ENNReal.mul_inv (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero), ← mul_assoc,
      ENNReal.mul_inv_cancel (NeZero.ne _) (ENNReal.natCast_ne_top n), one_mul]
  -- The uniform law, and hence its image, is a sum of point masses.
  have hunif : uniformOn (Set.univ : Set (Fin n × ZMod 2)) =
      ∑ p, (n * 2 : ℝ≥0∞)⁻¹ • Measure.dirac p := by
    rw [← Measure.sum_smul_dirac (uniformOn Set.univ), Measure.sum_fintype]
    simp [uniformOn_univ]
  have hlaw : hypercubeIncrementLaw n =
      ∑ j, ∑ a, (n * 2 : ℝ≥0∞)⁻¹ • Measure.dirac (Pi.single j a) := by
    rw [hypercubeIncrementLaw_def, hunif, Measure.map_finset_sum' .of_discrete,
      Fintype.sum_prod_type]
    simp only [Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac' .of_discrete]
  -- The `n` terms with `a = 0` add up to the mass `1/2` at `0`.
  have hzero : ∑ _j : Fin n, (n * 2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Fin n → ZMod 2) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 := by
    rw [← sum_smul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
  simp only [hlaw, ZMod.sum_univ_two, sum_add_distrib, Pi.single_zero, hzero,
    mul_comm (2 : ℝ≥0∞)]

/-- **The hypercube walk is a random walk on a group.** Under the bijection `Bool ≃ ZMod 2` in every
coordinate, a step of the hypercube walk adds an independent increment of law
`hypercubeIncrementLaw n`. -/
theorem map_hypercubeWalk_apply (n : ℕ) (x : Fin n → Bool) :
    (hypercubeWalk n x).map (fun y i ↦ boolEquivZModTwo (y i)) =
      (hypercubeIncrementLaw n).additiveWalk fun i ↦ boolEquivZModTwo (x i) := by
  -- Setting the coordinate `j` to `b` adds `b - x j` to it, which is uniform if `b` is.
  let φ : Fin n × Bool ≃ Fin n × ZMod 2 :=
    Equiv.prodCongrRight fun j ↦ boolEquivZModTwo.trans (Equiv.subRight (boolEquivZModTwo (x j)))
  rw [hypercubeWalk_apply, Measure.additiveWalk_apply, hypercubeIncrementLaw_def,
    ← φ.map_uniformOn_univ, Measure.map_map .of_discrete .of_discrete,
    Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete]
  congr 1
  funext ⟨j, b⟩ i
  rcases eq_or_ne i j with rfl | hij
  · simp [φ]
  · simp [φ, hij]

/-- The distance to stationarity of the hypercube walk is the distance of the convolution powers of
its increment law to the uniform law on the group `Fin n → ZMod 2`. -/
theorem tvToStationary_hypercubeWalk_eq (n t : ℕ) :
    (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t =
      tvDist ((hypercubeIncrementLaw n).convolutionPower t) (uniformOn Set.univ) / 2 := by
  let e : (Fin n → Bool) ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo
  let e' : (Fin n → Bool) ≃ᵐ (Fin n → ZMod 2) := ⟨e, .of_discrete, .of_discrete⟩
  rw [Kernel.tvToStationary_eq_of_map_apply e' (map_hypercubeWalk_apply n)]
  have he : (uniformOn (Set.univ : Set (Fin n → Bool))).map e' = uniformOn Set.univ :=
    e.map_uniformOn_univ
  rw [he, Measure.tvToStationary_additiveWalk]

/-- **The Fourier coefficients of the hypercube walk.** The increment law of the walk has the
Fourier coefficient `1 - #S / n` at a set `S` of coordinates. -/
@[simp]
theorem integral_walsh_hypercubeIncrementLaw (n : ℕ) [NeZero n] (S : Finset (Fin n)) :
    ∫ x, walsh S x ∂(hypercubeIncrementLaw n) = 1 - #S / n := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hsum (j : Fin n) : ∑ a : ZMod 2, walsh S (Pi.single j a) =
      2 - 2 * if j ∈ S then 1 else 0 := by
    rw [ZMod.sum_univ_two, walsh_single_one, Pi.single_zero, walsh_zero]
    split_ifs <;> norm_num
  rw [hypercubeIncrementLaw_def,
    integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_uniformOn_univ, Fintype.sum_prod_type]
  have hcard : (Fintype.card (Fin n × ZMod 2) : ℝ) = n * 2 := by simp
  have hS : ∑ j : Fin n, (2 - 2 * if j ∈ S then 1 else 0 : ℝ) = n * 2 - 2 * #S := by
    simp [mul_comm]
  simp only [hsum, hcard, hS, smul_eq_mul]
  field_simp

/-! ### The upper bound -/

/-- The distance to stationarity of the hypercube walk is bounded by the powers of its Fourier
coefficients: there are `n.choose k` coefficients equal to `1 - k / n`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le_sum (n : ℕ) [NeZero n] (t : ℕ) :
    4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      ∑ k ∈ Icc 1 n, n.choose k * (1 - k / n : ℝ) ^ (2 * t) := by
  rw [tvToStationary_hypercubeWalk_eq]
  refine (four_mul_sq_tvDist_div_two_le_sum_sq_integral_walsh _).trans_eq ?_
  simp only [integral_walsh_convolutionPower, integral_walsh_hypercubeIncrementLaw, ← pow_mul']
  set g : ℕ → ℝ := fun k ↦ (1 - k / n : ℝ) ^ (2 * t) with hg
  have hg0 : g 0 = 1 := by simp [hg]
  have hall : ∑ S : Finset (Fin n), g #S = ∑ k ∈ range (n + 1), n.choose k * g k := by
    simpa using sum_powerset_apply_card g (x := (univ : Finset (Fin n)))
  -- Both sums over all sets split off the term `1` at the empty set.
  have hsets : ∑ S : Finset (Fin n), g #S = 1 + ∑ S : Finset (Fin n) with S.Nonempty, g #S := by
    have hne : ({S | S.Nonempty} : Finset (Finset (Fin n))) = univ.erase ∅ := by
      ext S
      simp [ne_empty_iff_nonempty]
    rw [hne, ← add_sum_erase univ _ (mem_univ ∅), card_empty, hg0]
  have hrange : ∑ k ∈ range (n + 1), n.choose k * g k = 1 + ∑ k ∈ Icc 1 n, n.choose k * g k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot n.succ_pos, Nat.succ_eq_add_one,
      Ico_add_one_right_eq_Icc]
    simp [hg0]
  linarith

/-- For `n ≥ 1`, the distance to stationarity of the hypercube walk satisfies
`4 d(t) ^ 2 ≤ (1 + exp (-2 t / n)) ^ n - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le_one_add_exp_pow (n : ℕ) [NeZero n] (t : ℕ) :
    4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      (1 + Real.exp (-2 * t / n)) ^ n - 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hexp : (1 + Real.exp (-2 * t / n)) ^ n - 1 =
      ∑ k ∈ Icc 1 n, n.choose k * Real.exp (-2 * t / n) ^ k := by
    rw [add_comm, add_pow, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [Finset.Ico_add_one_right_eq_Icc, mul_comm]
  rw [hexp]
  refine (four_mul_sq_tvToStationary_hypercubeWalk_le_sum n t).trans (sum_le_sum fun k hk ↦ ?_)
  have hkn : (k : ℝ) / n ≤ 1 := (div_le_one hn).2 (Nat.cast_le.2 (mem_Icc.1 hk).2)
  gcongr
  calc (1 - k / n : ℝ) ^ (2 * t) ≤ Real.exp (-(k / n)) ^ (2 * t) := by
        gcongr
        exact Real.one_sub_le_exp_neg _
    _ = Real.exp (-2 * t / n) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
        push_cast
        ring_nf

/-- **Upper bound for the hypercube walk.** For `n ≥ 1` and `t ≥ (1/2) n log n + c n`, the distance
to stationarity satisfies `4 d(t) ^ 2 ≤ exp (exp (-2 c)) - 1`. -/
theorem four_mul_sq_tvToStationary_hypercubeWalk_le (n : ℕ) [NeZero n] {c : ℝ} {t : ℕ}
    (ht : n / 2 * Real.log n + c * n ≤ t) :
    4 * (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t ^ 2 ≤
      Real.exp (Real.exp (-2 * c)) - 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hle : Real.exp (-2 * t / n) ≤ Real.exp (-2 * c) / n := by
    rw [← Real.exp_log hn, ← Real.exp_sub, Real.exp_log hn, Real.exp_le_exp, div_le_iff₀ hn]
    linarith
  refine (four_mul_sq_tvToStationary_hypercubeWalk_le_one_add_exp_pow n t).trans ?_
  gcongr
  calc (1 + Real.exp (-2 * t / n)) ^ n ≤ (1 + Real.exp (-2 * c) / n) ^ n := by gcongr
    _ ≤ Real.exp (Real.exp (-2 * c)) :=
      Real.one_add_div_pow_le_exp (by linarith [Real.exp_pos (-2 * c)])

/-! ### The lower bound -/

/-- **Lower bound for the hypercube walk through the coordinate signs.** For `n ≥ 2`, the distance
to stationarity satisfies `d(t) ≥ 1 - 8 / (n (1 - 1/n) ^ (2 t))`. For `n = 1` and `t ≥ 1` the
denominator vanishes. -/
theorem one_sub_eight_div_le_tvToStationary_hypercubeWalk {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 - 8 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) ≤
      (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set m : ℝ := (1 - 1 / n) ^ t with hm
  have hm0 : 0 < m := pow_pos (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))) t
  set ν := (hypercubeIncrementLaw n).convolutionPower t
  set U : Measure (Fin n → ZMod 2) := uniformOn Set.univ
  -- The mean of the sum of the signs under the law of the walk and under the uniform law.
  have hν₁ (i : Fin n) : ∫ x, walsh {i} x ∂ν = m := by
    simp [ν, hm]
  have hU₁ (i : Fin n) : ∫ x, walsh {i} x ∂U = 0 := by
    simp [U]
  have hmean (ρ : Measure (Fin n → ZMod 2)) [IsProbabilityMeasure ρ] {a : ℝ}
      (h : ∀ i, ∫ x, walsh {i} x ∂ρ = a) : ∫ x, ∑ i, walsh {i} x ∂ρ = n * a := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    simp [h]
  -- The variances are at most `n`.
  have hνV := variance_sum_walsh_singleton_le ν fun i j hij ↦ by
    rw [hν₁, hν₁, integral_walsh_convolutionPower, integral_walsh_hypercubeIncrementLaw,
      card_pair hij, hm, ← mul_pow]
    have h2 : (2 : ℝ) / n ≤ 1 := (div_le_one (by linarith)).2 hn'
    gcongr
    · push_cast
      linarith
    · push_cast
      have := sq_nonneg (1 / n : ℝ)
      linear_combination this
  have hUV := variance_sum_walsh_singleton_le U fun i j _ ↦ by
    simp [U]
  rw [Fintype.card_fin] at hνV hUV
  have key := one_sub_four_mul_variance_add_div_sq_le_tvDist_div_two (μ := ν) (ν := U)
    (f := fun x ↦ ∑ i, walsh {i} x) .of_discrete .of_discrete
    (by rw [hmean ν hν₁, hmean U hU₁]; simp [hm0.ne', NeZero.ne])
  rw [hmean ν hν₁, hmean U hU₁, mul_zero, sub_zero] at key
  rw [tvToStationary_hypercubeWalk_eq]
  refine le_trans (sub_le_sub_left ?_ 1) key
  calc 4 * (Var[fun x ↦ ∑ i, walsh {i} x; ν] + Var[fun x ↦ ∑ i, walsh {i} x; U]) / (n * m) ^ 2
      ≤ 4 * (n + n) / (n * m) ^ 2 := by gcongr
    _ = 8 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) := by
      rw [mul_comm 2 t, pow_mul, ← hm]
      field_simp
      ring

/-- **Lower bound for the hypercube walk.** For `n ≥ 1` and `t ≤ (1/2) n log n - α n`, the distance
to stationarity is at least `1 - 8 exp (2 - 2 α)`. -/
theorem le_tvToStationary_hypercubeWalk (n : ℕ) [NeZero n] {α : ℝ} {t : ℕ}
    (ht : t ≤ n / 2 * Real.log n - α * n) :
    1 - 8 * Real.exp (2 - 2 * α) ≤
      (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t := by
  -- For `α ≤ 1` the left side is negative.
  rcases le_or_gt α 1 with hα | hα
  · have : 1 ≤ Real.exp (2 - 2 * α) := Real.one_le_exp (by linarith)
    linarith [Kernel.tvToStationary_nonneg
      (κ := hypercubeWalk n) (π := uniformOn Set.univ) (t := t)]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hn : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by have := NeZero.pos n; omega
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    norm_num at ht
    linarith
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine le_trans (sub_le_sub_left ?_ 1) (one_sub_eight_div_le_tvToStationary_hypercubeWalk hn t)
  -- `1 - 1/n ≥ exp (-1/(n - 1))`, since `(1 - 1/n)⁻¹ = 1 + 1/(n - 1)`.
  have hbase : Real.exp (-(1 / (n - 1))) ≤ 1 - 1 / n := by
    have h1 : (1 - 1 / n : ℝ) = (1 / (n - 1 : ℝ) + 1)⁻¹ := by field_simp; ring
    rw [h1, Real.exp_neg]
    gcongr
    exact Real.add_one_le_exp _
  have hlog : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  have hexp : 2 * α - 2 ≤ Real.log n + (2 * t : ℕ) * -(1 / (n - 1)) := by
    have h2 : 2 * (t : ℝ) ≤ (Real.log n - (2 * α - 2)) * (n - 1) := by nlinarith
    have h3 := (div_le_iff₀ hn1).2 h2
    push_cast
    rw [mul_neg, mul_one_div]
    linarith
  have hden : Real.exp (2 * α - 2) ≤ n * (1 - 1 / n : ℝ) ^ (2 * t) := by
    calc Real.exp (2 * α - 2) ≤ Real.exp (Real.log n + (2 * t : ℕ) * -(1 / (n - 1))) :=
          Real.exp_le_exp.2 hexp
      _ = n * Real.exp (-(1 / (n - 1))) ^ (2 * t) := by
          rw [Real.exp_add, Real.exp_log hn0, Real.exp_natCast_mul]
      _ ≤ n * (1 - 1 / n : ℝ) ^ (2 * t) := by gcongr
  calc 8 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) ≤ 8 / Real.exp (2 * α - 2) := by gcongr
    _ = 8 * Real.exp (2 - 2 * α) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      ring_nf

/-! ### Cutoff -/

/-- **Cutoff for the hypercube walk.** For `0 < ε < 1` the mixing time `t_mix(ε)` of the lazy random
walk on the hypercube of dimension `n` is `(1/2) n log n` up to an error of at most `C n`, where `C`
depends only on `ε`. -/
theorem mixingTime_hypercubeWalk_window {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      (⌈n / 2 * Real.log n - C * n⌉₊ : ℕ∞) ≤
          (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε ∧
        (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε ≤
          ⌈n / 2 * Real.log n + C * n⌉₊ := by
  -- The constants at which the upper bound is `4 ε ^ 2` and the lower bound is `(1 + ε) / 2`.
  set a := -(Real.log (Real.log (1 + 4 * ε ^ 2)) / 2) with ha
  set b := 1 - Real.log ((1 - ε) / 16) / 2 with hb
  refine ⟨max a b, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (hypercubeWalk 0).mixingTime (uniformOn Set.univ) ε ≤ (0 : ℕ) := by
      refine Kernel.mixingTime_le_of_tvToStationary_le ?_
      rw [Kernel.tvToStationary_zero]
      simpa [uniformOn_univ_real_singleton] using hε₀.le
    simpa using h0
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · -- Before `(1/2) n log n - C n` the distance exceeds `ε`.
    rw [Kernel.mixingTime_def]
    refine le_iInf₂ fun t ht ↦ ?_
    refine Nat.cast_le.2 (Nat.ceil_le.2 ?_)
    by_contra! hlt
    have hb' : (t : ℝ) ≤ n / 2 * Real.log n - b * n :=
      hlt.le.trans (by gcongr; exact le_max_right a b)
    have hexp : Real.exp (2 - 2 * b) = (1 - ε) / 16 := by
      have : 2 - 2 * b = Real.log ((1 - ε) / 16) := by rw [hb]; ring
      rw [this, Real.exp_log (by linarith)]
    have := le_tvToStationary_hypercubeWalk n hb'
    rw [hexp] at this
    linarith
  · -- After `(1/2) n log n + C n` the distance is at most `ε`.
    refine Kernel.mixingTime_le_of_tvToStationary_le ?_
    have ha' : n / 2 * Real.log n + a * n ≤ (⌈n / 2 * Real.log n + max a b * n⌉₊ : ℝ) :=
      le_trans (by gcongr; exact le_max_left a b) (Nat.le_ceil _)
    have hlog : 0 < Real.log (1 + 4 * ε ^ 2) := Real.log_pos (by nlinarith)
    have hexp : Real.exp (Real.exp (-2 * a)) - 1 = 4 * ε ^ 2 := by
      have : -2 * a = Real.log (Real.log (1 + 4 * ε ^ 2)) := by rw [ha]; ring
      rw [this, Real.exp_log hlog, Real.exp_log (by positivity)]
      ring
    have := four_mul_sq_tvToStationary_hypercubeWalk_le n ha'
    rw [hexp] at this
    exact le_of_sq_le_sq (by linarith) hε₀.le

end TauCeti.Probability
