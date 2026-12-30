/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.Fourier.BooleanCube.Walsh
public import TauCeti.Data.ZMod.Two
public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Analysis.Asymptotics.NatCeil
import TauCeti.Analysis.SpecialFunctions.Exp.BinomialApproximation
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Exp.OneAddExpNegPow
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.FiniteGroup.BooleanCube
import TauCeti.Probability.MarkovChain.Mixing.Window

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
* `TauCeti.Probability.exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil_of_exp`: bounds of
  this shape on `d(t)`, for any family of chains, give bounds on the mixing times.
* `TauCeti.Probability.mixingTime_hypercubeWalk_window`: **cutoff**: for `0 < ε < 1` the mixing time
  `t_mix(ε)` is `(1/2) n log n` up to a bounded multiple of `n`.
* `TauCeti.Probability.isEquivalent_mixingTime_hypercubeWalk`: consequently `t_mix(ε)` is asymptotic
  to `(1/2) n log n`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Proposition 7.14, Example 12.19 and
  Theorem 18.3.
* P. Diaconis, *Group representations in probability and statistics*, IMS Lecture Notes 11
  (1988), Chapter 3.
-/

public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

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
  have h := four_mul_sq_tvDist_div_two_le_sum_choose_mul_sq
    ((hypercubeIncrementLaw n).convolutionPower t) (f := fun k ↦ (1 - k / n) ^ t)
    fun S _ ↦ by simp
  simpa only [tvToStationary_hypercubeWalk_eq, Fintype.card_fin, ← pow_mul'] using h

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
  have hs : Real.log n + 2 * c ≤ 2 * t / n := by
    rw [le_div_iff₀ hn]
    linarith
  refine (four_mul_sq_tvToStationary_hypercubeWalk_le_one_add_exp_pow n t).trans ?_
  simpa only [neg_mul, neg_div, sub_le_sub_iff_right] using
    Real.one_add_exp_neg_pow_le_exp_exp_neg hs

/-! ### The lower bound -/

/-- **Lower bound for the hypercube walk through the coordinate signs.** For `n ≥ 2`, the distance
to stationarity satisfies `d(t) ≥ 1 - 8 / (n (1 - 1/n) ^ (2 t))`. For `n = 1` and `t ≥ 1` the
denominator vanishes. -/
theorem one_sub_eight_div_le_tvToStationary_hypercubeWalk {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 - 8 / (n * (1 - 1 / n : ℝ) ^ (2 * t)) ≤
      (hypercubeWalk n).tvToStationary (uniformOn Set.univ) t := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (1 - 1 / n : ℝ) ^ t ≠ 0 :=
    (pow_pos (sub_pos.2 ((div_lt_one (by linarith)).2 (by linarith))) t).ne'
  have h := one_sub_eight_div_le_tvDist_uniformOn_div_two
    ((hypercubeIncrementLaw n).convolutionPower t) hm (fun i ↦ by simp) fun i j hij ↦ by
      rw [integral_walsh_convolutionPower, integral_walsh_hypercubeIncrementLaw, card_pair hij,
        ← pow_mul, mul_comm t, pow_mul]
      have h2 : (2 : ℝ) / n ≤ 1 := (div_le_one (by linarith)).2 hn'
      gcongr
      · push_cast
        linarith
      · push_cast
        have := sq_nonneg (1 / n : ℝ)
        linear_combination this
  simpa only [tvToStationary_hypercubeWalk_eq, Fintype.card_fin, ← pow_mul'] using h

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
  rw [div_eq_mul_inv]
  gcongr
  refine Real.inv_mul_one_sub_pow_le_exp ((div_lt_one hn0).2 (by linarith)) ?_
  have hrate : ((2 * t : ℕ) * (1 / n / (1 - 1 / n)) : ℝ) = 2 * t / (n - 1) := by
    push_cast
    field_simp
  have hlog : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hn0
  rw [hrate, div_le_iff₀ hn1]
  nlinarith

/-! ### Cutoff -/

/-- **From exponential bounds on the distance to bounds on the mixing times.** Let `b > 0` be a
constant, the same for all `i`. Suppose that for all `c` and `i` the distance `d(t)` of the `i`-th
chain to its reference measure satisfies `4 d(t) ^ 2 ≤ exp (exp (-(b c))) - 1` for
`t ≥ a i + c * w i` and `d(t) ≥ 1 - 8 exp (2 - b c)` for `t ≤ a i - c * w i`. Then for every
`0 < ε < 1` there is a constant `C`, which does not depend on `i`, with
`⌈a i - C * w i⌉₊ ≤ t_mix(ε) ≤ ⌈a i + C * w i⌉₊`. The lazy walk on the hypercube has `b = 2`, and
the nearest-neighbour walk has `b = 4`. -/
theorem exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil_of_exp {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {κ : ∀ i, Kernel (α i) (α i)} {π : ∀ i, Measure (α i)}
    {a w : ι → ℝ} {b : ℝ} (hb : 0 < b)
    (hupper : ∀ c i (t : ℕ), a i + c * w i ≤ t →
      4 * (κ i).tvToStationary (π i) t ^ 2 ≤ Real.exp (Real.exp (-(b * c))) - 1)
    (hlower : ∀ c i (t : ℕ), t ≤ a i - c * w i →
      1 - 8 * Real.exp (2 - b * c) ≤ (κ i).tvToStationary (π i) t)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ i, (⌈a i - C * w i⌉₊ : ℕ∞) ≤ (κ i).mixingTime (π i) ε ∧
      (κ i).mixingTime (π i) ε ≤ ⌈a i + C * w i⌉₊ := by
  have hexp : Tendsto (fun c : ℝ ↦ Real.exp (-(b * c))) atTop (𝓝 0) := by
    simpa using Real.tendsto_const_mul_exp_neg_mul_atTop 1 hb
  have hu : Tendsto (fun c : ℝ ↦ √(Real.exp (Real.exp (-(b * c))) - 1) / 2) atTop (𝓝 0) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ √(Real.exp x - 1) / 2).tendsto' 0 0 (by simp)).comp hexp
  have hl : Tendsto (fun c : ℝ ↦ 1 - 8 * Real.exp (2 - b * c)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg, Real.exp_add, mul_assoc] using
      (hexp.const_mul (8 * Real.exp 2)).const_sub 1
  refine Kernel.exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil hu hl
    (.of_forall fun c i t ht ↦ ?_) (.of_forall hlower) hε₀ hε₁
  rw [le_div_iff₀ two_pos]
  refine Real.le_sqrt_of_sq_le ?_
  linarith [hupper c i t ht]

/-- **Cutoff for the hypercube walk.** For `0 < ε < 1` the mixing time `t_mix(ε)` of the lazy random
walk on the hypercube of dimension `n` is `(1/2) n log n` up to an error of at most `C n`, where `C`
depends only on `ε`. -/
theorem mixingTime_hypercubeWalk_window {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      (⌈n / 2 * Real.log n - C * n⌉₊ : ℕ∞) ≤
          (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε ∧
        (hypercubeWalk n).mixingTime (uniformOn Set.univ) ε ≤
          ⌈n / 2 * Real.log n + C * n⌉₊ := by
  obtain ⟨C, hC⟩ := exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil_of_exp
    (ι := {n : ℕ // n ≠ 0}) (κ := fun n ↦ hypercubeWalk n) (π := fun _ ↦ uniformOn Set.univ)
    (a := fun n ↦ n / 2 * Real.log n) (w := fun n ↦ n) two_pos
    (fun c ⟨n, hn⟩ t ht ↦ by
      have : NeZero n := ⟨hn⟩
      simpa only [neg_mul] using four_mul_sq_tvToStationary_hypercubeWalk_le n ht)
    (fun c ⟨n, hn⟩ t ht ↦ by
      have : NeZero n := ⟨hn⟩
      exact le_tvToStationary_hypercubeWalk n ht) hε₀ hε₁
  refine ⟨C, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (hypercubeWalk 0).mixingTime (uniformOn Set.univ) ε ≤ (0 : ℕ) := by
      refine Kernel.mixingTime_le_of_tvToStationary_le ?_
      rw [Kernel.tvToStationary_zero]
      simpa [uniformOn_univ_real_singleton] using hε₀.le
    simpa using h0
  · exact hC ⟨n, hn⟩

/-- **The mixing time of the hypercube walk is asymptotic to `(1/2) n log n`**, for every
`0 < ε < 1`. -/
theorem isEquivalent_mixingTime_hypercubeWalk {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (fun n : ℕ ↦ (((hypercubeWalk n).mixingTime (uniformOn Set.univ) ε).toNat : ℝ)) ~[atTop]
      fun n ↦ n / 2 * Real.log n := by
  obtain ⟨C, hC⟩ := mixingTime_hypercubeWalk_window hε₀ hε₁
  exact isEquivalent_toNat_div_mul_log tendsto_natCast_atTop_atTop two_pos
    (.of_forall fun n ↦ (hC n).1) (.of_forall fun n ↦ (hC n).2)

end TauCeti.Probability
