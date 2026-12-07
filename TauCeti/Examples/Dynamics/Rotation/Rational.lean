/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Rotation.Equidistribution
public import TauCeti.Dynamics.Rotation.Orbit
public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# Worked examples: rotations by rational amounts

These examples evaluate the general theory of circle rotations, of convergents and of the
three-gap theorem at rational test values, where orbits are finite and continued fractions
terminate. Several of them are negative controls: they show that a hypothesis of a general theorem
cannot be dropped.

* The orbit of `1/2`. Its multiples `n • (1/2)` depend only on the parity of `n`, so the orbit is
  the two points `0` and `1/2`; the beats of period `3/2` against a cycle of length `1` fall on the
  same two points. The orbit is finite, not dense and not equidistributed, although its Weyl sums
  at every odd frequency average to `0`, as they would for the Haar measure.
* The orbit of `0` is the single point `0`, and it is not equidistributed either.
* The continued fraction of `1/2`. Its convergent denominators are `1, 2, 2, 2, …` and its
  convergent errors `1/2, 0, 0, …`. So the strict monotonicity of the convergent denominators,
  the Fibonacci lower bound on them, the strict bound `|qₙ ξ - pₙ| < 1 / qₙ₊₁` and the strict
  decrease of the errors all fail at `ξ = 1/2`. So the irrationality hypotheses of the first two
  and the non-termination hypotheses of the last two are needed.
* Three-gap computations. For `α = 1/3` and `N = 5` there are three points and the three gaps are
  all `1/3`. For `α = 2/5` and `N = 4` the least positive point and the wrap-around gap are both
  `1/5`, and the gaps are `1/5` three times and `2/5` once. For `α = 0` and `N = 3` there is one
  point and a single gap `1`.

## References

* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Wiley 1974, Ch. 1 §2.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*, Enseign.
  Math. 44 (1998), §3.
-/

public section

open Filter MeasureTheory Finset
open scoped Topology

namespace TauCeti.RotationRationalExamples

open TauCeti.Rotation

/-! ### The orbit of `1/2` -/

/-- The point `1/2` of the circle has additive order `2`. -/
theorem addOrderOf_half : addOrderOf ((1 / 2 : ℝ) : UnitAddCircle) = 2 :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) two_pos

/-- Two multiples of `1/2` agree exactly when the multipliers have the same parity. -/
example (n m : ℕ) :
    n • ((1 / 2 : ℝ) : UnitAddCircle) = m • ((1 / 2 : ℝ) : UnitAddCircle) ↔ n ≡ m [MOD 2] := by
  rw [nsmul_eq_nsmul_iff_modEq, addOrderOf_half]

/-- The orbit of `1/2` is the two points `0` and `1/2`. -/
theorem range_nsmul_half :
    Set.range (· • ((1 / 2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle) =
      {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    rw [← mod_addOrderOf_nsmul, addOrderOf_half]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  · rintro (rfl | rfl)
    exacts [⟨0, zero_nsmul _⟩, ⟨1, one_nsmul _⟩]

/-- The orbit of `1/2` has exactly two points. -/
example : (Set.range (· • ((1 / 2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle)).ncard = 2 := by
  have h := AddCircle.ncard_range_nsmul_coe_rat (p := (1 : ℝ)) (1 / 2 : ℚ)
  norm_num at h
  exact h

/-- The orbit of `1/2` is not dense. -/
example : ¬DenseRange (· • ((1 / 2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle) := by
  rw [AddCircle.denseRange_nsmul_iff, addOrderOf_half]
  exact two_ne_zero

/-- The beats of period `3/2` against a cycle of length `1` fall only on `0` and `1/2`. -/
example :
    Set.range (· • ((3 / 2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle) =
      {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  have h : ((3 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, AddCircle.coe_add_period]
  rw [h, range_nsmul_half]

/-- The orbit of `1/2` is not equidistributed. -/
example :
    ¬Tendsto (Probability.empiricalMeasure (fun n : ℕ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle)))
      atTop (𝓝 (AddCircle.haarAddCircle (T := 1)).toProbabilityMeasure) := by
  rw [tendsto_empiricalMeasure_nsmul_iff, addOrderOf_half]
  exact two_ne_zero

/-- At an odd frequency `k`, the character `fourier k` takes the value `(-1) ^ n` at `n • (1/2)`. -/
theorem fourier_nsmul_half {k : ℤ} (hk : Odd k) (n : ℕ) :
    AddCircle.fourier k (n • ((1 / 2 : ℝ) : UnitAddCircle)) = (-1 : ℂ) ^ n := by
  rw [AddCircle.fourier_apply, ← natCast_zsmul, smul_smul, ← AddCircle.fourier_apply,
    fourier_coe_half_period one_ne_zero, zpow_mul, hk.neg_one_zpow, zpow_natCast]

/-- **The Weyl sums of `1/2` at odd frequencies vanish on average.** At every odd frequency `k`,
the averages of `fourier k` over the first points of the orbit of `1/2` tend to `0`, the Haar
integral of `fourier k`, although the orbit is not equidistributed: the even frequencies detect
the difference. -/
theorem tendsto_integral_fourier_empiricalMeasure_nsmul_half {k : ℤ} (hk : Odd k) :
    Tendsto (fun N : ℕ ↦ ∫ z, AddCircle.fourier k z ∂(Probability.empiricalMeasure
      (fun n : ℕ ↦ n • ((1 / 2 : ℝ) : UnitAddCircle)) N : Measure UnitAddCircle)) atTop
      (𝓝 0) := by
  have hsum (N : ℕ) : ‖∑ n ∈ range (N + 1), (-1 : ℂ) ^ n‖ ≤ 1 := by
    rw [geom_sum_eq (by norm_num), norm_div]
    have : ‖(-1 : ℂ) ^ (N + 1) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
    rw [h2]
    linarith
  refine squeeze_zero_norm (fun N ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [Probability.integral_empiricalMeasure (AddCircle.fourier k).continuous.stronglyMeasurable,
    norm_smul, norm_inv, Real.norm_natCast]
  simp only [fourier_nsmul_half hk]
  rw [div_eq_inv_mul, ← Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_left (hsum N) (by positivity)

/-! ### The orbit of `0` -/

/-- The orbit of `0` is the single point `0`. -/
example : Set.range (· • (0 : UnitAddCircle) : ℕ → UnitAddCircle) = {0} := by
  simp

/-- The orbit of `0` is not dense. -/
example : ¬DenseRange (· • (0 : UnitAddCircle) : ℕ → UnitAddCircle) := by
  rw [AddCircle.denseRange_nsmul_iff, addOrderOf_zero]
  exact one_ne_zero

/-- The orbit of `0` is not equidistributed: its empirical measures are all the Dirac mass at `0`.
-/
example :
    ¬Tendsto (Probability.empiricalMeasure (fun n : ℕ ↦ n • (0 : UnitAddCircle)))
      atTop (𝓝 (AddCircle.haarAddCircle (T := 1)).toProbabilityMeasure) := by
  rw [tendsto_empiricalMeasure_nsmul_iff, addOrderOf_zero]
  exact one_ne_zero

/-! ### The continued fraction of `1/2` -/

/-- Every convergent of `1/2` after the zeroth is `1/2` itself. -/
theorem convergent_half_succ (n : ℕ) : (1 / 2 : ℝ).convergent (n + 1) = 1 / 2 := by
  have hfloor : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
  have hfract : (Int.fract (1 / 2 : ℝ))⁻¹ = ((2 : ℤ) : ℝ) := by
    rw [Int.fract, hfloor]
    norm_num
  rw [Real.convergent_succ, hfloor, hfract, Real.convergent_of_int]
  norm_num

/-- The convergent denominators of `1/2` after the zeroth are all `2`. -/
theorem convDen_half_succ (n : ℕ) : (1 / 2 : ℝ).convDen (n + 1) = 2 := by
  rw [Real.convDen_def, convergent_half_succ]
  norm_num

/-- The convergent numerators of `1/2` after the zeroth are all `1`. -/
theorem convNum_half_succ (n : ℕ) : (1 / 2 : ℝ).convNum (n + 1) = 1 := by
  rw [Real.convNum_def, convergent_half_succ]
  norm_num

/-- The zeroth convergent error of `1/2` is `1/2`. -/
theorem convErr_half_zero : (1 / 2 : ℝ).convErr 0 = 1 / 2 := by
  rw [Real.convErr_def, Real.convDen_zero, Real.convNum_zero]
  norm_num [Int.floor_eq_iff]

/-- The convergent errors of `1/2` after the zeroth vanish. -/
theorem convErr_half_succ (n : ℕ) : (1 / 2 : ℝ).convErr (n + 1) = 0 := by
  rw [Real.convErr_def, convDen_half_succ, convNum_half_succ]
  norm_num

/-- The convergent denominators of `1/2` are not strictly increasing from index `1`, as they are for
irrational numbers (`Real.strictMono_convDen_succ`). -/
example : ¬StrictMono fun n ↦ (1 / 2 : ℝ).convDen (n + 1) := fun h ↦ by
  have h01 : (1 / 2 : ℝ).convDen (0 + 1) < (1 / 2 : ℝ).convDen (1 + 1) := h (zero_lt_one' ℕ)
  rw [convDen_half_succ, convDen_half_succ] at h01
  exact lt_irrefl _ h01

/-- The Fibonacci lower bound `Nat.fib (n + 1) ≤ qₙ` of an irrational number
(`Real.fib_succ_le_den_convergent`) fails for `1/2` at `n = 3`. -/
example : (1 / 2 : ℝ).convDen 3 < Nat.fib 4 := by
  rw [convDen_half_succ]
  decide

/-- The strict bound `|qₙ ξ - pₙ| < 1 / qₙ₊₁` (`Real.abs_convErr_lt_inv_convDen_succ`) fails for
`1/2` at `n = 0`, where both sides are `1/2`. -/
example : |(1 / 2 : ℝ).convErr 0| = 1 / (1 / 2 : ℝ).convDen 1 := by
  rw [convErr_half_zero, convDen_half_succ]
  norm_num

/-- The strict decrease of the convergent errors (`Real.abs_convErr_succ_lt`) fails for `1/2` at
`n = 1`, where both errors vanish. -/
example : ¬|(1 / 2 : ℝ).convErr 2| < |(1 / 2 : ℝ).convErr 1| := by
  rw [convErr_half_succ, convErr_half_succ]
  exact lt_irrefl _

/-! ### Three-gap computations -/

/-- For `α = 1/3` and `N = 5` there are `min 5 3 = 3` points. -/
theorem card_orbitFract_third : #(orbitFract (1 / 3) 5) = 3 := by
  have h := card_orbitFract_ratCast (1 / 3 : ℚ) 5
  norm_num at h
  exact h

/-- For `α = 1/3` and `N = 5`, the three gaps are all `1/3`. -/
example : gaps (1 / 3) 5 = Multiset.replicate 3 (1 / 3) := by
  rw [← gaps_card_orbitFract, card_orbitFract_third]
  have hcard : #(orbitFract (1 / 3 : ℝ) 3) = 3 := by
    rw [← card_orbitFract_third, orbitFract_card_orbitFract]
  have hpos : etaPos (1 / 3) 3 = 1 / 3 :=
    etaPos_eq_of_forall_le (n₀ := 1) (by norm_num) (by norm_num [Int.fract_eq_iff])
      (by norm_num) fun n hn hn3 ↦ by
        interval_cases n <;> norm_num [Int.fract_eq_iff]
  have hneg : etaNeg (1 / 3) 3 = 1 / 3 :=
    etaNeg_eq_of_forall_le (n₀ := 2) (by norm_num) (by norm_num [Int.fract_eq_iff])
      fun n hn3 ↦ by
        interval_cases n <;> norm_num [Int.fract_eq_iff]
  have hrpos : returnPos (1 / 3) 3 = 1 :=
    ((eq_returnPos_iff (by omega)).2 (by norm_num [hpos, Int.fract_eq_iff])).symm
  have hrneg : returnNeg (1 / 3) 3 = 2 :=
    ((eq_returnNeg_iff (by omega)).2 (by norm_num [hneg, Int.fract_eq_iff])).symm
  rw [gaps_eq_replicate_add (by omega), hcard, hpos, hneg, hrpos, hrneg]
  simp

/-- For `α = 2/5` and `N = 4` the least positive point is `η⁺ = 1/5`, the point of index `3`. -/
theorem etaPos_twoFifths : etaPos (2 / 5) 4 = 1 / 5 :=
  etaPos_eq_of_forall_le (n₀ := 3) (by norm_num) (by norm_num [Int.fract_eq_iff]) (by norm_num)
    fun n hn hn4 ↦ by interval_cases n <;> norm_num [Int.fract_eq_iff]

/-- For `α = 2/5` and `N = 4` the wrap-around gap from the largest point `4/5` is `η⁻ = 1/5`, the
same length as `η⁺`. -/
theorem etaNeg_twoFifths : etaNeg (2 / 5) 4 = 1 / 5 :=
  etaNeg_eq_of_forall_le (n₀ := 2) (by norm_num) (by norm_num [Int.fract_eq_iff])
    fun n hn4 ↦ by interval_cases n <;> norm_num [Int.fract_eq_iff]

/-- For `α = 2/5` and `N = 4`, the points `0, 2/5, 4/5, 1/5` cut the circle into gaps `1/5`,
`1/5`, `2/5` and `1/5`. -/
theorem gaps_twoFifths : gaps (2 / 5) 4 = {1 / 5, 1 / 5, 2 / 5, 1 / 5} := by
  have hcard : #(orbitFract (2 / 5 : ℝ) 4) = 4 := by
    have h := card_orbitFract_ratCast (2 / 5 : ℚ) 4
    norm_num at h
    exact h
  have hrpos : returnPos (2 / 5) 4 = 3 :=
    ((eq_returnPos_iff (by omega)).2 (by norm_num [etaPos_twoFifths, Int.fract_eq_iff])).symm
  have hrneg : returnNeg (2 / 5) 4 = 2 :=
    ((eq_returnNeg_iff (by omega)).2 (by norm_num [etaNeg_twoFifths, Int.fract_eq_iff])).symm
  rw [gaps_eq_replicate_add (by omega), hcard, etaPos_twoFifths, etaNeg_twoFifths, hrpos, hrneg]
  norm_num [Multiset.replicate_succ]
  exact Multiset.pair_comm _ _

/-- For `α = 2/5` and `N = 4` there are two gap lengths, `1/5` and `2/5`. -/
example : (gaps (2 / 5) 4).toFinset = {1 / 5, 2 / 5} := by
  rw [gaps_twoFifths]
  ext x
  simp only [Multiset.insert_eq_cons, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_singleton, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- For `α = 0` and `N = 3` there is a single point. -/
theorem card_orbitFract_zero_three : #(orbitFract 0 3) = 1 := by
  simpa using card_orbitFract_ratCast 0 3

/-- For `α = 0` and `N = 3` there is a single gap, of length `1`. -/
example : gaps 0 3 = {1} := by
  rw [← gaps_card_orbitFract, card_orbitFract_zero_three, gaps_one]

end TauCeti.RotationRationalExamples
