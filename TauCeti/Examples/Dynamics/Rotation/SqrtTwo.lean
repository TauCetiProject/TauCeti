/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Rotation.Equidistribution
public import TauCeti.Dynamics.Rotation.Orbit
public import TauCeti.Dynamics.Rotation.ThreeGap.ContFract
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.BestApproximation
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.SqrtTwo
import TauCeti.Analysis.Real.Sqrt.DecimalBounds

/-!
# Worked example: the rotation of the circle by `√2`

The rotation of `UnitAddCircle` by `√2` is the simplest irrational rotation whose continued
fraction `[1; 2, 2, …]` is not that of the golden ratio. This file evaluates the general theory of
circle rotations at it:

* the orbit of `√2` is dense, infinite and equidistributed;
* the convergents of `√2` are `1/1, 3/2, 7/5, 17/12, 41/29, …`, with errors `√2 - 1 > 0` and
  `2√2 - 3 < 0` at the first two;
* by Lagrange's characterization the best approximations of `√2` are `1, 2, 5, 12, 29, …`, and
  `3` is not one, since `‖3√2‖ > ‖2√2‖`;
* at the convergent `7/5` (`p₂/q₂`), the error rounds to `0.0711` and the scaled error rounds
  to `0.3553`, satisfying Hurwitz's bound `5 |5√2 - 7| < 1/√5`;
* the first three points `0, √2 - 1, 2√2 - 2` cut the circle into two gaps `√2 - 1` and one gap
  `3 - 2√2`, which the continued fraction predicts from `q₁ = 2 < 3 ≤ q₂ = 5`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., ch. X–XI.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §3.
-/

public section

open Real Filter Topology TauCeti TauCeti.Rotation

namespace TauCeti.SqrtTwoRotationExamples

/-! ### The orbit -/

/-- The `ℕ`-orbit of `√2` on the unit circle is dense. -/
theorem denseRange_nsmul_sqrt_two :
    DenseRange (· • ((√2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle) :=
  AddCircle.denseRange_nsmul_coe_iff.2 (by simpa using irrational_sqrt_two)

/-- **Check.** The orbit of `√2` is infinite. -/
example : (Set.range (· • ((√2 : ℝ) : UnitAddCircle) : ℕ → UnitAddCircle)).Infinite :=
  (xor_iff_iff_not.1 (AddCircle.denseRange_nsmul_xor_finite_range _)).1 denseRange_nsmul_sqrt_two

/-- **Check.** The empirical measures of the orbit of `√2` converge to the Haar probability
measure: the orbit is equidistributed. -/
example : Tendsto (Probability.empiricalMeasure fun n : ℕ ↦ n • ((√2 : ℝ) : UnitAddCircle)) atTop
    (𝓝 (AddCircle.haarAddCircle (T := 1)).toProbabilityMeasure) :=
  tendsto_empiricalMeasure_nsmul (AddCircle.denseRange_nsmul_iff.1 denseRange_nsmul_sqrt_two)

/-! ### Convergents -/

/-- The convergents `p₁ / q₁, …, p₄ / q₄` of `√2` are `3/2, 7/5, 17/12, 41/29`. -/
theorem convDen_convNum_sqrt_two_values :
    (√2).convDen 1 = 2 ∧ (√2).convDen 2 = 5 ∧ (√2).convDen 3 = 12 ∧ (√2).convDen 4 = 29 ∧
      (√2).convNum 1 = 3 ∧ (√2).convNum 2 = 7 ∧ (√2).convNum 3 = 17 ∧ (√2).convNum 4 = 41 := by
  have q1 : ((√2).convDen 1 : ℤ) = (√2).convNum 0 + (√2).convDen 0 := convDen_sqrt_two_succ 0
  have q2 : ((√2).convDen 2 : ℤ) = (√2).convNum 1 + (√2).convDen 1 := convDen_sqrt_two_succ 1
  have q3 : ((√2).convDen 3 : ℤ) = (√2).convNum 2 + (√2).convDen 2 := convDen_sqrt_two_succ 2
  have q4 : ((√2).convDen 4 : ℤ) = (√2).convNum 3 + (√2).convDen 3 := convDen_sqrt_two_succ 3
  have p1 : (√2).convNum 1 = (√2).convNum 0 + 2 * (√2).convDen 0 := convNum_sqrt_two_succ 0
  have p2 : (√2).convNum 2 = (√2).convNum 1 + 2 * (√2).convDen 1 := convNum_sqrt_two_succ 1
  have p3 : (√2).convNum 3 = (√2).convNum 2 + 2 * (√2).convDen 2 := convNum_sqrt_two_succ 2
  have p4 : (√2).convNum 4 = (√2).convNum 3 + 2 * (√2).convDen 3 := convNum_sqrt_two_succ 3
  rw [convNum_sqrt_two_zero, convDen_zero] at q1 p1
  omega

/-- **Check.** The second convergent of `√2` is `7/5`. -/
example : (√2).convDen 2 = 5 ∧ (√2).convNum 2 = 7 := by
  obtain ⟨-, h2, -, -, -, p2, -⟩ := convDen_convNum_sqrt_two_values
  exact ⟨h2, p2⟩

/-- **Check.** The first two errors of `√2` are `√2 - 1 > 0` and `2√2 - 3 < 0`, and the second is
smaller in absolute value. -/
example : (√2).convErr 0 = √2 - 1 ∧ (√2).convErr 1 = 2 * √2 - 3 ∧ 0 < (√2).convErr 0 ∧
    (√2).convErr 1 < 0 ∧ |(√2).convErr 1| < |(√2).convErr 0| := by
  have h := irrational_sqrt_two.not_of_terminatedAt
  refine ⟨by rw [convErr_sqrt_two]; ring, ?_, (convErr_pos_iff (h 0)).2 .zero,
    (convErr_neg_iff (h 1)).2 odd_one, abs_convErr_succ_lt (h 0)⟩
  rw [convErr_sqrt_two]
  linear_combination -(sq_sqrt zero_le_two)

/-! ### Best approximations -/

/-- **Example.** Lagrange's characterization on `√2`: up to `29`, the best approximations of `√2`
are exactly `1, 2, 5, 12, 29`, the denominators `q₀, …, q₄`. A positive `q ≤ 29` puts `q √2`
strictly closer to an integer than every smaller positive denominator does if and only if `q` is
one of them. The case `q = 1 = q₀ < q₁ = 2` is the negative control: restricting the
characterization to `n ≥ 1` would exclude this best approximation. -/
example (q : ℕ) (hq : 0 < q) (hq' : q ≤ 29) :
    (∀ q' : ℕ, 0 < q' → q' < q →
        ‖((q * √2 : ℝ) : UnitAddCircle)‖ < ‖((q' * √2 : ℝ) : UnitAddCircle)‖) ↔
      q ∈ ({1, 2, 5, 12, 29} : Finset ℕ) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := convDen_convNum_sqrt_two_values
  rw [isBestApprox_iff hq]
  constructor
  · rintro ⟨n, rfl⟩
    rcases le_or_gt n 4 with hn | hn
    · interval_cases n <;> simp [convDen_zero, h1, h2, h3, h4]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
      have : (√2).convDen 4 < (√2).convDen (4 + m + 1) :=
        strictMono_convDen_succ irrational_sqrt_two (show 3 < 4 + m by omega)
      omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, convDen_zero _⟩, ⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩, ⟨4, h4⟩]

/-- **Check.** `3` is not a best approximation of `√2`: it lies strictly between the convergent
denominators `q₁ = 2` and `q₂ = 5`. -/
example : ¬∀ q : ℕ, 0 < q → q < 3 →
    ‖((3 * √2 : ℝ) : UnitAddCircle)‖ < ‖((q * √2 : ℝ) : UnitAddCircle)‖ := by
  have h := isBestApprox_iff (ξ := √2) (q := 3) (by norm_num)
  push_cast at h
  rw [h]
  rintro ⟨n, hn⟩
  obtain ⟨h1, h2, -⟩ := convDen_convNum_sqrt_two_values
  rcases le_or_gt n 1 with hn1 | hn1
  · have := monotone_convDen √2 hn1
    omega
  · have := monotone_convDen √2 (show 2 ≤ n by omega)
    omega

/-- **Check.** Explicitly, `‖2√2‖ = 3 - 2√2 = 0.17…` is smaller than `‖3√2‖ = 3√2 - 4 = 0.24…`. -/
example : ‖((2 * √2 : ℝ) : UnitAddCircle)‖ < ‖((3 * √2 : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨hlo, hhi⟩ := TauCeti.sqrt_two_bounds
  have r2 : round (2 * √2) = 3 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have r3 : round (3 * √2) = 4 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  rw [UnitAddCircle.norm_eq, UnitAddCircle.norm_eq, r2, r3, abs_of_neg (by push_cast; linarith),
    abs_of_pos (by push_cast; linarith)]
  push_cast
  nlinarith [sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]

/-! ### Hurwitz's bound -/

/-- **Check.** The convergent `7/5` of `√2` satisfies Hurwitz's bound `5 |5√2 - 7| < 1/√5`, and
the error `5√2 - 7` is below `1 / q₃ = 1/12`. -/
example : 5 * |5 * √2 - 7| < 1 / √5 ∧ 5 * √2 - 7 < 1 / 12 := by
  obtain ⟨-, h2, h3, -, -, p2, -⟩ := convDen_convNum_sqrt_two_values
  have herr : (√2).convErr 2 = 5 * √2 - 7 := by rw [convErr_def, h2, p2]; norm_num
  have hlt := abs_convErr_lt_inv_convDen_succ (irrational_sqrt_two.not_of_terminatedAt 3)
  rw [herr, h3] at hlt
  refine ⟨?_, (le_abs_self _).trans_lt (by exact_mod_cast hlt)⟩
  obtain ⟨hlo, hhi⟩ := TauCeti.sqrt_two_bounds
  have h5 := TauCeti.sqrt_five_bounds.2
  rw [lt_div_iff₀ (sqrt_pos.2 (by norm_num)), abs_of_pos (by linarith)]
  nlinarith

/-- **Check.** At `7/5`, the error `5√2 - 7` rounds to `0.0711` and the scaled error
`5 |5√2 - 7|` rounds to `0.3553`. -/
example : 0.07106 < 5 * √2 - 7 ∧ 5 * √2 - 7 < 0.07107 ∧
    0.3553 < 5 * |5 * √2 - 7| ∧ 5 * |5 * √2 - 7| < 0.35535 := by
  obtain ⟨hl, hu⟩ := TauCeti.sqrt_two_bounds
  rw [abs_of_pos (by linarith)]
  and_intros <;> linarith

/-! ### Three gaps -/

/-- For `N = 3`, between `q₁ = 2` and `q₂ = 5`, the least positive point of the orbit of `√2` is
`η⁺ = √2 - 1`, reached at index `1`, and the wrap-around gap is `η⁻ = 3 - 2√2`, behind the point
of index `2`. -/
theorem etaPos_etaNeg_returnPos_returnNeg_sqrt_two_three :
    etaPos √2 3 = √2 - 1 ∧ etaNeg √2 3 = 3 - 2 * √2 ∧ returnPos √2 3 = 1 ∧
      returnNeg √2 3 = 2 := by
  obtain ⟨h1, h2, -⟩ := convDen_convNum_sqrt_two_values
  have hk : (√2).convDen (0 + 1) < 3 := by rw [h1]; norm_num
  have hN : 3 ≤ (√2).convDen (0 + 2) := by rw [h2]; norm_num
  have hm : (3 - 1 - (√2).convDen 0) / (√2).convDen (0 + 1) = 0 := by rw [h1, convDen_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [etaPos_eq_abs_convErr_sub_mul_of_even hk hN .zero, hm, abs_convErr_sqrt_two]
    norm_num
  · rw [etaNeg_eq_abs_convErr_succ_of_even hk hN .zero, abs_convErr_sqrt_two]
    linear_combination sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  · rw [returnPos_eq_convDen_add_mul_of_even hk hN .zero, hm, convDen_zero, zero_mul, add_zero]
  · rw [returnNeg_eq_convDen_succ_of_even hk hN .zero, h1]

/-- **Check.** The first three points `0, √2 - 1, 2√2 - 2` of the orbit of `√2` cut the circle
into two gaps `√2 - 1` and one gap `3 - 2√2`; the third length `η⁺ + η⁻ = 2 - √2` does not
occur. -/
example : gaps √2 3 = {√2 - 1, √2 - 1, 3 - 2 * √2} := by
  obtain ⟨hpos, hneg, hrpos, hrneg⟩ := etaPos_etaNeg_returnPos_returnNeg_sqrt_two_three
  have hcard := card_orbitFract_of_irrational irrational_sqrt_two 3
  rw [gaps_eq_replicate_add (by rw [hcard]; norm_num), hcard, hpos, hneg, hrpos, hrneg]
  simp [Multiset.replicate_succ]

/-- **Check.** For `N = 2 ≤ q₁`, the gaps are among `{√2} = √2 - 1`, `1 - {√2} = 2 - √2` and
their sum `1`. -/
example : (gaps √2 2).toFinset ⊆ {√2 - 1, 2 - √2, 1} := by
  have h := gaps_toFinset_subset_of_le_convDen_one (α := √2) (N := 2)
    (by rw [convDen_convNum_sqrt_two_values.1])
  have e : 1 - ((2 - 1 : ℕ) : ℝ) * (√2 - 1) = 2 - √2 := by norm_num; ring
  rwa [fract_sqrt_two, e, show 2 - √2 + (√2 - 1) = 1 by ring] at h

end TauCeti.SqrtTwoRotationExamples
