/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.SumConditioning
public import TauCeti.Probability.GaltonWatson.TiltedLaw.Basic
import TauCeti.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.Analysis.Analytic.ENNRealSeries
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ConditionalProbability

/-!
# Weighted allocations of balls in boxes

Let `w : ℕ → ℝ≥0∞` be a weight sequence. An allocation of `b` balls in `n` boxes is a word
`y : Fin n → ℕ` of sum `b`, and its weight is `∏ i, w (y i)`. The law `allocationLaw w n b` gives
each allocation a mass proportional to its weight, and `allocationZ w n b` is the normalizer. The
number `n` of boxes comes before the number `b` of balls.

The law only depends on the weights up to a tilt `k ↦ c * q ^ k * w k` with `c` and `q` finite and
nonzero. When the generating series `∑ w_k s^k` is finite at some `s ≠ 0`, the law is the product
measure with factors `TauCeti.Probability.tiltedLaw w s` conditioned on total `b`. This identity
also covers the zero measure, including impossible totals. The allocation law is defined even
when the generating series is infinite at every nonzero parameter.

## Main definitions

* `TauCeti.Condensation.allocationZ w n b`: the sum of the weights of the allocations of `b` balls
  in `n` boxes.
* `TauCeti.Condensation.allocationLaw w n b`: the normalized law on allocations. It is the zero
  measure when `allocationZ w n b` is `0` or `∞`.

## Main statements

* `TauCeti.Condensation.allocationZ_ne_top`: the normalizer is finite when the weights
  `w 0, …, w b` are finite.
* `TauCeti.Condensation.allocationLaw_singleton`: the atom formula.
* `TauCeti.Condensation.lintegral_allocationLaw` and `TauCeti.Condensation.integral_allocationLaw`:
  integrals against the law as normalized weighted sums over the allocations.
* `TauCeti.Condensation.isProbabilityMeasure_allocationLaw_iff` and
  `TauCeti.Condensation.allocationLaw_eq_zero_iff`: `allocationLaw w n b` is a probability measure
  when its normalizer is neither `0` nor `∞`, and the zero measure otherwise.
* `TauCeti.Condensation.allocationLaw_map_piCongrLeft`: exchangeability of the boxes.
* `TauCeti.Condensation.allocationLaw_tilt`: invariance under a tilt with finite, nonzero factors
  `c` and `q`.
* `MeasureTheory.Measure.sumCond_eq_allocationLaw`: the product measure of any `μ` on `ℕ`,
  conditioned on the total, is the allocation with weights `k ↦ μ {k}`.
* `TauCeti.Condensation.allocationLaw_eq_sumCond_sum_smul_dirac`: the allocation law as the product
  measure of the weight measure `∑ w_k δ_k`, conditioned on the total.
* `TauCeti.Condensation.allocationLaw_eq_cond`: conditioning a product of tilted laws gives the
  allocation law when the generating series is finite at the nonzero tilt parameter.

## References

* The interface follows `TauCeti.PlaneTree.simplyGeneratedLaw` for weighted trees.
* S. Janson, *Simply generated trees, conditioned Galton-Watson trees, random allocations and
  condensation*, Probability Surveys **9** (2012), pp. 103-252, equations (11.2)-(11.10),
  pp. 136-137.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Condensation

/-! ### The normalizer -/

/-- The normalizer `Z(n, b)` of the weighted allocations of `b` balls in `n` boxes: the sum of the
weights `∏ i, w (y i)` over the words `y` of length `n` and sum `b`. -/
noncomputable def allocationZ (w : ℕ → ℝ≥0∞) (n b : ℕ) : ℝ≥0∞ :=
  ∑ y ∈ Finset.Nat.antidiagonalTuple n b, ∏ i, w (y i)

/-- The defining formula of `allocationZ`. -/
theorem allocationZ_def (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    allocationZ w n b = ∑ y ∈ Finset.Nat.antidiagonalTuple n b, ∏ i, w (y i) := (rfl)

/-- The normalizer as a series over the subtype of the words of sum `b`. -/
theorem allocationZ_eq_tsum (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    allocationZ w n b = ∑' y : {y : Fin n → ℕ // ∑ i, y i = b}, ∏ i, w (y.val i) := by
  rw [allocationZ_def, ← Finset.tsum_subtype (Finset.Nat.antidiagonalTuple n b)
    (fun y ↦ ∏ i, w (y i))]
  exact tsum_congr_subtype (fun y : Fin n → ℕ ↦ ∏ i, w (y i))
    fun _ ↦ Finset.Nat.mem_antidiagonalTuple

/-- With no boxes, the normalizer is `1` for no balls and `0` otherwise. -/
@[simp]
theorem allocationZ_zero (w : ℕ → ℝ≥0∞) (b : ℕ) :
    allocationZ w 0 b = if b = 0 then 1 else 0 := by
  cases b <;> simp [allocationZ_def]

/-- With one box, the normalizer is the weight of the number of balls. -/
@[simp]
theorem allocationZ_one (w : ℕ → ℝ≥0∞) (b : ℕ) : allocationZ w 1 b = w b := by
  rw [allocationZ_def, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
  simp

/-- The normalizer vanishes exactly when every allocation has a box of weight `0`. -/
theorem allocationZ_eq_zero_iff {w : ℕ → ℝ≥0∞} {n b : ℕ} :
    allocationZ w n b = 0 ↔ ∀ y : Fin n → ℕ, ∑ i, y i = b → ∃ i, w (y i) = 0 := by
  simp only [allocationZ_def, Finset.sum_eq_zero_iff, Finset.Nat.mem_antidiagonalTuple,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]

/-- The normalizer is finite when the weights `w 0, …, w b` are finite, since a box contains at most
`b` balls. -/
theorem allocationZ_ne_top {w : ℕ → ℝ≥0∞} {b : ℕ} (hw : ∀ k ≤ b, w k ≠ ∞) (n : ℕ) :
    allocationZ w n b ≠ ∞ := by
  rw [allocationZ_def, ENNReal.sum_ne_top]
  intro y hy
  exact ENNReal.prod_ne_top fun i _ ↦
    hw (y i) ((Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans_eq
      (Finset.Nat.mem_antidiagonalTuple.mp hy))

/-- With no balls, the only allocation puts zero in every box, including when there are no boxes. -/
@[simp]
theorem allocationZ_zero_right (w : ℕ → ℝ≥0∞) (n : ℕ) : allocationZ w n 0 = w 0 ^ n := by
  simp [allocationZ_def, Finset.Nat.antidiagonalTuple_zero_right]

/-- Tilting the weights by `c * q ^ k` multiplies the normalizer by `c ^ n * q ^ b`: one factor `c`
for each box and one factor `q` for each ball. No hypothesis on `c` or `q` is needed. -/
theorem allocationZ_tilt (w : ℕ → ℝ≥0∞) (c q : ℝ≥0∞) (n b : ℕ) :
    allocationZ (fun k ↦ c * q ^ k * w k) n b = c ^ n * q ^ b * allocationZ w n b := by
  rw [allocationZ_def, allocationZ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.prod_const_mul_pow_mul, Finset.card_univ, Fintype.card_fin,
    Finset.Nat.mem_antidiagonalTuple.mp hy]

/-- Under the product measure of `n` copies of any measure `μ` on `ℕ`, the mass of the words of
sum `b` is the normalizer for the weights `k ↦ μ {k}`. -/
theorem _root_.MeasureTheory.Measure.wordLaw_setOf_sum_eq (μ : Measure ℕ) (n b : ℕ) :
    wordLaw μ n {y | ∑ i, y i = b} = allocationZ (fun k ↦ μ {k}) n b := by
  have hset : {y : Fin n → ℕ | ∑ i, y i = b} =
      (Finset.Nat.antidiagonalTuple n b : Set (Fin n → ℕ)) :=
    Set.ext fun y ↦ Finset.Nat.mem_antidiagonalTuple.symm
  rw [hset, allocationZ_def, ← MeasureTheory.sum_measure_singleton (μ := wordLaw μ n)]
  exact Finset.sum_congr rfl fun y _ ↦ TauCeti.pi_singleton (fun _ : Fin n ↦ μ) y

/-! ### The law -/

/-- The law of the weighted allocation of `b` balls in `n` boxes: the words `y` of length `n` and
sum `b` have mass `(∏ i, w (y i)) / allocationZ w n b`, and the other words have mass `0`. It is the
zero measure when `allocationZ w n b` is `0` or `∞`. -/
noncomputable def allocationLaw (w : ℕ → ℝ≥0∞) (n b : ℕ) : Measure (Fin n → ℕ) :=
  (allocationZ w n b)⁻¹ •
    ∑ y ∈ Finset.Nat.antidiagonalTuple n b, (∏ i, w (y i)) • Measure.dirac y

/-- The defining formula of `allocationLaw`. -/
theorem allocationLaw_def (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    allocationLaw w n b =
      (allocationZ w n b)⁻¹ •
        ∑ y ∈ Finset.Nat.antidiagonalTuple n b, (∏ i, w (y i)) • Measure.dirac y := (rfl)

/-- The mass of a set `s` of words is the sum of the weights of the allocations in `s`, divided by
the normalizer. -/
theorem allocationLaw_apply (w : ℕ → ℝ≥0∞) (n b : ℕ) (s : Set (Fin n → ℕ)) :
    allocationLaw w n b s =
      (∑ y ∈ Finset.Nat.antidiagonalTuple n b, s.indicator (fun y ↦ ∏ i, w (y i)) y) /
        allocationZ w n b := by
  rw [allocationLaw_def, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply, ENNReal.div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Set.indicator_mul_right s (fun y ↦ ∏ i, w (y i)) 1]
  simp

/-- The atom formula: a word `y` of sum `b` has mass `(∏ i, w (y i)) / allocationZ w n b`, and the
other words have mass `0`. When `allocationZ w n b` is `0` or `∞`, both sides are `0`. -/
@[simp]
theorem allocationLaw_singleton (w : ℕ → ℝ≥0∞) (n b : ℕ) (y : Fin n → ℕ) :
    allocationLaw w n b {y} =
      if ∑ i, y i = b then (∏ i, w (y i)) / allocationZ w n b else 0 := by
  classical
  rw [allocationLaw_apply]
  simp only [Set.indicator_singleton, Finset.sum_pi_single', Finset.Nat.mem_antidiagonalTuple,
    ite_div, ENNReal.zero_div]

/-- The integral of `f` against the allocation law is the sum of `f y * ∏ i, w (y i)` over the
words `y` of sum `b`, divided by the normalizer. -/
theorem lintegral_allocationLaw (w : ℕ → ℝ≥0∞) (n b : ℕ) (f : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ y, f y ∂allocationLaw w n b =
      (∑ y ∈ Finset.Nat.antidiagonalTuple n b, f y * ∏ i, w (y i)) / allocationZ w n b := by
  rw [allocationLaw_def, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul,
    ENNReal.div_eq_inv_mul]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- The Bochner integral of `f` against the allocation law is the sum of `(∏ i, w (y i)) • f y` over
the words `y` of sum `b`, divided by the normalizer, with the weights and the normalizer taken in
`ℝ`. Both sides vanish when `allocationZ w n b` is `0` or `∞`. -/
theorem integral_allocationLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (w : ℕ → ℝ≥0∞) (n b : ℕ) (f : (Fin n → ℕ) → E) :
    ∫ y, f y ∂allocationLaw w n b =
      (allocationZ w n b).toReal⁻¹ •
        ∑ y ∈ Finset.Nat.antidiagonalTuple n b, (∏ i, w (y i)).toReal • f y := by
  rw [allocationLaw_def, integral_smul_measure, ENNReal.toReal_inv]
  by_cases hZ : allocationZ w n b = ∞
  · simp [hZ]
  have hw : ∀ y ∈ Finset.Nat.antidiagonalTuple n b, ∏ i, w (y i) ≠ ∞ := by
    rwa [allocationZ_def, ← ne_eq, ENNReal.sum_ne_top] at hZ
  rw [integral_finsetSum_measure fun y hy ↦
    (integrable_dirac eNorm_lt_top).smul_measure (hw y hy)]
  simp only [integral_smul_measure, integral_dirac]

/-- The product measure of `n` copies of `μ` conditioned on the total `b` is the allocation of `b`
balls in `n` boxes with weights `k ↦ μ {k}`. This holds for every measure `μ` on `ℕ`. When the words
of sum `b` have mass `0` or `∞`, both sides are the zero measure. -/
theorem _root_.MeasureTheory.Measure.sumCond_eq_allocationLaw (μ : Measure ℕ) (n b : ℕ) :
    sumCond μ n b = allocationLaw (fun k ↦ μ {k}) n b := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  classical
  rw [sumCond_def, cond_apply_singleton, μ.wordLaw_setOf_sum_eq,
    TauCeti.pi_singleton (fun _ : Fin n ↦ μ) y, allocationLaw_singleton]
  simp only [Set.mem_ofPred_eq, ENNReal.div_eq_inv_mul]

/-- The weighted allocation of `b` balls in `n` boxes is the product measure of `n` copies of the
weight measure `∑ w_k δ_k` conditioned on the total `b`. No finiteness of the weights is needed. -/
theorem allocationLaw_eq_sumCond_sum_smul_dirac (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    allocationLaw w n b = sumCond (Measure.sum fun k ↦ w k • Measure.dirac k) n b := by
  rw [Measure.sumCond_eq_allocationLaw]
  simp only [Measure.sum_smul_dirac_singleton]

/-- Under `allocationLaw w n b`, almost every word has sum `b`. -/
theorem ae_sum_eq_allocationLaw (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    ∀ᵐ y ∂allocationLaw w n b, ∑ i, y i = b := by
  rw [allocationLaw_eq_sumCond_sum_smul_dirac, sumCond_def]
  exact ae_cond_mem (s := {y : Fin n → ℕ | ∑ i, y i = b}) MeasurableSet.of_discrete

/-- The total mass of the allocation law is the normalizer divided by itself. -/
@[simp low]
theorem allocationLaw_univ (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    allocationLaw w n b Set.univ = allocationZ w n b / allocationZ w n b := by
  rw [allocationLaw_apply, Set.indicator_univ, ← allocationZ_def]

/-- The law `allocationLaw w n b` is the zero measure exactly when its normalizer is `0` or `∞`. -/
theorem allocationLaw_eq_zero_iff {w : ℕ → ℝ≥0∞} {n b : ℕ} :
    allocationLaw w n b = 0 ↔ allocationZ w n b = 0 ∨ allocationZ w n b = ∞ := by
  rw [← Measure.measure_univ_eq_zero, allocationLaw_univ, ENNReal.div_eq_zero_iff]

/-- With no boxes, the law is the point mass at the empty allocation for no balls, and is the
zero measure for a positive total. -/
@[simp]
theorem allocationLaw_zero (w : ℕ → ℝ≥0∞) (b : ℕ) :
    allocationLaw w 0 b = if b = 0 then Measure.dirac 0 else 0 := by
  cases b with
  | zero =>
    have h : (![] : Fin 0 → ℕ) = 0 := Subsingleton.elim _ _
    rw [allocationLaw_def, Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, h]
    simp
  | succ b =>
    simp [allocationLaw_def]

/-- In one box, all balls go in the only box if their total has finite, nonzero weight. At weight
`0` or `∞`, the allocation law is the zero measure. -/
@[simp]
theorem allocationLaw_one (w : ℕ → ℝ≥0∞) (b : ℕ) :
    allocationLaw w 1 b = if w b = 0 ∨ w b = ∞ then 0 else Measure.dirac ![b] := by
  split_ifs with h
  · exact allocationLaw_eq_zero_iff.mpr (by simpa only [allocationZ_one] using h)
  · obtain ⟨h₀, htop⟩ := not_or.mp h
    rw [allocationLaw_def, allocationZ_one, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
    have hprod : ∏ i : Fin 1, w (![b] i) = w b := by simp
    rw [hprod, smul_smul, ENNReal.inv_mul_cancel h₀ htop, one_smul]

/-- With no balls, the law is the point mass at the allocation that puts zero in every box. It is
the zero measure when `w 0 ^ n` is `0` or `∞`. -/
@[simp]
theorem allocationLaw_zero_right (w : ℕ → ℝ≥0∞) (n : ℕ) :
    allocationLaw w n 0 = if w 0 ^ n = 0 ∨ w 0 ^ n = ∞ then 0 else Measure.dirac 0 := by
  split_ifs with h
  · exact allocationLaw_eq_zero_iff.mpr (by rwa [allocationZ_zero_right])
  · obtain ⟨h₀, htop⟩ := not_or.mp h
    rw [allocationLaw_def, allocationZ_zero_right, Finset.Nat.antidiagonalTuple_zero_right,
      Finset.sum_singleton]
    simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [smul_smul, ENNReal.inv_mul_cancel h₀ htop, one_smul]

/-- The law `allocationLaw w n b` is a probability measure exactly when its normalizer is neither
`0` nor `∞`. -/
theorem isProbabilityMeasure_allocationLaw_iff {w : ℕ → ℝ≥0∞} {n b : ℕ} :
    IsProbabilityMeasure (allocationLaw w n b) ↔
      allocationZ w n b ≠ 0 ∧ allocationZ w n b ≠ ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← not_or, ← allocationLaw_eq_zero_iff]
    exact h.ne_zero
  · constructor
    rw [allocationLaw_univ, ENNReal.div_self h.1 h.2]

/-- When the weights `w 0, …, w b` are finite, `allocationLaw w n b` is a probability measure as
soon as its normalizer is not `0`, that is, as soon as some allocation has nonzero weight. -/
theorem isProbabilityMeasure_allocationLaw {w : ℕ → ℝ≥0∞} {n b : ℕ} (hw : ∀ k ≤ b, w k ≠ ∞)
    (hZ : allocationZ w n b ≠ 0) : IsProbabilityMeasure (allocationLaw w n b) :=
  isProbabilityMeasure_allocationLaw_iff.mpr ⟨hZ, allocationZ_ne_top hw n⟩

/-- The law `allocationLaw w n b` is the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_allocationLaw (w : ℕ → ℝ≥0∞) (n b : ℕ) :
    IsZeroOrProbabilityMeasure (allocationLaw w n b) := by
  rw [allocationLaw_eq_sumCond_sum_smul_dirac]
  infer_instance

/-- Tilting the weights by `c * q ^ k`, with `c` and `q` finite and nonzero, does not change the law
of the allocation. -/
theorem allocationLaw_tilt (w : ℕ → ℝ≥0∞) {c q : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hq : q ≠ 0)
    (hq' : q ≠ ∞) (n b : ℕ) :
    allocationLaw (fun k ↦ c * q ^ k * w k) n b = allocationLaw w n b := by
  apply Measure.ext_of_singleton
  intro y
  rw [allocationLaw_singleton, allocationLaw_singleton]
  split_ifs with hy
  · rw [Finset.prod_const_mul_pow_mul, Finset.card_univ, Fintype.card_fin, hy]
    rw [allocationZ_tilt]
    exact ENNReal.mul_div_mul_left _ _
      (mul_ne_zero (ENNReal.pow_ne_zero hc _) (ENNReal.pow_ne_zero hq _))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top hc') (ENNReal.pow_ne_top hq'))
  · rfl

/-- The boxes are exchangeable: `allocationLaw w n b` is invariant under each permutation `σ` of the
coordinates. -/
@[simp]
theorem allocationLaw_map_piCongrLeft (w : ℕ → ℝ≥0∞) (n b : ℕ) (σ : Equiv.Perm (Fin n)) :
    (allocationLaw w n b).map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℕ) σ) =
      allocationLaw w n b := by
  rw [allocationLaw_eq_sumCond_sum_smul_dirac]
  exact sumCond_map_piCongrLeft n b σ

/-! ### Conditioning at a tilted law -/

private theorem allocationLaw_eq_cond_of_ne_top {w : ℕ → ℝ≥0∞} {s : ℝ≥0∞}
    (hs : s ≠ 0) (hst : s ≠ ∞) (hΦ : ∑' k, w k * s ^ k ≠ ∞) (n b : ℕ) :
    allocationLaw w n b = sumCond (tiltedLaw w s) n b := by
  rw [(tiltedLaw w s).sumCond_eq_allocationLaw]
  by_cases hΦ0 : ∑' k, w k * s ^ k = 0
  · have hw0 (k : ℕ) : w k = 0 := by
      by_contra hk
      exact ENNReal.tsum_mul_pow_ne_zero hk hs hΦ0
    have htilt : tiltedLaw w s = 0 := tiltedLaw_eq_zero_iff.mpr (Or.inl hΦ0)
    rw [htilt, funext hw0]
    simp
  · obtain ⟨c, hc, hc', hw⟩ :=
      exists_tiltedLaw_singleton_eq_mul w (isProbabilityMeasure_tiltedLaw w hΦ0 hΦ)
    rw [hw]
    exact (allocationLaw_tilt w hc hc' hs hst n b).symm

/-- If the generating series `∑ w_k s^k` is finite at `s ≠ 0`, the weighted allocation of `b`
balls in `n` boxes is the product measure with factors `tiltedLaw w s` conditioned on total `b`
(Janson, (11.2)-(11.10)). Both sides vanish when no allocation has nonzero weight. For `s = ∞`,
finiteness forces all positive-index weights to vanish. At the excluded parameter `s = 0`, the
tilted law only sees `w 0`, and the equality can fail. -/
theorem allocationLaw_eq_cond {w : ℕ → ℝ≥0∞} {s : ℝ≥0∞} (hs : s ≠ 0)
    (hΦ : ∑' k, w k * s ^ k ≠ ∞) (n b : ℕ) :
    allocationLaw w n b = sumCond (tiltedLaw w s) n b := by
  by_cases hst : s = ∞
  · subst s
    have hle : (1 : ℝ≥0∞) ≤ ∞ := le_top
    have hΦ1 := ne_top_of_le_ne_top hΦ (ENNReal.monotone_tsum_mul_pow w hle)
    rw [tiltedLaw_top_eq_tiltedLaw_one hΦ]
    exact allocationLaw_eq_cond_of_ne_top one_ne_zero ENNReal.one_ne_top hΦ1 n b
  · exact allocationLaw_eq_cond_of_ne_top hs hst hΦ n b

end TauCeti.Condensation
