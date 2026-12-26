/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.GaltonWatson.KestenTree.GenerationSize
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.GaltonWatson.CriticalPGF
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the generation sizes of Kesten's tree

Worked values for the mean number of vertices at depth `n` of Kesten's tree.

* `b ≥ 1` children at every vertex: it is `b ^ n`.
* Geometric offspring with parameter `½`, of variance `2`: it is `1 + 2 n`.
* Critical binary branching, `ν = ½ δ₀ + ½ δ₂`, of variance `1`: it is `1 + n`.
* Critical offspring laws of infinite variance: it is infinite for every `n ≥ 1`. This is the case
  of the laws with mass `c k ^ (-5/2)` at every `k ≥ 2`, and of the explicit law `dyadicLaw`,
  carried by `0` and the powers of two. Mathlib's real variance is `0` for these laws, by
  convention, and would give the wrong value `1`; the formula uses the extended variance.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), Example 9.1.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti
open unitInterval (half)
open scoped ENNReal NNReal

namespace TauCeti.Examples.KestenTree

/-! ### Deterministic offspring -/

-- With `b ≥ 1` children at every vertex, Kesten's tree has `b ^ n` vertices at depth `n`.
example {b : ℕ} (hb : b ≠ 0) (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw (dirac b) = b ^ n := by
  rw [lintegral_generationSize_kestenLaw_eq_pow_add (by simpa) (by simp)]
  simp [evariance]

/-! ### Finite variance -/

-- With geometric offspring of parameter `½`, of mean `1` and variance `2`, the mean number of
-- vertices at depth `n` is `1 + 2 n`. At depth `1` it is `3`.
example (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw (geometricMeasure half) = 1 + n * 2 := by
  have hmean : offspringMean (geometricMeasure half) = 1 := by
    rw [offspringMean_def, Probability.lintegral_cast_geometricMeasure]
    norm_num
  have hcast : AEMeasurable (Nat.cast : ℕ → ℝ) (geometricMeasure half) :=
    (measurable_of_countable _).aemeasurable
  have hvar : Var[(Nat.cast : ℕ → ℝ); geometricMeasure half] = 2 := by
    rw [← variance_id_map hcast, Probability.variance_id_map_cast_geometricMeasure]
    norm_num
  have hL := memLp_two_of_variance_ne_zero hcast.aestronglyMeasurable (hvar ▸ two_ne_zero)
  rw [lintegral_generationSize_kestenLaw hmean, ← ofReal_variance hL, hvar]
  simp

-- Critical binary branching, `ν = ½ δ₀ + ½ δ₂`, has variance `1`, and the mean number of vertices
-- at depth `n` is `1 + n`.
example (n : ℕ) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞)
      ∂kestenLaw ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2) = 1 + n := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul ENNReal.inv_two_add_inv_two
    (dirac 0) (dirac 2)
  have hmean : offspringMean ((2 : ℝ≥0∞)⁻¹ • dirac 0 + (2 : ℝ≥0∞)⁻¹ • dirac 2) = 1 := by
    simp [ENNReal.inv_mul_cancel]
  rw [lintegral_generationSize_kestenLaw hmean,
    Probability.evariance_eq_lintegral_descFactorial_two_of_offspringMean_eq_one hmean]
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    Nat.descFactorial_self, Nat.descFactorial_of_lt two_pos, Nat.factorial_two]
  simp [ENNReal.inv_mul_cancel]

/-! ### Infinite variance -/

-- For a critical offspring law with mass `c k ^ (-5/2)` at every `k ≥ 2`, every generation of
-- Kesten's tree other than the root has infinite mean size.
example {ν : Measure ℕ} [IsProbabilityMeasure ν] (hν : offspringMean ν = 1) {c : ℝ} (hc : 0 < c)
    (hmass : ∀ k ≥ 2, ν {k} = ENNReal.ofReal (c * (k : ℝ) ^ (-(5 / 2) : ℝ))) {n : ℕ}
    (hn : n ≠ 0) : ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw ν = ∞ := by
  refine (lintegral_generationSize_kestenLaw_eq_top_iff (by simp [hν])).2 ⟨hn, ?_⟩
  by_contra h
  rw [lintegral_countable'] at h
  -- Otherwise the series `∑ c k ^ (-1/2)` would converge.
  have hsum : Summable fun k : ℕ ↦ c * (k : ℝ) ^ (-(1 / 2) : ℝ) := by
    refine (summable_nat_add_iff 2).1 (((summable_nat_add_iff 2).2
      (ENNReal.summable_toReal h)).congr fun k ↦ ?_)
    have hk : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    rw [hmass _ (by omega), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_left_comm, ← Real.rpow_natCast _ 2,
      ← Real.rpow_add hk]
    norm_num
  exact absurd (Real.summable_nat_rpow.1 ((summable_mul_left_iff hc.ne').1 hsum)) (by norm_num)

/-- A critical offspring law of infinite second moment: mass `2 ^ (-2 j - 1)` at `2 ^ j` for every
`j`, and the remaining mass at `0`. -/
noncomputable def dyadicLaw : Measure ℕ :=
  (1 - ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1)) • dirac 0 +
    Measure.sum fun j : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) • dirac (2 ^ j)

/-- Integrals against `dyadicLaw` are weighted sums. -/
theorem lintegral_dyadicLaw (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂dyadicLaw = (1 - ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1)) * f 0 +
      ∑' j : ℕ, 2⁻¹ ^ (2 * j + 1) * f (2 ^ j) := by
  simp [dyadicLaw, lintegral_sum_measure]

private theorem inv_two_pow_add_mul_two_pow (a j : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (a + j) * 2 ^ j = 2⁻¹ ^ a := by
  rw [pow_add, mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, mul_one]

/-- The mean of the part of `dyadicLaw` carried by the powers of two is `∑ 2 ^ (-j - 1) = 1`. -/
private theorem tsum_mul_two_pow : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) * 2 ^ j = 1 := by
  have h (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) * 2 ^ j = 2⁻¹ ^ (j + 1) := by
    rw [← inv_two_pow_add_mul_two_pow (j + 1) j, show 2 * j + 1 = j + 1 + j by ring]
  simp_rw [h]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The mean of `dyadicLaw` is `1`. -/
@[simp]
theorem offspringMean_dyadicLaw : offspringMean dyadicLaw = 1 := by
  rw [offspringMean_def, lintegral_dyadicLaw, ← tsum_mul_two_pow]
  simp

instance : IsProbabilityMeasure dyadicLaw := by
  have hle : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) ≤ 1 := by
    rw [← tsum_mul_two_pow]
    exact tsum_le_tsum fun j ↦ le_mul_of_one_le_right' (one_le_pow₀ one_le_two)
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_dyadicLaw]
  simp only [mul_one]
  exact tsub_add_cancel_of_le hle

-- With offspring law `dyadicLaw`, every generation of Kesten's tree other than the root has
-- infinite mean size.
example {n : ℕ} (hn : n ≠ 0) :
    ∫⁻ T, (T.generationSize n : ℝ≥0∞) ∂kestenLaw dyadicLaw = ∞ := by
  refine (lintegral_generationSize_kestenLaw_eq_top_iff (by simp)).2 ⟨hn, ?_⟩
  have h (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (2 * j + 1) * (2 ^ j) ^ 2 = 2⁻¹ := by
    simpa [← pow_mul, mul_comm j 2, add_comm 1] using inv_two_pow_add_mul_two_pow 1 (2 * j)
  rw [lintegral_dyadicLaw]
  simp [h]

end TauCeti.Examples.KestenTree
