/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.CombinatorialMap.JansonStefanssonWeight
public import TauCeti.Probability.CombinatorialMap.JansonStefanssonLaw

/-!
# Examples of offspring laws of Janson–Stefánsson trees

* Quadrangulations, where only the faces of degree `4` have nonzero weight `a`. At the critical
  weight `a = 1/12` the offspring law is `½ δ₀ + ½ δ₂`, of mean one. At `a = 2/27` its mean is
  `2/3`. There the fixed-point equation also has the solution `3`, which is not the total weight:
  the condition `z² f'(z) ≤ 1` fails.
* A quadrangulation has an even number of edges, so its tree has an odd number of vertices: at the
  even sizes the trees have total weight zero, and the size-conditioned law is the zero measure.
* When only the faces of degree `2` have nonzero weight `a < 1`, the offspring law is
  `(1 - a) δ₀ + a δ₁`. Its mean is never one, for any `a`.
* When all face weights vanish, the offspring law is the point mass at `0`.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.Examples.JansonStefansson

open PlaneTree CombinatorialMap

/-! ### Quadrangulations -/

/-- At the critical weight `1/12`, the offspring law of quadrangulations is `½ δ₀ + ½ δ₂`. -/
theorem jsOffspringLaw_quadrangulation_critical :
    jsOffspringLaw (Pi.single 2 12⁻¹) = (2⁻¹ : ℝ≥0∞) • dirac 0 + (2⁻¹ : ℝ≥0∞) • dirac 2 := by
  refine ext_of_singleton fun k ↦ ?_
  rw [jsOffspringLaw_singleton, jsPartition_quadrangulation_critical]
  rcases eq_or_ne k 0 with rfl | h0
  · simp
  rcases eq_or_ne k 2 with rfl | h2
  · have h : 3 * 12⁻¹ * 2 ^ 2 = (1 : ℝ≥0∞) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
      norm_num
    simp [h]
  · simp [jsWeight_single_of_ne h0 h2, h0.symm, h2.symm]

-- This law is critical.
example : (jsOffspringLaw (Pi.single 2 12⁻¹)).offspringMean = 1 := by
  rw [offspringMean_jsOffspringLaw_eq_one_iff, tsum_natCast_mul_choose_mul_quadrangulation,
    jsPartition_quadrangulation_critical,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)]
  norm_num

/-- For admissible quadrangulations of weight `a` per face, the mean of the offspring law is
`6 a Z`. -/
theorem offspringMean_jsOffspringLaw_quadrangulation {a : ℝ≥0∞} (ha : a ≤ 12⁻¹) :
    (jsOffspringLaw (Pi.single 2 a)).offspringMean = 6 * a * jsPartition (Pi.single 2 a) := by
  have hZ := isAdmissible_iff.1 (isAdmissible_quadrangulation_iff.2 ha)
  have h (Z : ℝ≥0∞) : Z * (6 * a * Z) = 2 * (3 * a) * Z ^ 2 := by ring
  rw [jsOffspringLaw_def, Probability.offspringMean_tiltedLaw, tsum_mul_totalWeight_pow,
    tsum_eq_single 2, eq_comm, ENNReal.eq_div_iff (jsPartition_ne_zero _) hZ]
  · simpa using h _
  · intro k hk
    rcases eq_or_ne k 0 with rfl | h0
    · simp
    · simp [jsWeight_single_of_ne h0 hk]

-- At the weight `2/27`, the mean is `2/3`.
example : (jsOffspringLaw (Pi.single 2 (2 / 27))).offspringMean = 2 / 3 := by
  have h : (2 / 27 : ℝ≥0∞) ≤ 12⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
    norm_num
  rw [offspringMean_jsOffspringLaw_quadrangulation h, jsPartition_quadrangulation_subcritical,
    ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

-- At the weight `2/27`, the number `3` is a solution of `f(z) + z⁻¹ = 1`. It is not the total
-- weight, since `3² f'(3) = 2`.
example : 3 ≠ jsPartition (Pi.single 2 (2 / 27)) := by
  have h : ∑' k, (2 * k + 1).choose k * (Pi.single 2 (2 / 27) : ℕ → ℝ≥0∞) (k + 1) * 3 ^ k + 3⁻¹ =
      1 := by
    rw [← tsum_jsWeight_mul_pow_eq_self_iff (by simp), tsum_jsWeight_single_mul_pow two_ne_zero,
      ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
      ENNReal.toReal_add (by simp) (by finiteness)]
    norm_num
  rw [Ne, eq_jsPartition_iff_sq_mul_le_one h, tsum_natCast_mul_choose_mul_quadrangulation,
    ← ENNReal.toReal_le_toReal (by finiteness) (by simp)]
  norm_num

-- For quadrangulations, the trees with an even number of vertices have weight zero, and the
-- size-conditioned law is the zero measure.
example (a : ℝ≥0∞) {n : ℕ} (hn : Even n) :
    (jsOffspringLaw (Pi.single 2 a)).sizeConditionedLaw n = 0 := by
  have h : ∀ k, jsOffspringLaw (Pi.single 2 a) {k} ≠ 0 → 2 ∣ k := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | h0
    · exact dvd_zero 2
    rcases eq_or_ne k 2 with rfl | h2
    · exact dvd_rfl
    · exact absurd (by simp [jsWeight_single_of_ne h0 h2]) hk
  rw [sizeConditionedLaw_def, simplyGeneratedLaw_eq_zero_iff]
  refine .inl ?_
  by_contra h0
  exact absurd (modEq_one_of_partitionFunction_ne_zero h h0)
    (by simp [Nat.ModEq, Nat.even_iff.1 hn])

/-! ### Faces of degree two only -/

/-- When only the faces of degree `2` have nonzero weight `a < 1`, the offspring law is
`(1 - a) δ₀ + a δ₁`. -/
theorem jsOffspringLaw_digon {a : ℝ≥0∞} (ha : a < 1) :
    jsOffspringLaw (Pi.single 1 a) = (1 - a) • dirac 0 + a • dirac 1 := by
  refine ext_of_singleton fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | h0
  · simp [jsPartition_digon]
  rcases eq_or_ne k 1 with rfl | h1
  · have hq : IsAdmissible (Pi.single 1 a) :=
      isAdmissible_iff.2 (by simp [jsPartition_digon, tsub_eq_zero_iff_le, ha])
    simpa using hq.jsOffspringLaw_singleton_succ 0
  · simp [jsWeight_single_of_ne h0 h1, h0.symm, h1.symm]

-- No weight `a` makes this law critical.
example (a : ℝ≥0∞) : (jsOffspringLaw (Pi.single 1 a)).offspringMean ≠ 1 := by
  rw [Ne, offspringMean_jsOffspringLaw_eq_one_iff]
  simp

/-! ### Degenerate weights -/

-- When all face weights vanish, the offspring law is the point mass at `0`.
example : jsOffspringLaw 0 = dirac 0 := by
  simpa using jsOffspringLaw_digon zero_lt_one

end TauCeti.Examples.JansonStefansson
