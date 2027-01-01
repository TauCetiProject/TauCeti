/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Duality
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Worked examples: event excess and total variation distance

The *excess* of a measure `μ` over a measure `ν` is the supremum of the event differences
`⨆ (A) (_ : MeasurableSet A), μ A - ν A`, truncated in `ℝ≥0∞`. These examples evaluate it, and
Mathlib's total variation distance `etvDist`, in small cases, using the general results of
`TauCeti.MeasureTheory.Measure.TotalVariation`:

* pushing two measures forward along a constant map leaves exactly the excess `μ univ - ν univ`
  of the whole space, which is at most the excess of `μ` over `ν`;
* on `Bool`, the point mass at `true` exceeds the uniform law by `1/2`. The sum of the truncated
  singleton differences is `1/2 + 0`, the event `{true}` where the point mass is larger attains
  it, and `etvDist` is `1`, twice the excess;
* `etvDist μ μ` and the excess of `μ` over itself vanish, while two point masses at distinct
  points have excess `1` and `etvDist` equal to `2`, the largest value for probability measures;
* a point mass and its double have masses `1` and `2`. The point mass never exceeds its double, so
  the excess is `0`, and `etvDist` is the difference `1` of the masses;
* the laws on `Bool` giving `true` the probabilities `1/2` and `1/4` are at distance `1/2`. The
  function equal to `1` at `true` and to `-1` at `false` attains the supremum over functions bounded
  by `1`.

Half the total variation distance is also the least probability that the two coordinates of a
coupling differ:

* the unit mass at `0` and the Poisson law of mean `r` have only one coupling, their product. The
  coordinates differ with probability `1 - e^(-r)`, and the distance is twice that;
* the uniform law on `Bool` is at distance `0` from itself. The diagonal coupling attains this, and
  the independent coupling does not: its coordinates differ with probability `1/2`;
* the Bernoulli law and the Poisson law of mean `1/2` are at distance `1 - e^(-1/2) ≈ 0.3935`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Examples.TotalVariation

/-! ### Constant pushforwards -/

-- Pushing two measures forward along a constant map leaves the excess `μ univ - ν univ` of the
-- whole space, which is at most the excess of `μ` over `ν`, as for every measurable pushforward.
example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α) (b : β) :
    (⨆ (B : Set β) (_ : MeasurableSet B),
      μ.map (fun _ => b) B - ν.map (fun _ => b) B) = μ Set.univ - ν Set.univ := by
  simp only [Measure.map_const, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine le_antisymm (iSup₂_le fun B hB => ?_) ?_
  · by_cases hb : b ∈ B <;> simp [Measure.dirac_apply' _ hB, hb]
  · simpa using le_iSup₂ (f := fun (B : Set β) (_ : MeasurableSet B) =>
      μ Set.univ * Measure.dirac b B - ν Set.univ * Measure.dirac b B) Set.univ .univ

example {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α) (b : β) :
    (⨆ (B : Set β) (_ : MeasurableSet B), μ.map (fun _ => b) B - ν.map (fun _ => b) B) ≤
      ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A :=
  iSup_measure_map_sub_le μ ν measurable_const

/-! ### A point mass against the uniform law on `Bool` -/

/-- The uniform law on `Bool` gives each point mass `1/2`. -/
theorem uniformOn_univ_bool_singleton (b : Bool) :
    uniformOn (Set.univ : Set Bool) {b} = 2⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton]
  simp

-- The sum of the truncated singleton differences is `(1 - 1/2) + (0 - 1/2) = 1/2 + 0`.
example :
    ∑ y : Bool, (Measure.dirac true {y} - uniformOn (Set.univ : Set Bool) {y}) = 1 / 2 := by
  rw [Fintype.sum_bool, uniformOn_univ_bool_singleton, uniformOn_univ_bool_singleton]
  simp [ENNReal.one_sub_inv_two]

-- The point mass at `true` exceeds the uniform law on `Bool` by exactly that sum, `1/2`.
example :
    (⨆ (A : Set Bool) (_ : MeasurableSet A),
      Measure.dirac true A - uniformOn (Set.univ : Set Bool) A) = 1 / 2 := by
  rw [iSup_measure_sub_eq_sum_singleton, Fintype.sum_bool, uniformOn_univ_bool_singleton,
    uniformOn_univ_bool_singleton]
  simp [ENNReal.one_sub_inv_two]

-- The event `{true}`, where the point mass is larger than the uniform law, attains the excess:
-- its two masses differ by `1/2`.
example : {y : Bool | uniformOn (Set.univ : Set Bool) {y} < Measure.dirac true {y}} = {true} := by
  ext y
  cases y <;> rw [Set.mem_ofPred_eq, uniformOn_univ_bool_singleton] <;> simp

example :
    Measure.dirac true {true} - uniformOn (Set.univ : Set Bool) {true} = 1 / 2 := by
  rw [uniformOn_univ_bool_singleton]
  simp [ENNReal.one_sub_inv_two]

-- The total variation distance is `2 * (1 - 1/2) = 1`, twice the excess.
example : etvDist (Measure.dirac true) (uniformOn (Set.univ : Set Bool)) = 1 := by
  rw [etvDist_dirac_left, uniformOn_univ_bool_singleton, ENNReal.one_sub_inv_two,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

-- Pushing both forward along a constant map gives excess `0`, below `1/2`.
example :
    (⨆ (B : Set Bool) (_ : MeasurableSet B),
      (Measure.dirac true).map (fun _ => false) B -
        (uniformOn (Set.univ : Set Bool)).map (fun _ => false) B) = 0 := by
  simp only [Measure.map_const, measure_univ, one_smul, tsub_self]
  exact le_antisymm (iSup₂_le fun _ _ => le_rfl) bot_le

/-! ### Equal measures and distinct point masses -/

-- A finite measure is at total variation distance `0` from itself, with excess `0`.
example {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    etvDist μ μ = 0 ∧ (⨆ (A : Set α) (_ : MeasurableSet A), μ A - μ A) = 0 :=
  ⟨etvDist_self μ, by simp⟩

-- Two point masses at distinct points are at total variation distance `2`, the largest value for
-- probability measures, and the excess of one over the other is `1`.
example {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {a b : α} (hab : a ≠ b) :
    etvDist (Measure.dirac a) (Measure.dirac b) = 2 ∧
      (⨆ (A : Set α) (_ : MeasurableSet A), Measure.dirac a A - Measure.dirac b A) = 1 := by
  have h : etvDist (Measure.dirac a) (Measure.dirac b) = 2 := by
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hab.symm)]
  refine ⟨h, ?_⟩
  rw [etvDist_eq_two_mul_iSup_sub (by simp)] at h
  rwa [← ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-! ### Measures of different masses -/

-- A point mass never exceeds its double, so the distance is the difference of the masses, `2 - 1`.
example {α : Type*} [MeasurableSpace α] (a : α) :
    etvDist (Measure.dirac a) ((2 : ℝ≥0∞) • Measure.dirac a) = 1 := by
  have h0 : (⨆ (A : Set α) (_ : MeasurableSet A),
      Measure.dirac a A - ((2 : ℝ≥0∞) • Measure.dirac a) A) = 0 := by
    simp only [ENNReal.iSup_eq_zero, tsub_eq_zero_iff_le, smul_apply, smul_eq_mul]
    exact fun A _ ↦ le_mul_of_one_le_left' one_le_two
  have h := etvDist_add_measure_univ_eq_two_mul_iSup_sub_add (Measure.dirac a)
    ((2 : ℝ≥0∞) • Measure.dirac a)
  rw [h0, mul_zero, zero_add, smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (h.trans one_add_one_eq_two.symm)

/-! ### Two biased bits -/

/-- The laws on `Bool` giving `true` the probabilities `1/2` and `1/4` are at distance `1/2`. -/
theorem tvDist_bernoulliMeasure_half_quarter {p q : unitInterval} (hp : (p : ℝ) = 1 / 2)
    (hq : (q : ℝ) = 1 / 4) :
    tvDist (bernoulliMeasure true false p) (bernoulliMeasure true false q) = 1 / 2 := by
  rw [tvDist_eq_two_mul_abs_measureReal_true (by simp)]
  simp [hp, hq]
  norm_num

-- So `1/2` is the largest difference of the means of a function bounded by `1`.
example {p q : unitInterval} (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    (⨆ g : {g : Bool → ℝ // Measurable g ∧ ∀ x, |g x| ≤ 1},
      (∫ x, g.val x ∂(bernoulliMeasure true false p) -
        ∫ x, g.val x ∂(bernoulliMeasure true false q))) = 1 / 2 := by
  rw [← tvDist_eq_iSup_integral_sub_integral, tvDist_bernoulliMeasure_half_quarter hp hq]

-- The function equal to `1` at `true` and to `-1` at `false` attains this value.
example {p q : unitInterval} (hp : (p : ℝ) = 1 / 2) (hq : (q : ℝ) = 1 / 4) :
    ∫ b, (if b then (1 : ℝ) else -1) ∂(bernoulliMeasure true false p) -
      ∫ b, (if b then (1 : ℝ) else -1) ∂(bernoulliMeasure true false q) = 1 / 2 := by
  simp [integral_bernoulliMeasure, hp, hq]
  norm_num

/-! ### Couplings of a point mass with a Poisson law -/

-- The unit mass at `0` and a Poisson law have exactly one coupling, their product.
example (r : ℝ≥0) (γ : Measure (ℕ × ℕ)) :
    IsCoupling γ (Measure.dirac 0) (poissonMeasure r) ↔
      γ = (Measure.dirac 0).prod (poissonMeasure r) := by
  refine ⟨fun hγ ↦ by rw [hγ.eq_map_prodMk, Measure.dirac_prod], ?_⟩
  rintro rfl
  exact isCoupling_prod _ _

-- The distance between them is `2 (1 - e^(-r))`.
example (r : ℝ≥0) :
    tvDist (Measure.dirac 0) (poissonMeasure r) = 2 * (1 - Real.exp (-r)) := by
  rw [tvDist_dirac_left, Probability.poissonMeasure_real_singleton_zero]

-- Under their coupling the two coordinates differ with probability `1 - e^(-r)`, half the distance.
example (r : ℝ≥0) :
    ((Measure.dirac 0).prod (poissonMeasure r)).real {z | z.1 ≠ z.2} = 1 - Real.exp (-r) := by
  have h := (isCoupling_prod (Measure.dirac 0)
    (poissonMeasure r)).tvDist_dirac_left_eq_two_mul_measureReal_ne
  rw [tvDist_dirac_left, Probability.poissonMeasure_real_singleton_zero] at h
  linarith

/-! ### The independent and the diagonal coupling of the uniform law on `Bool` -/

/-- Two independent uniform bits differ with probability `1/2`. -/
theorem uniformOn_univ_bool_prod_self_real_ne :
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))).real
      {z | z.1 ≠ z.2} = 1 / 2 := by
  have hne : {z : Bool × Bool | z.1 ≠ z.2} = {(true, false), (false, true)} := by
    ext ⟨a, b⟩
    cases a <;> cases b <;> simp
  have hhalf (b : Bool) : (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := by
    rw [measureReal_def, uniformOn_univ_bool_singleton]
    simp
  rw [hne, Set.insert_eq, measureReal_union (by simp) (by measurability)]
  simp only [← Set.singleton_prod_singleton, measureReal_prod_prod, hhalf]
  norm_num

-- The distance of the uniform law from itself is `0`, and so is the least probability that the
-- coordinates of a coupling differ. The independent coupling does not attain it.
example :
    IsCoupling ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)))
        (uniformOn Set.univ) (uniformOn Set.univ) ∧
      tvDist (uniformOn (Set.univ : Set Bool)) (uniformOn Set.univ) / 2 <
        ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))).real
          {z | z.1 ≠ z.2} := by
  refine ⟨isCoupling_prod _ _, ?_⟩
  rw [uniformOn_univ_bool_prod_self_real_ne, tvDist_self]
  norm_num

-- The diagonal coupling of a measure with itself attains it, since its two coordinates agree.
example {α : Type*} [MeasurableSpace α] [MeasurableEq α] (μ : Measure α) :
    IsCoupling μ.diagonalCoupling μ μ ∧
      μ.diagonalCoupling.real {z | z.1 ≠ z.2} = tvDist μ μ / 2 := by
  refine ⟨μ.isCoupling_diagonalCoupling, ?_⟩
  have hne : MeasurableSet {z : α × α | z.1 ≠ z.2} := measurableSet_diagonal.compl
  simp [measureReal_def, Measure.diagonalCoupling_apply _ hne]

/-! ### A Bernoulli law against the Poisson law of the same mean -/

-- The Bernoulli law and the Poisson law of mean `1/2` are at distance `1 - e^(-1/2)`.
example : tvDist (bernoulliMeasure (1 : ℕ) 0 unitInterval.half)
    (poissonMeasure (unitInterval.toNNReal unitInterval.half)) = 1 - Real.exp (-(1 / 2)) := by
  rw [Probability.tvDist_bernoulliMeasure_poissonMeasure, unitInterval.coe_half]
  ring

-- To within `10⁻⁴` this is `0.3935`.
example : |1 - Real.exp (-(1 / 2)) - 0.3935| < 1e-4 := by
  have hlo := Real.exp_neg_half_gt_d8
  have hhi := Real.exp_neg_half_lt_d8
  rw [abs_lt]
  constructor <;> linarith

end TauCeti.Examples.TotalVariation
