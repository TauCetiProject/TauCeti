/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Integrals of indicators valued in `Bool`

A `Bool`-valued random variable `f` is read as the number `(f ω).toNat`, which is `0` or `1`. Under
a finite measure this number is integrable, and so is its difference with a constant. Under a
probability measure for which `f` is `true` with probability `p`, its mean absolute deviation is
`2 p (1 - p)`. For a family of indicators, described by its joint law on `ι → Bool`, the mean of one
indicator and of the product of two are the probabilities that they are `true`.

## Main statements

* `AEMeasurable.integrable_toNat_sub`: a shifted indicator is integrable;
* `AEMeasurable.integral_abs_toNat_sub_measureReal`: the mean absolute deviation;
* `MeasureTheory.integral_toNat_apply`, `MeasureTheory.integral_toNat_mul_toNat_apply`: the mean of
  one indicator of a family, and of the product of two.
-/

public section

open MeasureTheory

/-- Under a finite measure, a `Bool`-valued indicator minus a constant is integrable. -/
theorem AEMeasurable.integrable_toNat_sub {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → Bool} (hf : AEMeasurable f μ) (c : ℝ) :
    Integrable (fun ω ↦ ((f ω).toNat : ℝ) - c) μ :=
  (Integrable.of_finite (μ := μ.map f) (f := fun x : Bool ↦ (x.toNat : ℝ) - c)).comp_aemeasurable hf

/-- The mean absolute deviation of an indicator with success probability `p` is `2 p (1 - p)`. -/
theorem AEMeasurable.integral_abs_toNat_sub_measureReal {Ω : Type*} {_ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Bool} (hf : AEMeasurable f μ) :
    ∫ ω, |((f ω).toNat : ℝ) - μ.real {ω | f ω = true}| ∂μ =
      2 * (μ.real {ω | f ω = true} * (1 - μ.real {ω | f ω = true})) := by
  have := (Measure.isProbabilityMeasure_map_iff hf).2 ‹_›
  have hp : μ.real {ω | f ω = true} = (μ.map f).real {true} :=
    (map_measureReal_apply_of_aemeasurable hf (measurableSet_singleton true)).symm
  have h1 : (μ.map f).real {true} ≤ 1 := measureReal_le_one
  rw [hp, ← integral_map (f := fun x : Bool ↦ |(x.toNat : ℝ) - (μ.map f).real {true}|) hf
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype .of_finite, Fintype.sum_bool,
    measureReal_singleton_false, probReal_univ]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (measureReal_nonneg (μ := μ.map f))]
  ring

namespace MeasureTheory

/-- The mean of an indicator is its probability. -/
theorem integral_toNat_apply {ι : Type*} (ξ : Measure (ι → Bool)) (i : ι) :
    ∫ x, ((x i).toNat : ℝ) ∂ξ = ξ.real {x | x i = true} := by
  rw [← integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)]
  congr 1
  funext x
  cases h : x i <;> simp [h]

/-- The mean of the product of two indicators is the probability that both are `true`. -/
theorem integral_toNat_mul_toNat_apply {ι : Type*} (ξ : Measure (ι → Bool)) (i j : ι) :
    ∫ x, ((x i).toNat : ℝ) * (x j).toNat ∂ξ = ξ.real {x | x i = true ∧ x j = true} := by
  rw [Set.ofPred_and, ← integral_indicator_one
    ((measurableSet_eq_fun (measurable_pi_apply i) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply j) measurable_const))]
  congr 1
  funext x
  cases h : x i <;> cases h' : x j <;> simp [h, h']

end MeasureTheory
