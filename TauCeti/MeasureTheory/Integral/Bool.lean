/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Measure.Bool.Basic

/-!
# Integrals of indicators valued in `Bool`

A `Bool`-valued random variable `f` is read as the number `(f ω).toNat`, which is `0` or `1`. Under
a finite measure this number is integrable. Its mean is the measure of the event that `f` is `true`,
and the mean of the product of two such numbers is the measure of the event that both are `true`.
Under a probability measure for which `f` is `true` with probability `p`, its mean absolute
deviation is `2 p (1 - p)`.

## Main statements

* `AEMeasurable.integrable_toNat`: an indicator is integrable;
* `AEMeasurable.integral_toNat`, `AEMeasurable.integral_toNat_mul_toNat`: the mean of an indicator,
  and of the product of two;
* `AEMeasurable.integral_abs_toNat_sub_measureReal`: the mean absolute deviation.
-/

public section

open MeasureTheory

namespace AEMeasurable

variable {Ω : Type*} {_ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → Bool}

/-- Under a finite measure, a `Bool`-valued indicator is integrable. -/
theorem integrable_toNat [IsFiniteMeasure μ] (hf : AEMeasurable f μ) :
    Integrable (fun ω ↦ ((f ω).toNat : ℝ)) μ :=
  (Integrable.of_finite (μ := μ.map f) (f := fun x : Bool ↦ (x.toNat : ℝ))).comp_aemeasurable hf

/-- The mean of an indicator is the measure of the event that it is `true`. -/
theorem integral_toNat (hf : AEMeasurable f μ) :
    ∫ ω, ((f ω).toNat : ℝ) ∂μ = μ.real {ω | f ω = true} := by
  have h : (fun x : Bool ↦ (x.toNat : ℝ)) = Set.indicator {true} 1 := by
    funext x
    cases x <;> simp
  rw [← integral_map (f := fun x : Bool ↦ (x.toNat : ℝ)) hf
    (measurable_of_finite _).aestronglyMeasurable, h,
    integral_indicator_one (measurableSet_singleton true),
    map_measureReal_apply_of_aemeasurable hf (measurableSet_singleton true),
    Set.preimage_singleton]

/-- The mean of the product of two indicators is the measure of the event that both are `true`. -/
theorem integral_toNat_mul_toNat (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫ ω, ((f ω).toNat : ℝ) * (g ω).toNat ∂μ = μ.real {ω | f ω = true ∧ g ω = true} := by
  have hfg : AEMeasurable (fun ω ↦ f ω && g ω) μ :=
    (measurable_of_finite fun x : Bool × Bool ↦ x.1 && x.2).comp_aemeasurable (hf.prodMk hg)
  have h (x y : Bool) : ((x && y).toNat : ℝ) = x.toNat * y.toNat := by
    cases x <;> cases y <;> simp
  simpa only [h, Bool.and_eq_true] using hfg.integral_toNat

/-- The mean absolute deviation of an indicator with success probability `p` is `2 p (1 - p)`. -/
theorem integral_abs_toNat_sub_measureReal [IsProbabilityMeasure μ] (hf : AEMeasurable f μ) :
    ∫ ω, |((f ω).toNat : ℝ) - μ.real {ω | f ω = true}| ∂μ =
      2 * (μ.real {ω | f ω = true} * (1 - μ.real {ω | f ω = true})) := by
  have := (Measure.isProbabilityMeasure_map_iff hf).2 ‹_›
  have hp : μ.real {ω | f ω = true} = (μ.map f).real {true} := by
    rw [map_measureReal_apply_of_aemeasurable hf (measurableSet_singleton true),
      Set.preimage_singleton]
  have h1 : (μ.map f).real {true} ≤ 1 := measureReal_le_one
  rw [hp, ← integral_map (f := fun x : Bool ↦ |(x.toNat : ℝ) - (μ.map f).real {true}|) hf
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype .of_finite, Fintype.sum_bool,
    measureReal_singleton_false, probReal_univ]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, zero_sub, abs_neg,
    smul_eq_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (measureReal_nonneg (μ := μ.map f))]
  ring

end AEMeasurable
