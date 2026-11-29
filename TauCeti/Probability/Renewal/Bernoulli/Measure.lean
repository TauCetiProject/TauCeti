/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Bernoulli.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Atomic renewal measure for two-point increments

For two-point increments in a measurable additive monoid, with success value `a` and
success probability `q > 0`, the renewal measure is a sum of masses `1 / q` at `n • a`.
When the multiples are distinct, this gives the mass of each singleton. For a positive
real step, the mass at zero includes the initial arrival and the cluster of zero-time arrivals.

This is the measure form of the two-point renewal computation in Vincent Tassion,
*Applied Stochastic Processes*, §5.3, and uses `renewalMeasure_bernoulliMeasure_real_Iic`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {q : unitInterval}

/-- The unit-step renewal measure on `ℕ` is a rescaled counting measure. -/
private theorem renewalMeasure_bernoulliMeasure_one_nat (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure (1 : ℕ) 0 q).renewalMeasure =
      (ENNReal.ofReal (q : ℝ))⁻¹ • Measure.count := by
  let f := Nat.castAddMonoidHom ℝ≥0
  have hf : Measurable f := measurable_of_countable _
  have hmap (t : ℕ) : (bernoulliMeasure (1 : ℕ) 0 q).renewalMeasure (Iic t) =
      (bernoulliMeasure (1 : ℝ≥0) 0 q).renewalMeasure (Iic (t : ℝ≥0)) := by
    have hpre : f ⁻¹' Iic (t : ℝ≥0) = Iic t := by
      ext n
      simp [f]
    rw [← hpre, ← Measure.map_apply hf measurableSet_Iic,
      Measure.map_renewalMeasure _ f hf, map_bernoulliMeasure' _ _ hf]
    simp [f]
  have hfinite (t : ℝ≥0) : (bernoulliMeasure (1 : ℝ≥0) 0 q).renewalMeasure (Iic t) ≠ ∞ :=
    (Measure.renewalMeasure_Iic_lt_top _ (bernoulliMeasure_singleton_zero_lt_one one_ne_zero hq)
      t).ne
  refine Measure.ext_of_Iic' _ _ (fun t ↦ hmap t ▸ hfinite t) fun t ↦ ?_
  have hmass := congrArg ENNReal.ofReal
    (renewalMeasure_bernoulliMeasure_real_Iic (a := 1) one_pos hq (t : ℝ≥0))
  simp only [measureReal_def, ENNReal.ofReal_toReal (hfinite _), div_one, Nat.floor_natCast,
    ← Nat.cast_succ, ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast] at hmass
  calc
    _ = (↑(t + 1) : ℝ≥0∞) / ENNReal.ofReal (q : ℝ) := (hmap t).trans hmass
    _ = _ := by simp [div_eq_mul_inv, mul_comm, smul_apply, ← Finset.coe_Iic, Nat.card_Iic]

section AddMonoid

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α] {a : α}

/-- The renewal measure is the pushforward of rescaled counting measure along the multiples. -/
private theorem renewalMeasure_bernoulliMeasure_eq_smul_map_count (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure a 0 q).renewalMeasure =
      (ENNReal.ofReal (q : ℝ))⁻¹ • (Measure.count : Measure ℕ).map (multiplesHom α a) := by
  have hf : Measurable (multiplesHom α a) := measurable_of_countable _
  have h := congrArg (Measure.map (multiplesHom α a)) (renewalMeasure_bernoulliMeasure_one_nat hq)
  rw [Measure.map_renewalMeasure _ _ hf, map_bernoulliMeasure' _ _ hf,
    Measure.map_smul _ hf.aemeasurable] at h
  simpa using h

/-- For a two-point increment law with positive success probability `q`, the renewal measure
is a sum of masses `1 / q` at the multiples `n • a` for `n : ℕ`. If `a = 0`, all the
terms are at the origin and their sum has infinite mass there. -/
theorem renewalMeasure_bernoulliMeasure (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure a 0 q).renewalMeasure =
      (ENNReal.ofReal (q : ℝ))⁻¹ • Measure.sum (fun n : ℕ ↦ Measure.dirac (n • a)) := by
  have hf : Measurable (multiplesHom α a) := measurable_of_countable _
  rw [renewalMeasure_bernoulliMeasure_eq_smul_map_count hq, Measure.count,
    Measure.map_sum hf.aemeasurable]
  simp only [Measure.map_dirac' hf, multiplesHom_apply]

/-- With positive success probability `q` and distinct multiples of `a`, each singleton
`{n • a}` has renewal mass `1 / q`, including the origin. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_apply_singleton_nsmul [MeasurableSingletonClass α]
    (ha : Function.Injective (fun n : ℕ ↦ n • a)) (hq : 0 < (q : ℝ)) (n : ℕ) :
    (bernoulliMeasure a 0 q).renewalMeasure {n • a} = (ENNReal.ofReal (q : ℝ))⁻¹ := by
  have hpre : multiplesHom α a ⁻¹' {n • a} = {n} := by
    ext m
    simp [ha.eq_iff]
  rw [renewalMeasure_bernoulliMeasure_eq_smul_map_count hq, smul_apply,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hpre]
  simp

end AddMonoid

variable {a : ℝ≥0}

/-- For a positive step `a` and positive success probability `q`, every lattice point
`n * a` has renewal mass `1 / q`, including the origin. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_apply_singleton_natCast_mul
    (ha : 0 < a) (hq : 0 < (q : ℝ)) (n : ℕ) :
    (bernoulliMeasure a 0 q).renewalMeasure {(n : ℝ≥0) * a} = (ENNReal.ofReal (q : ℝ))⁻¹ := by
  simpa only [nsmul_eq_mul] using
    renewalMeasure_bernoulliMeasure_apply_singleton_nsmul
      (IsAddTorsionFree.nsmul_left_injective ha.ne') hq n

/-- For a positive step and success probability `q > 0`, the origin has renewal mass `1 / q`. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_apply_singleton_zero (ha : 0 < a) (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure a 0 q).renewalMeasure {0} = (ENNReal.ofReal (q : ℝ))⁻¹ := by
  simpa using renewalMeasure_bernoulliMeasure_apply_singleton_natCast_mul ha hq 0

/-- For a positive step `a` and success probability `q > 0`, the first positive lattice
point has renewal mass `1 / q`. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_apply_singleton_step (ha : 0 < a) (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure a 0 q).renewalMeasure {a} = (ENNReal.ofReal (q : ℝ))⁻¹ := by
  simpa using renewalMeasure_bernoulliMeasure_apply_singleton_natCast_mul ha hq 1

/-- For unit steps on `ℝ≥0` and success probability `q > 0`, every natural-number point
has renewal mass `1 / q`. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_one_apply_singleton_natCast (hq : 0 < (q : ℝ)) (n : ℕ) :
    (bernoulliMeasure (1 : ℝ≥0) 0 q).renewalMeasure {(n : ℝ≥0)} =
      (ENNReal.ofReal (q : ℝ))⁻¹ := by
  simpa using renewalMeasure_bernoulliMeasure_apply_singleton_natCast_mul one_pos hq n

end TauCeti.Probability
