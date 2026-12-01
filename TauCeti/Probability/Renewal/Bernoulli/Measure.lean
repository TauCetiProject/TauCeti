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

In an additive monoid with jointly measurable addition, take the increment law to be the sum
of `q` times the Dirac measure at `a` and `1 - q` times the Dirac measure at zero, with `q > 0`.
The renewal measure sums Dirac measures at `n • a`, each with weight `1 / q`. The mass of a
measurable set counts the indices whose multiples lie in it, scaled by `1 / q`. For a positive
real step, the mass at zero includes the initial arrival and the cluster of zero-time arrivals.

For a positive real step, `renewalMeasure_bernoulliMeasure_real_Iic` gives the cumulative
mass on `[0, t]` as `(⌊t / a⌋₊ + 1) / q`. That formula determines the full measure and hence
the mass of any measurable set. This is the measure form of the two-point renewal
computation in Vincent Tassion, *Applied Stochastic Processes*, §5.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {q : unitInterval}

/-- Transport the Bernoulli renewal measure on `ℕ` along an additive homomorphism. -/
private theorem map_renewalMeasure_bernoulliMeasure_one_nat {α : Type*} [MeasurableSpace α]
    [AddMonoid α] [MeasurableAdd₂ α] (f : ℕ →+ α) :
    (bernoulliMeasure (1 : ℕ) 0 q).renewalMeasure.map f =
      (bernoulliMeasure (f 1) 0 q).renewalMeasure := by
  have hf : Measurable f := measurable_of_countable _
  rw [Measure.map_renewalMeasure _ f hf, map_bernoulliMeasure' _ _ hf, map_zero]

/-- For increments of one with probability `q > 0` and zero otherwise, the renewal
measure on `ℕ` is counting measure scaled by `1 / q`. -/
theorem renewalMeasure_bernoulliMeasure_one_nat (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure (1 : ℕ) 0 q).renewalMeasure =
      (ENNReal.ofReal (q : ℝ))⁻¹ • Measure.count := by
  let f := Nat.castAddMonoidHom ℝ≥0
  have hf : Measurable f := measurable_of_countable _
  have hmap (t : ℕ) : (bernoulliMeasure (1 : ℕ) 0 q).renewalMeasure (Iic t) =
      (bernoulliMeasure (1 : ℝ≥0) 0 q).renewalMeasure (Iic (t : ℝ≥0)) := by
    have hpre : f ⁻¹' Iic (t : ℝ≥0) = Iic t := by
      simp only [f, Nat.coe_castAddMonoidHom, Nat.preimage_Iic zero_le, Nat.floor_natCast]
    rw [← hpre, ← Measure.map_apply hf measurableSet_Iic,
      map_renewalMeasure_bernoulliMeasure_one_nat f]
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
  rw [map_renewalMeasure_bernoulliMeasure_one_nat,
    Measure.map_smul _ hf.aemeasurable] at h
  simpa using h

/-- With jointly measurable addition, the increment law given by `q` times the Dirac measure
at `a` plus `1 - q` times the Dirac measure at zero, with `q > 0`, has renewal measure given by
the sum of Dirac measures at `n • a` for `n : ℕ`, each with weight `1 / q`. If `a = 0`, all
terms are at the origin and their sum has infinite mass there. -/
theorem renewalMeasure_bernoulliMeasure (hq : 0 < (q : ℝ)) :
    (bernoulliMeasure a 0 q).renewalMeasure =
      (ENNReal.ofReal (q : ℝ))⁻¹ • Measure.sum (fun n : ℕ ↦ Measure.dirac (n • a)) := by
  have hf : Measurable (multiplesHom α a) := measurable_of_countable _
  rw [renewalMeasure_bernoulliMeasure_eq_smul_map_count hq, Measure.count,
    Measure.map_sum hf.aemeasurable]
  simp only [Measure.map_dirac' hf, multiplesHom_apply]

/-- The renewal mass of a measurable set is `1 / q` times the number of indices `n` for
which `n • a` lies in the set, with infinite mass when there are infinitely many such indices. -/
theorem renewalMeasure_bernoulliMeasure_apply (hq : 0 < (q : ℝ)) {s : Set α}
    (hs : MeasurableSet s) :
    (bernoulliMeasure a 0 q).renewalMeasure s =
      (ENNReal.ofReal (q : ℝ))⁻¹ * ((multiplesHom α a ⁻¹' s).encard : ℝ≥0∞) := by
  have hf : Measurable (multiplesHom α a) := measurable_of_countable _
  rw [renewalMeasure_bernoulliMeasure_eq_smul_map_count hq, smul_apply, smul_eq_mul,
    Measure.map_apply hf hs, Measure.count_apply (hf hs)]

/-- With positive success probability `q`, a measurable singleton `{n • a}` has renewal mass
`1 / q` if `n` is the unique index of that multiple. This includes the origin when it is
measurable as a singleton and its index is unique. -/
@[simp]
theorem renewalMeasure_bernoulliMeasure_apply_singleton_nsmul
    (hq : 0 < (q : ℝ)) (n : ℕ) (hs : MeasurableSet ({n • a} : Set α))
    (hn : ∀ m : ℕ, m • a = n • a → m = n) :
    (bernoulliMeasure a 0 q).renewalMeasure {n • a} = (ENNReal.ofReal (q : ℝ))⁻¹ := by
  have hpre : multiplesHom α a ⁻¹' {n • a} = {n} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩
    simpa only [mem_preimage, mem_singleton_iff, multiplesHom_apply] using hn
  simp [renewalMeasure_bernoulliMeasure_apply hq hs, hpre]

end AddMonoid

end TauCeti.Probability
