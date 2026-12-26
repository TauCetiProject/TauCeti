/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.ConditionalProbability

/-!
# Conditional probabilities as averages over fibres

Let `f` be a map to a countable type with null-measurable fibres, and let `A` be a set of values
such that the event `f ∈ A` has finite mass. By the law of total probability, the conditional
probability of an event given `f ∈ A`, when `f ∈ A` has positive mass, is an average of its
conditional probabilities given `f = y`, over the values `y ∈ A` of positive mass. This file proves
this formula and draws two consequences.

* Bounds on the conditional probabilities given `f = y`, for `y ∈ A`, hold given `f ∈ A`.
* If the conditional probability given `f = y` converges as `y` tends to infinity, or along any
  other filter, then so does the conditional probability given `f ∈ A`, for sets `A` that tend to
  infinity, with the same limit. So a limit theorem for a random object conditioned on the exact
  value of a discrete statistic gives one for the object conditioned on a large value of it.

## Main results

* `MeasureTheory.Measure.cond_preimage_mul_eq_tsum`: the law of total probability given `f ∈ A`.
* `MeasureTheory.Measure.le_cond_preimage` and `MeasureTheory.Measure.cond_preimage_le`: the bounds.
* `Filter.Tendsto.cond_preimage`: the convergence.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

variable {Ω γ : Type*} [MeasurableSpace Ω]

namespace MeasureTheory.Measure

variable (μ : Measure Ω) {f : Ω → γ} {A : Set γ} {t : Set Ω}

/-- The restriction of a measure to the preimage of a countable set is the sum of its restrictions
to the fibres over this set, if these are null-measurable. -/
private theorem restrict_preimage_eq_sum (hA : A.Countable)
    (hf : ∀ y ∈ A, NullMeasurableSet (f ⁻¹' {y}) μ) :
    μ.restrict (f ⁻¹' A) = sum fun y : A ↦ μ.restrict (f ⁻¹' {↑y}) := by
  have := hA.to_subtype
  rw [← restrict_iUnion_ae
    (fun y z hyz ↦ (pairwise_disjoint_fiber f (Subtype.coe_ne_coe.2 hyz)).aedisjoint)
    fun y ↦ hf y y.property, ← preimage_iUnion, iUnion_of_singleton_coe]

/-- The version of `MeasureTheory.tsum_measure_preimage_singleton` for null-measurable fibres. -/
private theorem tsum_measure_preimage_singleton₀ (hA : A.Countable)
    (hf : ∀ y ∈ A, NullMeasurableSet (f ⁻¹' {y}) μ) :
    ∑' y : A, μ (f ⁻¹' {↑y}) = μ (f ⁻¹' A) := by
  have := hA.to_subtype
  simpa [sum_apply_of_countable] using (congrArg (· univ) (μ.restrict_preimage_eq_sum hA hf)).symm

/-- To compare two sums weighted by the masses of the fibres of `f` over `A`, it is enough to
compare the terms of the fibres of positive mass. -/
private theorem tsum_mul_measure_preimage_singleton_le {p q : γ → ℝ≥0∞}
    (h : ∀ y ∈ A, μ (f ⁻¹' {y}) ≠ 0 → p y ≤ q y) :
    ∑' y : A, p y * μ (f ⁻¹' {↑y}) ≤ ∑' y : A, q y * μ (f ⁻¹' {↑y}) := by
  refine tsum_le_tsum fun y ↦ ?_
  by_cases hy : μ (f ⁻¹' {↑y}) = 0
  · simp [hy]
  · gcongr
    exact h y y.property hy

/-- **The law of total probability given `f ∈ A`.** If `A` is countable, the fibres of `f` over `A`
are null-measurable and `f ∈ A` has finite mass, then the conditional probability of `t` given
`f ∈ A` is the average of its conditional probabilities given `f = y`, for `y ∈ A`, with weights the
masses of the events `f = y`. The event `t` need not be measurable. -/
theorem cond_preimage_mul_eq_tsum (hA : A.Countable)
    (hf : ∀ y ∈ A, NullMeasurableSet (f ⁻¹' {y}) μ) (htop : μ (f ⁻¹' A) ≠ ∞) (t : Set Ω) :
    μ[t | f ⁻¹' A] * μ (f ⁻¹' A) = ∑' y : A, μ[t | f ⁻¹' {↑y}] * μ (f ⁻¹' {↑y}) := by
  have := hA.to_subtype
  have hfin (y : A) : μ (f ⁻¹' {↑y}) ≠ ∞ :=
    measure_ne_top_of_subset (preimage_mono (singleton_subset_iff.2 y.property)) htop
  have h := congrArg (· t) (μ.restrict_preimage_eq_sum hA hf)
  simp only [sum_apply_of_countable, ← measure_smul_cond htop, ← measure_smul_cond (hfin _),
    smul_apply, smul_eq_mul] at h
  simpa only [mul_comm] using h

/-- If `A` is countable, the fibres of `f` over `A` are null-measurable, and the conditional
probabilities of `t` given `f = y` are at least `a` for all `y ∈ A` for which `f = y` has positive
mass, then so is its conditional probability given `f ∈ A`, an event assumed to have positive finite
mass. The event `t` need not be measurable. -/
theorem le_cond_preimage {a : ℝ≥0∞} (hA : A.Countable)
    (hf : ∀ y ∈ A, NullMeasurableSet (f ⁻¹' {y}) μ) (h0 : μ (f ⁻¹' A) ≠ 0)
    (htop : μ (f ⁻¹' A) ≠ ∞) (h : ∀ y ∈ A, μ (f ⁻¹' {y}) ≠ 0 → a ≤ μ[t | f ⁻¹' {y}]) :
    a ≤ μ[t | f ⁻¹' A] := by
  rw [← ENNReal.mul_le_mul_iff_left h0 htop, μ.cond_preimage_mul_eq_tsum hA hf htop,
    ← μ.tsum_measure_preimage_singleton₀ hA hf, ← ENNReal.tsum_mul_left]
  exact μ.tsum_mul_measure_preimage_singleton_le h

/-- If `A` is countable, the fibres of `f` over `A` are null-measurable, and the conditional
probabilities of `t` given `f = y` are at most `b` for all `y ∈ A` for which `f = y` has positive
mass, then so is its conditional probability given `f ∈ A`. This holds also when `f ∈ A` has mass
zero or infinity, since the conditional measure is then zero. The event `t` need not be
measurable. -/
theorem cond_preimage_le {b : ℝ≥0∞} (hA : A.Countable)
    (hf : ∀ y ∈ A, NullMeasurableSet (f ⁻¹' {y}) μ)
    (h : ∀ y ∈ A, μ (f ⁻¹' {y}) ≠ 0 → μ[t | f ⁻¹' {y}] ≤ b) :
    μ[t | f ⁻¹' A] ≤ b := by
  by_cases h0 : μ (f ⁻¹' A) = 0
  · simp [ProbabilityTheory.cond_eq_zero.2 (.inr h0)]
  by_cases htop : μ (f ⁻¹' A) = ∞
  · simp [ProbabilityTheory.cond_eq_zero.2 (.inl htop)]
  rw [← ENNReal.mul_le_mul_iff_left h0 htop, μ.cond_preimage_mul_eq_tsum hA hf htop,
    ← μ.tsum_measure_preimage_singleton₀ hA hf, ← ENNReal.tsum_mul_left]
  exact μ.tsum_mul_measure_preimage_singleton_le h

end MeasureTheory.Measure

/-- **Limits of conditional probabilities given a large value of a discrete statistic.** Suppose
that the conditional probability of an event `t` given `f = y` converges to `c` as `y` tends to `L`
among the values of positive mass. If the sets `A i` tend to `L`, in the sense that every member of
`L` eventually contains `A i`, then the conditional probability of `t` given `f ∈ A i` converges to
`c`. Here `f` takes values in a countable type, and `f = y` is null-measurable for `L`-almost all
`y`. The events `f ∈ A i` are assumed to have positive finite mass eventually. The event `t` need
not be measurable. -/
theorem Filter.Tendsto.cond_preimage [Countable γ] {ι : Type*} {μ : Measure Ω} {f : Ω → γ}
    {t : Set Ω} {c : ℝ≥0∞} {L : Filter γ} {l : Filter ι} {A : ι → Set γ}
    (h : Tendsto (fun y ↦ μ[t | f ⁻¹' {y}]) (L ⊓ 𝓟 {y | μ (f ⁻¹' {y}) ≠ 0}) (𝓝 c))
    (hf : ∀ᶠ y in L, NullMeasurableSet (f ⁻¹' {y}) μ) (hA : Tendsto A l L.smallSets)
    (h0 : ∀ᶠ i in l, μ (f ⁻¹' A i) ≠ 0) (htop : ∀ᶠ i in l, μ (f ⁻¹' A i) ≠ ∞) :
    Tendsto (fun i ↦ μ[t | f ⁻¹' A i]) l (𝓝 c) := by
  have hmem {p : γ → Prop} (hp : ∀ᶠ y in L ⊓ 𝓟 {y | μ (f ⁻¹' {y}) ≠ 0}, p y) :
      ∀ᶠ i in l, ∀ y ∈ A i, μ (f ⁻¹' {y}) ≠ 0 → p y :=
    hA.eventually (eventually_inf_principal.1 hp).smallSets
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a', ha', hc⟩ := exists_between ha
    filter_upwards [hA.eventually hf.smallSets, hmem (h.eventually_const_le hc), h0, htop]
      with i hif hi hi0 hitop
    exact ha'.trans_le (μ.le_cond_preimage (A i).to_countable hif hi0 hitop hi)
  · obtain ⟨b', hc, hb'⟩ := exists_between hb
    filter_upwards [hA.eventually hf.smallSets, hmem (h.eventually_le_const hc)] with i hif hi
    exact (μ.cond_preimage_le (A i).to_countable hif hi).trans_lt hb'
