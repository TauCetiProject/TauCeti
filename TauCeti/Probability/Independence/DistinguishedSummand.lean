/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.Integration

/-!
# Sums of independent variables with one distinguished summand

Let `X i` be independent random variables with common law `μ` in an additive commutative monoid.
This file bounds the probability that a finite sum of the `X i` lies in a set `A` while at least one
of its summands lies in a set `E`. Conditioning on the summand in `E` leaves the sum of the other
summands, whose law is a convolution power of `μ` with one factor fewer, so the probability is at
most the number of summands times `μ E` times the largest mass which that convolution power gives to
a translate of `A`.

With `E` a neighbourhood of infinity this is the bound for *one big jump*: for heavy-tailed
variables, a sum is large mostly because one of its summands is, and the remaining summands only
have to hit a prescribed window.

## Main results

* `ProbabilityTheory.iIndepFun.measure_sum_mem_and_exists_mem_le`: the bound for a finite set of
  indices.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {X : ι → Ω → α}

/-- **A sum with one distinguished summand.** Let `X i` be independent with common law `μ`, and let
`A` and `E` be measurable. If the convolution power of `μ` with `#s - 1` factors gives mass at most
`b` to every translate `{r | y + r ∈ A}`, then the probability that the sum of `X i` over `s` lies
in `A` while `X i ∈ E` for some `i ∈ s` is at most `#s * μ E * b`. -/
theorem measure_sum_mem_and_exists_mem_le (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (s : Finset ι) {A E : Set α} (hA : MeasurableSet A) (hE : MeasurableSet E) {b : ℝ≥0∞}
    (hb : ∀ y, μ.convolutionPower (s.card - 1) {r | y + r ∈ A} ≤ b) :
    P {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∃ i ∈ s, X i ω ∈ E} ≤ s.card * μ E * b := by
  classical
  have := hindep.isProbabilityMeasure
  -- The part of the event on which a given summand lies in `E`.
  have hterm : ∀ i ∈ s, P {ω | ∑ j ∈ s, X j ω ∈ A ∧ X i ω ∈ E} ≤ μ E * b := fun i hi ↦ by
    have hR := hindep.hasLaw_finset_sum_convolutionPower hX (s.erase i)
    rw [Finset.card_erase_of_mem hi] at hR
    have hS : MeasurableSet {p : α × α | p.1 + p.2 ∈ A} := measurable_add hA
    have hind : IndepFun (X i) (∑ j ∈ s.erase i, X j) P :=
      (hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hX j).aemeasurable)
        (Finset.notMem_erase i s)).symm
    have key := hind.setLIntegral_comp_le_mul_lintegral (hX i).aemeasurable hR.aemeasurable hS
      (f := E.indicator 1) (measurable_one.indicator hE) (b := b)
      (.of_forall fun y ↦ by rw [hR.map_eq]; exact hb y)
    have hEi : NullMeasurableSet (X i ⁻¹' E) P := (hX i).aemeasurable.nullMeasurable hE
    have hcomp : (fun ω ↦ E.indicator (1 : α → ℝ≥0∞) (X i ω)) = (X i ⁻¹' E).indicator 1 := rfl
    have hEr (B : Set Ω) := hEi.mono_ac (Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := P) (s := B)))
    rw [hcomp, lintegral_indicator_one₀ hEi, lintegral_indicator_one₀ (hEr _),
      Measure.restrict_apply₀ (hEr _), ← Measure.map_apply_of_aemeasurable (hX i).aemeasurable hE,
      (hX i).map_eq, mul_comm] at key
    refine (measure_mono fun ω hω ↦ ?_).trans key
    simpa [Finset.add_sum_erase s (fun j ↦ X j ω) hi, and_comm] using hω
  calc P {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∃ i ∈ s, X i ω ∈ E}
      ≤ P (⋃ i ∈ s, {ω | ∑ j ∈ s, X j ω ∈ A ∧ X i ω ∈ E}) := measure_mono fun ω hω ↦ by
        obtain ⟨h, i, hi, hiE⟩ := hω
        exact mem_biUnion hi ⟨h, hiE⟩
    _ ≤ ∑ i ∈ s, P {ω | ∑ j ∈ s, X j ω ∈ A ∧ X i ω ∈ E} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, μ E * b := Finset.sum_le_sum hterm
    _ = s.card * μ E * b := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end ProbabilityTheory.iIndepFun
