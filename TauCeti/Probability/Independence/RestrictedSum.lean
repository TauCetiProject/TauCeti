/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Sums of independent variables with every summand in a prescribed set

Let `X i` be independent random variables with common law `μ` in a commutative additive monoid. The
law of a sum of `n` of them, on the event that every summand lies in a set `B`, is the `n`-th
convolution power of the restriction of `μ` to `B`. For real summands and `B` a half-line, this
turns the joint probability of a value of the sum and an upper bound for the largest summand into
the mass of a convolution power of a truncated law.

## Main results

* `ProbabilityTheory.iIndepFun.measure_sum_mem_and_forall_mem`: the identity for a finite set of
  indices.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory.iIndepFun

variable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [AddCommMonoid α]
  [MeasurableAdd₂ α] {P : Measure Ω} {μ : Measure α} {X : ι → Ω → α}

/-- **The law of a sum with every summand in `B`.** If the `X i` are independent with common law
`μ`, the probability that the sum of `X i` over `s` lies in `A` while `X i ∈ B` for every `i ∈ s` is
the mass of `A` under the convolution power, with `#s` factors, of the restriction of `μ` to `B`. -/
theorem measure_sum_mem_and_forall_mem (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (s : Finset ι) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∀ i ∈ s, X i ω ∈ B} =
      (μ.restrict B).convolutionPower s.card A := by
  have := hindep.isProbabilityMeasure
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · by_cases h0 : (0 : α) ∈ A <;> simp [h0, Measure.dirac_apply' _ hA]
  have : IsProbabilityMeasure μ := (hX i₀).isProbabilityMeasure_iff.1 ‹_›
  -- The summands with index in `s` have joint law the product of copies of `μ`.
  have hlaw : P.map (fun ω (i : s) ↦ X i ω) = Measure.pi fun _ ↦ μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : s ↦ (hX i).aemeasurable).1
      (hindep.precomp Subtype.val_injective)]
    simp only [(hX _).map_eq]
  have hsum : Measurable fun x : s → α ↦ ∑ i, x i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hset : {ω | ∑ i ∈ s, X i ω ∈ A ∧ ∀ i ∈ s, X i ω ∈ B} =
      (fun ω (i : s) ↦ X i ω) ⁻¹' ((fun x ↦ ∑ i, x i) ⁻¹' A ∩ univ.pi fun _ ↦ B) := by
    ext ω
    simp [Finset.sum_attach s fun i ↦ X i ω]
  rw [hset, ← Measure.map_apply_of_aemeasurable
      (.of_eval fun i : s ↦ (hX i).aemeasurable)
      ((hsum hA).inter (.univ_pi fun _ ↦ hB)), hlaw,
    ← Measure.restrict_apply (hsum hA), Measure.restrict_pi_pi, ← Measure.map_apply hsum hA,
    Measure.map_sum_pi_eq_convolutionPower, Fintype.card_coe]

end ProbabilityTheory.iIndepFun
