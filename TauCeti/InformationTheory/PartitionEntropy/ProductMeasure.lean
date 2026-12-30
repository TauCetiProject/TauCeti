/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.InformationTheory.PartitionEntropy
import Mathlib.Probability.HasLaw
import TauCeti.InformationTheory.LabelEntropy.Gibbs
import TauCeti.InformationTheory.PartitionEntropy.Finite

/-!
# Partition entropy of a product coordinate

A coordinate under a product probability has the same entropy as its marginal law. For the power of
a law with Gibbs weights `exp (f a) / ∑ b, exp (f b)` on a finite alphabet, the entropy of the law
and the mean of `f` at a coordinate add up to `log (∑ b, exp (f b))`
(`TauCeti.countablePartitionEntropy_add_integral_eval_infinitePi`).
-/

public section

namespace TauCeti

open MeasureTheory

/-- The entropy of evaluating a coordinate under the product probability is the entropy of the
coordinate's own law. -/
theorem countablePartitionEntropy_eval_infinitePi {ι : Type*} {A : ι → Type*}
    [∀ i, MeasurableSpace (A i)] (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (i : ι) [MeasurableSingletonClass (A i)] :
    countablePartitionEntropy (Measure.infinitePi p) (fun x ↦ x i) =
      countablePartitionEntropy (p i) id := by
  have h : MeasurePreserving (fun x : (∀ j, A j) ↦ x i) (Measure.infinitePi p) (p i) :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval p i⟩
  simpa only [Function.id_comp] using countablePartitionEntropy_comp_of_measurePreserving h
    (a := id) measurable_id

/-- **Gibbs' formula for a product measure.** Let `p` be a probability on a finite alphabet with
point masses `exp (f a) / ∑ b, exp (f b)`. The entropy of `p` and the mean of `x ↦ f (x i)` under
the product of copies of `p` add up to `log (∑ b, exp (f b))`. -/
theorem countablePartitionEntropy_add_integral_eval_infinitePi {ι α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : α → ℝ} {p : Measure α}
    [IsProbabilityMeasure p] (hp : ∀ a, p.real {a} = Real.exp (f a) / ∑ b, Real.exp (f b)) (i : ι) :
    (countablePartitionEntropy p id : EReal) +
      (∫ x : ι → α, f (x i) ∂Measure.infinitePi (fun _ ↦ p) : ℝ) =
        (Real.log (∑ b, Real.exp (f b)) : EReal) := by
  have hint : ∫ x : ι → α, f (x i) ∂Measure.infinitePi (fun _ ↦ p) = ∫ a, f a ∂p :=
    (measurePreserving_eval_infinitePi (fun _ ↦ p) i).hasLaw.integral_comp .of_discrete
  rw [countablePartitionEntropy_eq_ofReal_labelEntropy, EReal.coe_ennreal_ofReal,
    max_eq_left (labelEntropy_nonneg _), hint, ← EReal.coe_add,
    labelEntropy_add_integral_of_measureReal_singleton_eq hp Function.injective_id]

end TauCeti
