/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Order.MinCoord
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of the largest coordinate

For a finite product of measures on vectors, consider the largest coordinate of the sum of
the vectors indexed by a finset. The factors may differ. The coordinates take values in a
linearly ordered additive commutative monoid with monotone addition.

* `Finset.integrable_maxCoord_sum` gives integrability for finite measures when the components
  of each selected vector are integrable and take values in a normed additive group with
  solid norm.
* `MeasureTheory.integrable_maxCoord` is the underlying fact for any function into finitely many
  coordinates, each of which is integrable.
* `Finset.ae_maxCoord_sum_le_sum` shows that if each selected vector has an almost sure
  upper bound on all its coordinates, the largest coordinate of the sum is almost surely
  at most the sum of these bounds. The measures need not be finite.
-/

public section

open MeasureTheory TauCeti

/-- For values in a linearly ordered normed additive commutative group with solid norm, the
largest coordinate of a function with integrable coordinates is integrable. -/
theorem MeasureTheory.integrable_maxCoord {Ω T α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype T] [Nonempty T] [NormedAddCommGroup α] [LinearOrder α] [HasSolidNorm α]
    [IsOrderedAddMonoid α] {f : Ω → T → α} (hf : ∀ s, Integrable (fun x ↦ f x s) μ) :
    Integrable (fun x ↦ maxCoord (f x)) μ := by
  simp only [maxCoord_def]
  exact integrable_finset_sup' Finset.univ_nonempty (f := fun s x ↦ f x s) fun s _ ↦ hf s

namespace Finset

variable {ι T α : Type*} [Fintype ι] [Fintype T] [Nonempty T] [MeasurableSpace α]
  {Q : ι → Measure (T → α)}

/-- For a linearly ordered normed additive commutative group with monotone addition and
solid norm, the largest coordinate of a sum is integrable under a product of finite measures
if every component of every summand is integrable under its own measure. -/
theorem integrable_maxCoord_sum [NormedAddCommGroup α] [LinearOrder α] [HasSolidNorm α]
    [IsOrderedAddMonoid α] [∀ i, IsFiniteMeasure (Q i)] (u : Finset ι)
    (hI : ∀ i ∈ u, ∀ s, Integrable (fun y ↦ y s) (Q i)) :
    Integrable (fun x ↦ maxCoord (∑ i ∈ u, x i)) (Measure.pi Q) := by
  refine integrable_maxCoord fun s ↦ ?_
  simp only [Finset.sum_apply]
  refine integrable_finsetSum u (f := fun i (x : ι → T → α) ↦ x i s) fun i hi ↦ ?_
  exact integrable_comp_eval (μ := Q) (i := i) (f := fun y ↦ y s) (hI i hi s)

/-- In a linearly ordered additive commutative monoid with monotone addition, if each selected
vector has all coordinates bounded above almost everywhere, the largest coordinate of their sum
is bounded by the sum of the bounds almost everywhere. -/
theorem ae_maxCoord_sum_le_sum [AddCommMonoid α] [LinearOrder α] [AddLeftMono α]
    (u : Finset ι) {b : ι → α} (hle : ∀ i ∈ u, ∀ᵐ y ∂Q i, ∀ s, y s ≤ b i) :
    ∀ᵐ x ∂Measure.pi Q, maxCoord (∑ i ∈ u, x i) ≤ ∑ i ∈ u, b i := by
  have h := Measure.ae_pi_of_ae (μ := Q) (p := fun i y ↦ i ∈ u → ∀ s, y s ≤ b i)
    fun i ↦ Filter.eventually_all.2 (hle i)
  filter_upwards [h] with x hx
  refine maxCoord_le_iff.2 fun s ↦ ?_
  rw [Finset.sum_apply]
  exact sum_le_sum fun i hi ↦ hx i hi s

end Finset
