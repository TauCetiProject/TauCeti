/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The conditional expectation on `L∞` for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation on `L∞` with respect to it averages over each fibre.

## Main declarations

* `MeasurableSpace.le_of_discrete`: every σ-algebra on a discrete measurable space is a
  sub-σ-algebra.
* `TauCeti.fiberAverage q g`: the average of `g` over the fibre of `q` through a point.
* `TauCeti.condExpLinftyCLM_comap_count`: on a finite discrete space with counting measure,
  `E[g | q] = fiberAverage q g`.
* `TauCeti.toLpCount p f`: the class in `Lp` for counting measure of a function on a finite
  discrete space, and `TauCeti.condExpLinftyCLM_toLpCount`, the formula above for such classes.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasurableSpace

/-- On a discrete measurable space, every σ-algebra is contained in the ambient one. -/
theorem le_of_discrete {α : Type*} [mα : MeasurableSpace α] [hα : DiscreteMeasurableSpace α]
    (m : MeasurableSpace α) : m ≤ mα :=
  fun s _ ↦ hα.forall_measurableSet s

end MeasurableSpace

namespace TauCeti

section ToLpCount

variable {α E : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Finite α]
  [NormedAddCommGroup E]

/-- The class in `Lp` for counting measure of a function on a finite discrete space. -/
def toLpCount (p : ℝ≥0∞) (f : α → E) : Lp E p (Measure.count : Measure α) :=
  (MemLp.of_discrete (f := f)).toLp f

/-- The class `toLpCount p f` is represented by `f` itself. -/
@[simp]
theorem coeFn_toLpCount (p : ℝ≥0∞) (f : α → E) : ⇑(toLpCount p f) = f :=
  funext (Measure.ae_count_iff.1 (MemLp.coeFn_toLp _))

/-- Distinct functions have distinct classes `toLpCount p f`. -/
theorem toLpCount_injective (p : ℝ≥0∞) :
    Function.Injective (toLpCount p : (α → E) → Lp E p (Measure.count : Measure α)) := by
  intro f g h
  rw [← coeFn_toLpCount p f, ← coeFn_toLpCount p g, h]

end ToLpCount

section FiberAverage

variable {α β : Type*} [Fintype α] [DecidableEq β] (q : α → β)

/-- The average `(∑_{q y = q x} g y) / #{y | q y = q x}` of `g` over the fibre of `q` through
`x`. -/
def fiberAverage (g : α → ℝ) (x : α) : ℝ :=
  (∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y) /
    (Finset.univ.filter (fun y ↦ q y = q x)).card

/-- The defining formula of the fibre average. -/
theorem fiberAverage_def (g : α → ℝ) (x : α) :
    fiberAverage q g x = (∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y) /
      (Finset.univ.filter (fun y ↦ q y = q x)).card := by
  rw [fiberAverage]

/-- The fibre average is constant on each fibre of `q`. -/
theorem fiberAverage_eq_of_eq (g : α → ℝ) {x y : α} (h : q x = q y) :
    fiberAverage q g x = fiberAverage q g y := by
  simp only [fiberAverage, h]

/-- Summing the fibre average over a fibre of `q` gives the sum of `g` over it. -/
theorem sum_filter_fiberAverage (g : α → ℝ) (b : β) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), fiberAverage q g y =
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y := by
  rcases (Finset.univ.filter (fun y ↦ q y = b)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp only [h, Finset.sum_empty]
  have hb : q x = b := (Finset.mem_filter.1 hx).2
  subst hb
  rw [Finset.sum_congr rfl fun y hy ↦ fiberAverage_eq_of_eq q g (Finset.mem_filter.1 hy).2,
    Finset.sum_const, nsmul_eq_mul, fiberAverage,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, hx⟩))]

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage (g : α → ℝ) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) :=
  (measurable_from_top (f := fun b ↦ (∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y) /
    (Finset.univ.filter (fun y ↦ q y = b)).card)).comp (comap_measurable q)

/-- A sum of `f` over the preimage of `S` under `q`, regrouped along the fibres of `q`. -/
private theorem sum_indicator_preimage {M : Type*} [AddCommMonoid M] (S : Set β) (f : α → M) :
    ∑ x, (q ⁻¹' S).indicator f x = ∑ b ∈ Finset.univ.image q,
      S.indicator (fun b ↦ ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), f y) b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image q) (g := q)
    (fun x _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb]
    refine Finset.sum_congr rfl fun y hy ↦ Set.indicator_of_mem ?_ _
    rwa [Set.mem_preimage, (Finset.mem_filter.1 hy).2]
  · rw [Set.indicator_of_notMem hb]
    refine Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem ?_ _
    rwa [Set.mem_preimage, (Finset.mem_filter.1 hy).2]

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation on `L∞` with respect to the
σ-algebra pulled back along `q` averages over each fibre. -/
theorem condExpLinftyCLM_comap_count (g : Lp ℝ ∞ (Measure.count : Measure α)) :
    (condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count g : α → ℝ) =ᵐ[Measure.count] fiberAverage q g := by
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq ℝ g
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    (measurable_fiberAverage q g).stronglyMeasurable.aestronglyMeasurable).symm
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, sum_indicator_preimage, sum_filter_fiberAverage]

/-- On a finite discrete space with counting measure, the conditional expectation on `L∞` for
the fibres of `q` of the class of `f` is the class of the fibre average of `f`. -/
theorem condExpLinftyCLM_toLpCount (f : α → ℝ) :
    condExpLinftyCLM ℝ ℝ (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count (toLpCount ∞ f) = toLpCount ∞ (fiberAverage q f) := by
  refine Lp.ext ((condExpLinftyCLM_comap_count q _).trans ?_)
  rw [coeFn_toLpCount, coeFn_toLpCount]

end FiberAverage

end TauCeti
