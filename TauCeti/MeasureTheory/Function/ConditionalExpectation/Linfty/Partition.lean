/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Linfty.Basic
public import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.Lp.Basic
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
* `TauCeti.condExpLinftyCLM_comap_count_ae_eq_fiberAverage`: on a finite discrete space with
  counting measure, `E[g | q] = fiberAverage q g`.
* `TauCeti.condExpLinftyCLM_comap_count_toLp`: the formula above for the `L∞` class
  `MemLp.of_discrete.toLp f` of a function `f`.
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

section FiberAverage

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

/-- The average `#{y | q y = q x}⁻¹ • ∑_{q y = q x} g y` of `g` over the fibre of `q` through
`x`. -/
def fiberAverage (g : α → E) (x : α) : E :=
  ((Finset.univ.filter (fun y ↦ q y = q x)).card : ℝ)⁻¹ •
    ∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y

/-- The defining formula of the fibre average. -/
theorem fiberAverage_def (g : α → E) (x : α) :
    fiberAverage q g x = ((Finset.univ.filter (fun y ↦ q y = q x)).card : ℝ)⁻¹ •
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = q x), g y := by
  rw [fiberAverage]

/-- The fibre average factors through `q`: it is the average over the fibre `q ⁻¹' {b}`,
evaluated at `b = q x`. -/
theorem fiberAverage_eq_comp (g : α → E) :
    fiberAverage q g = (fun b ↦ ((Finset.univ.filter (fun y ↦ q y = b)).card : ℝ)⁻¹ •
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y) ∘ q := by
  funext x
  rw [fiberAverage_def, Function.comp_apply]

/-- The fibre average is constant on each fibre of `q`. -/
theorem fiberAverage_eq_of_eq (g : α → E) {x y : α} (h : q x = q y) :
    fiberAverage q g x = fiberAverage q g y := by
  simp only [fiberAverage, h]

/-- Summing the fibre average over a fibre of `q` gives the sum of `g` over it. -/
theorem sum_filter_fiberAverage (g : α → E) (b : β) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), fiberAverage q g y =
      ∑ y ∈ Finset.univ.filter (fun y ↦ q y = b), g y := by
  rcases (Finset.univ.filter (fun y ↦ q y = b)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp only [h, Finset.sum_empty]
  have hb : q x = b := (Finset.mem_filter.1 hx).2
  subst hb
  rw [Finset.sum_congr rfl fun y hy ↦ fiberAverage_eq_of_eq q g (Finset.mem_filter.1 hy).2,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, fiberAverage,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨x, hx⟩))]

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α] (𝕜 : Type*) [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace 𝕜 F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation on `L∞` with respect to the
σ-algebra pulled back along `q` averages over each fibre. -/
theorem condExpLinftyCLM_comap_count_ae_eq_fiberAverage
    (g : Lp F ∞ (Measure.count : Measure α)) :
    (condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count g : α → F) =ᵐ[Measure.count] fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine (ae_eq_condExpLinftyCLM_of_forall_setIntegral_eq 𝕜 g
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

/-- On a finite discrete space with counting measure, the conditional expectation on `L∞` for
the fibres of `q` of the class of `f` is the class of the fibre average of `f`. -/
theorem condExpLinftyCLM_comap_count_toLp (f : α → F) :
    condExpLinftyCLM 𝕜 F (MeasurableSpace.le_of_discrete (MeasurableSpace.comap q ⊤))
        Measure.count (MemLp.of_discrete.toLp f) = MemLp.of_discrete.toLp (fiberAverage q f) := by
  have hf : ⇑(MemLp.of_discrete.toLp f : Lp F ∞ (Measure.count : Measure α)) = f :=
    funext MemLp.of_discrete.toLp_count_apply
  refine Lp.ext ((condExpLinftyCLM_comap_count_ae_eq_fiberAverage q 𝕜 _).trans
    (Measure.ae_count_iff.2 fun x ↦ ?_))
  rw [hf, MemLp.toLp_count_apply]

end FiberAverage

end TauCeti
