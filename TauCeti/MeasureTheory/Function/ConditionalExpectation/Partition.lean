/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Discrete

/-!
# The conditional expectation for a finite partition

On a finite discrete space with counting measure, the σ-algebra pulled back along a map
`q : α → β` is the σ-algebra of the partition of `α` into the fibres of `q`. The conditional
expectation with respect to it averages over each fibre.

For an arbitrary finite measure and sub-σ-algebra of a finite discrete space, the conditional
expectation is still given by a single real matrix, the conditional expectations of the point
masses, for functions with values in every real Banach space. Operators assembled from conditional
expectations, such as martingale differences, therefore act on every Banach space by the same
scalar matrix.

## Main declarations

* `TauCeti.measurable_fiberAverage`: the fibre average `Function.fiberAverage q g` is
  measurable for the σ-algebra of the fibres of `q`.
* `TauCeti.condExp_comap_count`: on a finite discrete space with counting measure, the
  conditional expectation `μ[g | comap q ⊤]` of any function `g` is `fiberAverage q g`.
* `TauCeti.condExp_ae_eq_sum_smul`: on a finite discrete space, `μ[g | m]` is almost everywhere
  `x ↦ ∑ y, μ[fun z ↦ Pi.single z 1 | m] x y • g y`.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

section Partition

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

open Function

/-- The fibre average of `g` is measurable for the σ-algebra of the fibres of `q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation for the partition into the fibres of `q`.** On a finite
discrete space with counting measure, the conditional expectation with respect to the σ-algebra
pulled back along `q` averages over each fibre. -/
@[simp]
theorem condExp_comap_count (g : α → F) :
    (Measure.count : Measure α)[g | MeasurableSpace.comap q ⊤] = fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine funext (Measure.ae_count_iff.1 (ae_eq_condExp_of_forall_setIntegral_eq
    (MeasurableSpace.le_of_discrete _) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm)
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

end Partition

section Matrix

variable {α F : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The conditional expectation on a finite discrete space is a scalar matrix.** For a finite
measure `μ` and a sub-σ-algebra `m`, the conditional expectation of every function `g` with values
in a real Banach space is almost everywhere `x ↦ ∑ y, a x y • g y`, where
`a = μ[fun z ↦ Pi.single z 1 | m]` is the conditional expectation of the point masses. The matrix
`a` depends neither on `g` nor on its target space. -/
theorem condExp_ae_eq_sum_smul (μ : Measure α) [IsFiniteMeasure μ] (m : MeasurableSpace α)
    (g : α → F) :
    μ[g | m] =ᵐ[μ] fun x ↦ ∑ y, μ[fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ) | m] x y • g y := by
  -- `g` is the image of the point masses under the linear map `c ↦ ∑ y, c y • g y`.
  set L : (α → ℝ) →L[ℝ] F := ∑ y, (ContinuousLinearMap.proj y).smulRight (g y)
  have hL (c : α → ℝ) : L c = ∑ y, c y • g y := by simp [L]
  have hg : L ∘ (fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ)) = g := by
    funext z
    simp [hL, Pi.single_apply, ite_smul]
  have h := L.comp_condExp_comm (m := m) (μ := μ) (f := fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ))
    Integrable.of_finite
  rw [hg] at h
  filter_upwards [h] with x hx
  rw [← hx, Function.comp_apply, hL]

end Matrix

end TauCeti
