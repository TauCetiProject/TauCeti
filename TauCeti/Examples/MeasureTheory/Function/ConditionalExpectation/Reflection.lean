/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Symmetry

/-!
# Conditional expectations given a function symmetric about the midpoint of the unit interval

On the unit interval with Lebesgue measure, `x (1 - x)` and `(x - 1/2)²` take the same value exactly
at the points `x` and `1 - x`. The conditional expectation given one of them averages over these two
points.

For an arbitrary measure on the line and the function `min x (1 - x)` on `[0, 1]`, extended by zero,
in general no such formula holds, but the conditional expectation still takes the same value at `x`
and `1 - x`.

## Main results

* `MeasureTheory.IntegrableOn.condExp_comap_mul_one_sub_ae_eq`:
  `E[ξ | x (1 - x)] = (ξ x + ξ (1 - x)) / 2` for integrable `ξ`.
* `TauCeti.condExp_comap_sub_half_sq_ae_eq`: for `ξ x = 2 x²` and `η x = (x - 1/2)²`,
  `E[ξ | η] = 2 η + 1/2`, that is `x² + (1 - x)²`.
* `MeasureTheory.Measure.exists_measurable_condExp_comap_tent_eq_comp`: for any measure on `ℝ`, the
  conditional expectation given `min x (1 - x)` on `[0, 1]`, extended by zero, is a Borel function
  of it. It is symmetric about `1/2` on `[0, 1]` and constant off `[0, 1]`.

## References

* A. H. Dooley, *Pure Mathematics IV — Outline notes on Stochastic Differential Equations*,
  MATH5695, University of New South Wales, 1995–1998, with modifications by B. R. F. Jefferies,
  2000–2001, Assignment 1, Problem 3, for the model `ξ x = 2 x²`, `η x = (x - 1/2)²`.
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- For Lebesgue measure on the unit interval and an integrable `ξ`, the conditional expectation of
`ξ` given `x (1 - x)` is `(ξ x + ξ (1 - x)) / 2`. -/
theorem _root_.MeasureTheory.IntegrableOn.condExp_comap_mul_one_sub_ae_eq {ξ : ℝ → ℝ}
    (hξ : IntegrableOn ξ (Icc 0 1)) :
    (volume.restrict (Icc 0 1))[ξ | MeasurableSpace.comap (fun x : ℝ ↦ x * (1 - x)) inferInstance]
      =ᵐ[volume.restrict (Icc 0 1)] fun x ↦ (ξ x + ξ (1 - x)) / 2 := by
  refine (condExp_comap_ae_eq_half_smul_add (r := fun t ↦ (1 + √(1 - 4 * t)) / 2) (by fun_prop)
    (by fun_prop) (fun x ↦ ?_)
    (volume.measurePreserving_sub_left_restrict 1 fun _ ↦ Icc.mem_iff_one_sub_mem.symm)
    (fun x y ↦ by grind) hξ).trans (.of_forall fun x ↦ by simp [div_eq_inv_mul])
  -- `(1 + √(1 - 4 t)) / 2` is the larger root of `x (1 - x) = t`
  have h := Real.sq_sqrt (show 0 ≤ 1 - 4 * (x * (1 - x)) by linarith [sq_nonneg (1 - 2 * x)])
  linear_combination -h / 4

/-- For Lebesgue measure on the unit interval, the conditional expectation of `2 x²` given
`η x = (x - 1/2)²` is `2 η + 1/2`, which is `x² + (1 - x)²`. -/
theorem condExp_comap_sub_half_sq_ae_eq :
    (volume.restrict (Icc 0 1))[fun x : ℝ ↦ 2 * x ^ 2 |
        MeasurableSpace.comap (fun x : ℝ ↦ (x - 1 / 2) ^ 2) inferInstance]
      =ᵐ[volume.restrict (Icc 0 1)] fun x ↦ 2 * (x - 1 / 2) ^ 2 + 1 / 2 := by
  refine (condExp_comap_ae_eq_half_smul_add (r := fun t ↦ 1 / 2 + √t) (by fun_prop) (by fun_prop)
    (fun x ↦ ?_)
    (volume.measurePreserving_sub_left_restrict 1 fun _ ↦ Icc.mem_iff_one_sub_mem.symm)
    (fun x y ↦ by grind)
    (Continuous.integrableOn_Icc (by fun_prop))).trans (.of_forall fun x ↦ ?_)
  · rw [add_sub_cancel_left, Real.sq_sqrt (sq_nonneg _)]
  · simp only [smul_eq_mul]
    ring

/-- Let `η x = min x (1 - x)` on `[0, 1]` and `η = 0` elsewhere. For every measure `P` on `ℝ` and
every `ξ`, the conditional expectation `E[ξ | η]` is `g ∘ η` for a Borel function `g`. It takes the
same value at `x` and `1 - x` for `x ∈ [0, 1]`, and the value `g 0` off `[0, 1]`. The measure need
not be symmetric about `1/2`. -/
theorem _root_.MeasureTheory.Measure.exists_measurable_condExp_comap_tent_eq_comp (P : Measure ℝ)
    (ξ η : ℝ → ℝ) (hη : η = (Icc 0 1).indicator fun x ↦ min x (1 - x)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ P[ξ | MeasurableSpace.comap η inferInstance] = g ∘ η ∧
      (∀ x ∈ Icc (0 : ℝ) 1, P[ξ | MeasurableSpace.comap η inferInstance] (1 - x) =
        P[ξ | MeasurableSpace.comap η inferInstance] x) ∧
      ∀ x ∉ Icc (0 : ℝ) 1, P[ξ | MeasurableSpace.comap η inferInstance] x = g 0 := by
  obtain ⟨g, hg, h⟩ := (stronglyMeasurable_condExp (μ := P) (f := ξ)
    (m := MeasurableSpace.comap η inferInstance)).exists_eq_measurable_comp
  refine ⟨g, hg.measurable, h, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [h]
    simp [hη, hx, Icc.one_sub_mem hx, min_comm, -mem_Icc]
  · rw [h]
    simp [hη, hx, -mem_Icc]

end TauCeti
