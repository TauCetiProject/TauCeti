/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2

/-!
# Partial integrals over finite product measures in `L²`

For a function `T` on a finite product of probability spaces, integrating out every coordinate but
the `i`-th gives the function `a ↦ ∫ y, T (Function.update y i a)`. For integrable `T` it is,
almost everywhere, a version of the conditional expectation of `T` given the `i`-th coordinate.
This file shows that it is square-integrable when `T` is, for finite factors: it is the integral
operator of the square-integrable kernel `(a, y) ↦ T (update y i a)` applied to the constant `1`.

## Main results

* `TauCeti.memLp_comp_eval`: a function of one coordinate is in `Lᵖ` of a product of finite
  measures when it is in `Lᵖ` of that coordinate's factor.
* `TauCeti.memLp_integral_update`: the partial integral of a square-integrable function, as a
  function of the remaining coordinate, is square-integrable.
-/

public section

open MeasureTheory Function

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

omit [DecidableEq ι] in
/-- A function of one coordinate, `x ↦ f (xᵢ)`, is in `Lᵖ` of a product of finite measures when
`f` is in `Lᵖ` of the `i`-th factor; this is the `Lᵖ` form of
`MeasureTheory.integrable_comp_eval`. -/
theorem memLp_comp_eval (P : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (P i)] {E : Type*}
    [NormedAddCommGroup E] {p : ENNReal} {i : ι} {f : α i → E} (hf : MemLp f p (P i)) :
    MemLp (fun x ↦ f (x i)) p (Measure.pi P) := by
  classical
  refine MemLp.comp_of_map ?_ (measurable_pi_apply i).aemeasurable
  rw [Measure.pi_map_eval]
  exact hf.smul_measure (ENNReal.prod_ne_top fun j _ ↦ measure_ne_top _ _)

/-- The partial integral `a ↦ ∫ y, T (update y i a)` of a square-integrable function `T` on a
product of finite measures is square-integrable. When every factor is a probability measure, so
that the coordinates are independent, it is almost everywhere a version of `a ↦ E(T | Xᵢ = a)`. -/
theorem memLp_integral_update {𝕜 : Type*} [RCLike 𝕜] (P : ∀ i, Measure (α i))
    [∀ i, IsFiniteMeasure (P i)] {T : (∀ i, α i) → 𝕜} (hT : MemLp T 2 (Measure.pi P)) (i : ι) :
    MemLp (fun a ↦ ∫ y, T (update y i a) ∂(Measure.pi P)) 2 (P i) := by
  -- The refresh pushes `Measure.pi P ⊗ P i` forward to a finite multiple of `Measure.pi P`.
  have hF : MemLp (fun q : (∀ j, α j) × α i ↦ T (update q.1 i q.2)) 2
      ((Measure.pi P).prod (P i)) := by
    refine MemLp.comp_of_map ?_ measurable_update'.aemeasurable
    rw [map_update_prod_pi]
    exact hT.smul_measure (measure_ne_top _ _)
  have hF' : MemLp (fun p : α i × (∀ j, α j) ↦ T (update p.2 i p.1)) 2
      ((P i).prod (Measure.pi P)) :=
    hF.comp_measurePreserving (Measure.measurePreserving_swap (μ := P i) (ν := Measure.pi P))
  simpa using memLp_integral_mul hF' (memLp_const (1 : 𝕜))

end TauCeti
