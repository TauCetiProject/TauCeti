/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Inversion of convolutions

On a measurable division monoid, such as a measurable group, inversion reverses the order of a
convolution of s-finite measures: `(μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv`, since `(x * y)⁻¹ = y⁻¹ * x⁻¹`.
In additive notation, negation of a convolution is the convolution of the negations, in the
opposite order.

## Main results

* `MeasureTheory.Measure.inv_mconv`: `(μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv` for s-finite `μ` and `ν`.

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean`, declaration `New.Floors.inv_mconv`.
-/

public section

namespace MeasureTheory.Measure

/-- **Inversion reverses convolutions.** The image under inversion of the convolution `μ ∗ₘ ν` of
two s-finite measures is the convolution of their images in the opposite order. -/
@[to_additive /-- **Negation reverses convolutions.** The image under negation of the convolution
`μ ∗ ν` of two s-finite measures is the convolution of their images in the opposite order. -/]
theorem inv_mconv {G : Type*} [DivisionMonoid G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (μ ν : Measure G) [SFinite μ] [SFinite ν] :
    (μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.inv, lintegral_map hf measurable_inv, lintegral_mconv (by fun_prop),
    lintegral_lintegral_swap (by fun_prop), lintegral_mconv hf]
  simp (disch := fun_prop) only [Measure.inv, lintegral_map, _root_.mul_inv_rev]
  rw [lintegral_map (by fun_prop) measurable_inv]

end MeasureTheory.Measure
