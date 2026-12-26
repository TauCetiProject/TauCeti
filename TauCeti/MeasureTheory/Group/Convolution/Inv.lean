/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Inversion of convolutions

On a measurable division monoid, such as a measurable group, inversion reverses the order of a
convolution of s-finite measures: `(μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv`, since `(x * y)⁻¹ = y⁻¹ * x⁻¹`.
In additive notation, negation of a convolution is the convolution of the negations, in the
opposite order.

The same holds for the convolution `f ⋆ₘ[μ] g` of scalar functions against a left-invariant
measure: composing it with inversion exchanges the factors and composes each with inversion.

## Main results

* `MeasureTheory.Measure.inv_mconv`: `(μ ∗ₘ ν).inv = ν.inv ∗ₘ μ.inv` for s-finite `μ` and `ν`.
* `MeasureTheory.mconvolution_comp_inv`: `(f ⋆ₘ[μ] g) x⁻¹ = ((g ·⁻¹) ⋆ₘ[μ] (f ·⁻¹)) x` for a
  left-invariant `μ`.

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

namespace MeasureTheory

/-- Composing a convolution with inversion exchanges the factors and composes each of them with
inversion: `(f ⋆ₘ[μ] g) x⁻¹ = ((g ·⁻¹) ⋆ₘ[μ] (f ·⁻¹)) x` for a left-invariant measure. -/
theorem mconvolution_comp_inv {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant] (f g : G → 𝕜) :
    (fun x ↦ (f ⋆ₘ[μ] g) x⁻¹) = (fun y ↦ g y⁻¹) ⋆ₘ[μ] fun y ↦ f y⁻¹ := by
  ext x
  simp only [mconvolution_def]
  rw [← integral_mul_left_eq_self (fun y ↦ g y⁻¹ * f (y⁻¹ * x)⁻¹) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_comm, mul_assoc]

end MeasureTheory
