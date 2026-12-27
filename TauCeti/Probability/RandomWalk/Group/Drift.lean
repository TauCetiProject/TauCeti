/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.Probability.RandomWalk.RateOfEscape

/-!
# The speed of a random walk along an additive function

Let `μ` be a probability measure on a monoid `M`, the step law of the random walk `(Xₙ)`, and let
`φ : M → E` be measurable and additive, `φ (x * y) = φ x + φ y`, with values in a separable real
Banach space `E`. Then `x ↦ ‖φ x‖` is a length on `M`. If `φ` is `μ`-integrable, the speed of the
walk for this length is the norm of the mean step:

`l(μ, ‖φ ·‖) = lim E ‖φ Xₙ‖ / n = ‖∫ φ dμ‖`.

Indeed `φ Xₙ` is a sum of `n` independent copies of `φ X₁`, and the law of large numbers holds in
`L¹`. So for these lengths a walk has positive speed exactly when it drifts, that is, when its step
has nonzero mean. If `φ` is not integrable, the equality between the speed and `‖∫ φ dμ‖` still
holds in Lean, but only because both sides are then `0` by convention: it says nothing about the
growth of `‖φ Xₙ‖`.

For other lengths the speed can be positive without any drift: the simple random walk on a free
group of rank at least two has positive speed for the word length, although by symmetry every
additive function has mean `0`.

## Main results

* `MeasureTheory.Measure.walkSpeed_norm_eq_norm_integral`: `l(μ, ‖φ ·‖) = ‖∫ φ dμ‖`.
* `MeasureTheory.Measure.walkSpeed_abs_eq_abs_integral`: on `ℤ`, for the length `|·|`, the speed is
  the absolute value of the mean step.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  p. 475 (the speed, before Theorem 14.9) and Proposition 14.22, pp. 482–483 (the speed of a walk
  with the Liouville property is the mean of an additive function).
-/

public section

open Filter Topology

namespace MeasureTheory.Measure

/-- **The speed along an additive function is the norm of the drift.** Let `μ` be a probability
measure on a monoid and `φ` a measurable additive function with values in a separable real Banach
space. The speed of the random walk with step law `μ` for the length `‖φ ·‖` is `‖∫ φ ∂μ‖`. If `φ`
is not integrable, both sides are `0`. -/
theorem walkSpeed_norm_eq_norm_integral {M E : Type*} [Monoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure M)
    [IsProbabilityMeasure μ] {φ : M → E} (hφm : Measurable φ)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) :
    μ.walkSpeed (fun x ↦ ‖φ x‖) = ‖∫ x, φ x ∂μ‖ := by
  by_cases hint : Integrable φ μ
  swap
  · -- The speed lies between `0` and the integral of `‖φ ·‖`, which has the junk value `0`.
    rw [integral_undef hint, norm_zero]
    refine le_antisymm ((walkSpeed_le_integral fun _ ↦ norm_nonneg _).trans_eq ?_)
      (walkSpeed_nonneg fun _ ↦ norm_nonneg _)
    exact integral_undef fun h ↦ hint ((integrable_norm_iff hφm.aestronglyMeasurable).1 h)
  -- Read in `Additive M`, the walk is a sum of `n` independent steps and `φ` is a homomorphism.
  let f : Additive M →+ E := AddMonoidHom.mk' (fun a ↦ φ a.toMul) fun a b ↦ hφ a.toMul b.toMul
  have hfφ (x : M) : f (Additive.ofMul x) = φ x := rfl
  have hf : Measurable f := hφm.comp measurable_toMul
  have hofMul := measurable_ofMul (α := M)
  have : IsProbabilityMeasure (μ.map Additive.ofMul) :=
    (isProbabilityMeasure_map_iff hofMul.aemeasurable).2 ‹_›
  have h := tendsto_integral_norm_addMonoidHom_convolutionPower_div (μ.map Additive.ofMul) f hf
    ((integrable_map_measure hf.aestronglyMeasurable hofMul.aemeasurable).2 hint)
  simp_rw [← map_ofMul_mconvolutionPower,
    integral_map hofMul.aemeasurable hf.norm.aestronglyMeasurable,
    integral_map hofMul.aemeasurable hf.aestronglyMeasurable, hfφ] at h
  exact tendsto_nhds_unique (tendsto_integral_div_walkSpeed hφm.norm (fun _ ↦ norm_nonneg _)
    (fun x y ↦ hφ x y ▸ norm_add_le _ _) hint.norm) h

/-- **The speed of a random walk on `ℤ` is its drift**: for the length `|·|` it is the absolute
value of the mean of the step. If the step is not integrable, both sides are `0`. -/
theorem walkSpeed_abs_eq_abs_integral (μ : Measure (Multiplicative ℤ))
    [IsProbabilityMeasure μ] :
    μ.walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |∫ g, (g.toAdd : ℝ) ∂μ| := by
  simpa only [Real.norm_eq_abs] using
    walkSpeed_norm_eq_norm_integral μ (φ := fun g : Multiplicative ℤ ↦ (g.toAdd : ℝ))
      .of_discrete fun x y ↦ by simp

end MeasureTheory.Measure
