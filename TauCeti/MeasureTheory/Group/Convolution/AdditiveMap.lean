/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# Convolution powers under maps from products to sums

Let `φ : M → A` be a measurable map from a monoid to an additive monoid that turns products into
sums, `φ (x * y) = φ x + φ y`, such as an additive real function on a group. If `X₁, …, Xₙ` are
independent with law `μ`, then `φ (X₁ ⋯ Xₙ) = φ X₁ + ⋯ + φ Xₙ`. In terms of laws, `φ` carries
multiplicative convolution to additive convolution, and the multiplicative convolution powers of
`μ` to the additive convolution powers of `μ.map φ`. So theorems on sums of independent variables
apply to additive functions of ordered products, in a monoid that need not be commutative.

## Main results

* `MeasureTheory.Measure.map_mconv_of_map_mul_eq_add`: `(μ ∗ₘ ν).map φ = μ.map φ ∗ ν.map φ`.
* `MeasureTheory.Measure.map_mconvolutionPower_of_map_mul_eq_add`:
  `(μ.mconvolutionPower n).map φ = (μ.map φ).convolutionPower n`.

For a homomorphism between additive monoids the corresponding result is
`MeasureTheory.Measure.map_convolutionPower`.
-/

public section

namespace MeasureTheory.Measure

variable {M A : Type*} [MeasurableSpace M] [Monoid M] [MeasurableMul₂ M] [MeasurableSpace A]
  [AddMonoid A] [MeasurableAdd₂ A] {φ : M → A}

/-- A measurable map with `φ (x * y) = φ x + φ y` carries multiplicative convolution to additive
convolution. -/
theorem map_mconv_of_map_mul_eq_add (hφm : Measurable φ)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (μ ν : Measure M) [SFinite ν] :
    (μ ∗ₘ ν).map φ = μ.map φ ∗ ν.map φ := by
  rw [mconv, conv, map_prod_map _ _ hφm hφm, map_map hφm measurable_mul,
    map_map measurable_add (hφm.prodMap hφm)]
  exact congrArg (fun f ↦ (μ.prod ν).map f) (funext fun p ↦ hφ p.1 p.2)

/-- A measurable map `φ` with `φ (x * y) = φ x + φ y` and `φ 1 = 0` carries the multiplicative
convolution powers of `μ` to the additive convolution powers of `μ.map φ`. The condition `φ 1 = 0`
follows from the other one if the target is an additive group. -/
theorem map_mconvolutionPower_of_map_mul_eq_add (hφm : Measurable φ) (hφ1 : φ 1 = 0)
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (μ : Measure M) [SFinite μ] (n : ℕ) :
    (μ.mconvolutionPower n).map φ = (μ.map φ).convolutionPower n := by
  induction n with
  | zero => simp [map_dirac' hφm, hφ1]
  | succ n ih =>
    rw [mconvolutionPower_succ, convolutionPower_succ, map_mconv_of_map_mul_eq_add hφm hφ, ih]

end MeasureTheory.Measure
