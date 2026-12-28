/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Functions invariant under an open subgroup

For a continuous function `f` on a second countable Borel group with values in a real normed space,
the squared inner integral `z ↦ ‖∫_Z f(y z y⁻¹) dμ(y)‖²` is measurable. This applies to a function
invariant under right translation by an open subgroup, which is locally constant
(`TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer`).

## Main results

* `Continuous.measurable_eNorm_setIntegral_conj_sq`: measurability of the squared inner integral of
  a continuous function.
* `TauCeti.measurable_eNorm_setIntegral_conj_sq_of_isOpen`: the same for a function invariant under
  right translation by an open subgroup.

## Provenance

Written for the mass integrals of `IsFillingData.massIntegral_pi_mul_le` in
`src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the measurability of the squared inner integrals of the Bessel character is a `fun_prop` side
goal; here it follows from invariance under an open subgroup, which the finite Bessel function has.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The squared inner integral `z ↦ ‖∫_Z f(y z y⁻¹) dμ(y)‖²` of a continuous function is
measurable. -/
theorem _root_.Continuous.measurable_eNorm_setIntegral_conj_sq {f : G → F} (hf : Continuous f)
    (μ : Measure G) [SFinite μ] (Z : Set G) :
    Measurable fun z ↦ ‖∫ y in Z, f (y * z * y⁻¹) ∂μ‖ₑ ^ 2 := by
  have hc : Continuous fun p : G × G ↦ f (p.2 * p.1 * p.2⁻¹) := by fun_prop
  have hm : StronglyMeasurable fun z ↦ ∫ y in Z, f (y * z * y⁻¹) ∂μ :=
    StronglyMeasurable.integral_prod_right (f := fun z y ↦ f (y * z * y⁻¹)) hc.stronglyMeasurable
  exact hm.eNorm.pow_const 2

/-- The squared inner integral `z ↦ ‖∫_Z f(y z y⁻¹) dμ(y)‖²` of a function invariant under right
translation by an open subgroup is measurable: such a function is locally constant. -/
theorem measurable_eNorm_setIntegral_conj_sq_of_isOpen {H : Subgroup G} (hH : IsOpen (H : Set G))
    {f : G → F} (hf : ∀ y, ∀ k ∈ H, f (y * k) = f y) (μ : Measure G) [SFinite μ] (Z : Set G) :
    Measurable fun z ↦ ‖∫ y in Z, f (y * z * y⁻¹) ∂μ‖ₑ ^ 2 :=
  (isLocallyConstant_of_isOpen_rightTranslationStabilizer (Subgroup.isOpen_mono
    (fun k hk ↦ mem_rightTranslationStabilizer.2 fun y ↦ hf y k hk) hH)).continuous
      |>.measurable_eNorm_setIntegral_conj_sq μ Z

end TauCeti
