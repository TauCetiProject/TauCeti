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

For a complex-valued function on a second countable Borel group that is invariant under right
translation by an open subgroup, the squared inner integral `z ↦ |∫_Z f(y z y⁻¹) dμ(y)|²` is
measurable: such a function is locally constant
(`TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer`), hence continuous.

## Main results

* `TauCeti.aemeasurable_enorm_setIntegral_conj_sq`: measurability of the squared inner integral.

## Provenance

Written for the mass integrals of `IsFillingData.massIntegral_pi_mul_le` in
`src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the measurability of the squared inner integrals of the Bessel character is a `fun_prop` side
goal; here it follows from invariance under an open subgroup, which the finite Bessel function has.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]

/-- The squared inner integral `z ↦ |∫_Z f(y z y⁻¹) dμ(y)|²` of a function invariant under right
translation by an open subgroup is measurable. -/
theorem aemeasurable_enorm_setIntegral_conj_sq {H : Subgroup G} (hH : IsOpen (H : Set G))
    {f : G → ℂ} (hf : ∀ y, ∀ k ∈ H, f (y * k) = f y) (μ : Measure G) [SFinite μ] (Z : Set G)
    (ν : Measure G) :
    AEMeasurable (fun z ↦ ‖∫ y in Z, f (y * z * y⁻¹) ∂μ‖ₑ ^ 2) ν := by
  have hc : Continuous fun p : G × G ↦ f (p.2 * p.1 * p.2⁻¹) :=
    (isLocallyConstant_of_isOpen_rightTranslationStabilizer (Subgroup.isOpen_mono
      (fun k hk ↦ mem_rightTranslationStabilizer.2 fun y ↦ hf y k hk) hH)).continuous.comp
      ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  have hm : StronglyMeasurable fun z ↦ ∫ y in Z, f (y * z * y⁻¹) ∂μ :=
    StronglyMeasurable.integral_prod_right (f := fun z y ↦ f (y * z * y⁻¹)) hc.stronglyMeasurable
  exact (hm.measurable.eNorm.pow_const 2).aemeasurable

end TauCeti
