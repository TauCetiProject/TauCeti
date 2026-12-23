/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Functions invariant under an open subgroup

A function on a topological group that is invariant under right translation by an open subgroup
is continuous; for a complex-valued one, the squared inner integral `z ↦ |∫_Z f(y z y⁻¹) dμ(y)|²`
is then measurable.

## Main results

* `TauCeti.continuous_of_mul_right_eq`: continuity.
* `TauCeti.aemeasurable_enorm_setIntegral_conj_sq`: measurability of the squared inner integral,
  on a second countable Borel group.

## Provenance

Written for the mass integrals of `IsFillingData.massIntegral_pi_mul_le` in
`src/New/Spanning/Frames/FixedLines.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There
the measurability of the squared inner integrals of the Bessel character is a `fun_prop` side
goal; here it follows from invariance under an open subgroup, which the finite Bessel function has.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A function invariant under right translation by an open subgroup is continuous. -/
theorem continuous_of_mul_right_eq {X : Type*} [TopologicalSpace X] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) {f : G → X} (hf : ∀ y, ∀ k ∈ H, f (y * k) = f y) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hU : IsOpen {y | x⁻¹ * y ∈ H} := hH.preimage (continuous_const.mul continuous_id)
  have hx : x ∈ {y | x⁻¹ * y ∈ H} := by simp [H.one_mem]
  refine (continuousAt_const (y := f x)).congr ?_
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [← hf x _ hy, mul_inv_cancel_left]

variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- The squared inner integral `z ↦ |∫_Z f(y z y⁻¹) dμ(y)|²` of a function invariant under right
translation by an open subgroup is measurable. -/
theorem aemeasurable_enorm_setIntegral_conj_sq {H : Subgroup G} (hH : IsOpen (H : Set G))
    {f : G → ℂ} (hf : ∀ y, ∀ k ∈ H, f (y * k) = f y) (μ : Measure G) [SFinite μ] (Z : Set G)
    (ν : Measure G) :
    AEMeasurable (fun z ↦ ‖∫ y in Z, f (y * z * y⁻¹) ∂μ‖ₑ ^ 2) ν := by
  have hc : Continuous fun p : G × G ↦ f (p.2 * p.1 * p.2⁻¹) :=
    (continuous_of_mul_right_eq hH hf).comp
      ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
  have hm : StronglyMeasurable fun z ↦ ∫ y in Z, f (y * z * y⁻¹) ∂μ :=
    StronglyMeasurable.integral_prod_right (f := fun z y ↦ f (y * z * y⁻¹)) hc.stronglyMeasurable
  exact (hm.measurable.eNorm.pow_const 2).aemeasurable

end TauCeti
