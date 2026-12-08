/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct

/-!
# Associativity of the relatively independent product

Let `π : X → Z` and `q : Y → Z` carry finite measures `μ` and `ν` to `ρ`, and let `r : W → Z`
and `ξ` be a finite measure on `W`. The relatively independent product
`relativeIndependentJoining π q μ ν` is carried to `ρ` by `p ↦ π p.1`
(`TauCeti.measurePreserving_comp_fst_relativeIndependentJoining`), and its disintegration over
this map is the fibrewise product `μ_z.prod ν_z`
(`TauCeti.factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq`). So the relative
product of `μ ⊗_Z ν` with `ξ` is `∫ (μ_z.prod ν_z).prod ξ_z dρ(z)`, and the relative product of
`μ` with `ν ⊗_Z ξ` is `∫ μ_z.prod (ν_z.prod ξ_z) dρ(z)`. Reassociating the triple products gives
`(μ ⊗_Z ν) ⊗_Z ξ = μ ⊗_Z (ν ⊗_Z ξ)` up to `MeasurableEquiv.prodAssoc`
(`TauCeti.relativeIndependentJoining_assoc`).

## Main results

* `TauCeti.relativeIndependentJoining_assoc`: associativity of relatively independent products.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y W Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
  {ξ : Measure W} [IsFiniteMeasure ξ] {ρ : Measure Z} {π : X → Z} {q : Y → Z} {r : W → Z}

variable [MeasurableEq Z]

/-- **Associativity of relatively independent products.** If `π` and `q` carry `μ` and `ν` to
`ρ`, then for any `r : W → Z`, reassociating `(X × Y) × W` to `X × (Y × W)` carries the relative
product of `relativeIndependentJoining π q μ ν` with `ξ`, over `p ↦ π p.1` and `r`, to the relative
product of `μ` with `relativeIndependentJoining q r ν ξ`, over `π` and `p ↦ q p.1`. -/
theorem relativeIndependentJoining_assoc (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    (relativeIndependentJoining (fun p : X × Y ↦ π p.1) r (relativeIndependentJoining π q μ ν)
        ξ).map MeasurableEquiv.prodAssoc =
      relativeIndependentJoining π (fun p : Y × W ↦ q p.1) μ
        (relativeIndependentJoining q r ν ξ) := by
  rw [relativeIndependentJoining_eq_comp
      (measurePreserving_comp_fst_relativeIndependentJoining (ν := ν) hπ),
    Measure.map_comp _ _ MeasurableEquiv.prodAssoc.measurable]
  conv_rhs => rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq (ν := ν) hπ,
    factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq (ν := ξ) (q := r) hq]
    with z h₁ h₂
  rw [Kernel.prod_apply] at h₁ h₂
  rw [Kernel.map_apply _ MeasurableEquiv.prodAssoc.measurable, Kernel.prod_apply,
    Kernel.prod_apply, h₁, h₂, Measure.prodAssoc_prod]

end TauCeti
