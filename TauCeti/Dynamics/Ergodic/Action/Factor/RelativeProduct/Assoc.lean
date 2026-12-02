/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct

/-!
# Associativity of the relatively independent product

Let `π : X → Z`, `q : Y → Z` and `r : W → Z` carry finite measures `μ`, `ν` and `ξ` to `ρ`. The
relatively independent product `relativeIndependentJoining π q μ ν` is a measure on `X × Y` that
the first coordinate followed by `π` carries to `ρ`
(`TauCeti.measurePreserving_comp_fst_relativeIndependentJoining`), and its disintegration over this
map is the fibrewise product `μ_z.prod ν_z` of the disintegrations
(`TauCeti.factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq`). So the relative
product of `μ ⊗_Z ν` with `ξ` is `∫ (μ_z.prod ν_z).prod ξ_z dρ(z)`, and the relative product of
`μ` with `ν ⊗_Z ξ` is `∫ μ_z.prod (ν_z.prod ξ_z) dρ(z)`. Reassociating the triple products gives
`(μ ⊗_Z ν) ⊗_Z ξ = μ ⊗_Z (ν ⊗_Z ξ)` up to `MeasurableEquiv.prodAssoc`
(`TauCeti.relativeIndependentJoining_assoc`).

## Main results

* `TauCeti.factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq`: the disintegration of
  a relatively independent product over the factor of its first coordinate.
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

omit [StandardBorelSpace W] [Nonempty W] in
/-- If `π` and `q` carry `μ` and `ν` to `ρ`, then `π` applied to the first coordinate carries the
relatively independent product to `ρ`. -/
theorem measurePreserving_comp_fst_relativeIndependentJoining (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    MeasurePreserving (fun p : X × Y ↦ π p.1) (relativeIndependentJoining π q μ ν) ρ := by
  refine ⟨hπ.measurable.comp measurable_fst, ?_⟩
  rw [show (fun p : X × Y ↦ π p.1) = π ∘ Prod.fst from rfl,
    ← Measure.map_map hπ.measurable measurable_fst, ← Measure.fst,
    (isCoupling_relativeIndependentJoining hπ hq).fst_eq, hπ.map_eq]

variable [MeasurableEq Z]

omit [StandardBorelSpace W] [Nonempty W] in
/-- **Disintegration over the first factor.** If `π` and `q` carry `μ` and `ν` to `ρ`, the
disintegration of the relatively independent product over `p ↦ π p.1` is, `ρ`-almost everywhere,
the fibrewise product of the disintegrations of `μ` over `π` and of `ν` over `q`. -/
theorem factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) :
    factorDisintegration (fun p : X × Y ↦ π p.1) (relativeIndependentJoining π q μ ν) =ᵐ[ρ]
      factorDisintegration π μ ×ₖ factorDisintegration q ν := by
  refine (ae_eq_factorDisintegration (measurePreserving_comp_fst_relativeIndependentJoining hπ hq)
    ?_ (relativeIndependentJoining_eq_comp hπ).symm).symm
  filter_upwards [ae_ae_factorDisintegration hπ] with z hz
  rw [Kernel.prod_apply]
  exact Measure.quasiMeasurePreserving_fst.ae hz

/-- **Associativity of relatively independent products.** If `π`, `q` and `r` carry `μ`, `ν` and
`ξ` to `ρ`, then reassociating `(X × Y) × W` to `X × (Y × W)` carries the relative product of
`relativeIndependentJoining π q μ ν` with `ξ`, over `p ↦ π p.1` and `r`, to the relative product
of `μ` with `relativeIndependentJoining q r ν ξ`, over `π` and `p ↦ q p.1`. -/
theorem relativeIndependentJoining_assoc (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) (hr : MeasurePreserving r ξ ρ) :
    (relativeIndependentJoining (fun p : X × Y ↦ π p.1) r (relativeIndependentJoining π q μ ν)
        ξ).map MeasurableEquiv.prodAssoc =
      relativeIndependentJoining π (fun p : Y × W ↦ q p.1) μ
        (relativeIndependentJoining q r ν ξ) := by
  rw [relativeIndependentJoining_eq_comp
      (measurePreserving_comp_fst_relativeIndependentJoining hπ hq),
    Measure.map_comp _ _ MeasurableEquiv.prodAssoc.measurable]
  conv_rhs => rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq hπ hq,
    factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq hq hr] with z h₁ h₂
  rw [Kernel.map_apply _ MeasurableEquiv.prodAssoc.measurable, Kernel.prod_apply,
    Kernel.prod_apply, h₁, h₂, Kernel.prod_apply, Kernel.prod_apply, Measure.prodAssoc_prod]

end TauCeti
