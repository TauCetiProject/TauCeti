/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct

/-!
# Functoriality of the relatively independent product and the fibre product

Let `π : X → Z` and `q : Y → Z` carry finite measures `μ` and `ν` to `ρ`. This file proves two
properties of the relatively independent product `λ = relativeIndependentJoining π q μ ν`.

*Functoriality over the base.* If `e : X → X'` and `f : Y → Y'` are measurable maps over the
base, `π' ∘ e = π` and `q' ∘ f = q`, then the relatively independent product of the image measures
over `π'` and `q'` is the image of `λ` under `Prod.map e f`
(`TauCeti.relativeIndependentJoining_map_map`). The disintegration of `μ.map e` over `π'` is the
image of the disintegration of `μ` over `π` (`TauCeti.factorDisintegration_map_ae_eq`), by
uniqueness of disintegrations. In particular this applies to measurable equivalences over the
base, the isomorphisms of factors.

*The fibre product.* `λ` is concentrated on the measurable set `{p | π p.1 = q p.2}`, so it is the
image under the inclusion of its restriction to this fibre-product subtype
(`TauCeti.relativeIndependentJoiningFibre`,
`TauCeti.map_subtypeVal_relativeIndependentJoiningFibre`).

## Main definitions

* `TauCeti.relativeIndependentJoiningFibre π q μ ν`: the relatively independent product as a
  measure on the fibre product `{p : X × Y | π p.1 = q p.2}`.

## Main results

* `TauCeti.factorDisintegration_map_ae_eq`: disintegrations are transported along maps over the
  base.
* `TauCeti.relativeIndependentJoining_map_map`: functoriality of the relatively independent
  product under maps over the base.
* `TauCeti.map_subtypeVal_relativeIndependentJoiningFibre`: the measure on the fibre product
  pushes forward to the relatively independent product.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y Z X' Y' : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  [MeasurableSpace X'] [StandardBorelSpace X'] [Nonempty X']
  [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] {ρ : Measure Z}
  {π : X → Z} {q : Y → Z} {π' : X' → Z} {q' : Y' → Z}

section Functoriality

variable [MeasurableEq Z]

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace X'] [Nonempty X']
  [IsFiniteMeasure μ] [MeasurableEq Z] in
/-- A map `e` over the base, `π' ∘ e = π`, carries `μ` to a measure that `π'` carries to the
same measure as `π` carries `μ`. -/
theorem measurePreserving_map_of_comp_eq (hπ : MeasurePreserving π μ ρ) {e : X → X'}
    (he : Measurable e) (hπ' : Measurable π') (hcomp : π' ∘ e = π) :
    MeasurePreserving π' (μ.map e) ρ :=
  ⟨hπ', by rw [Measure.map_map hπ' he, hcomp, hπ.map_eq]⟩

/-- **Transport of disintegrations.** If `e` is a measurable map over the base, `π' ∘ e = π`, and
`π` carries `μ` to `ρ`, then the disintegration of `μ.map e` over `π'` is, `ρ`-almost everywhere,
the image under `e` of the disintegration of `μ` over `π`. -/
theorem factorDisintegration_map_ae_eq (hπ : MeasurePreserving π μ ρ) {e : X → X'}
    (he : Measurable e) (hπ' : Measurable π') (hcomp : π' ∘ e = π) :
    factorDisintegration π' (μ.map e) =ᵐ[ρ] (factorDisintegration π μ).map e := by
  refine (ae_eq_factorDisintegration (measurePreserving_map_of_comp_eq hπ he hπ' hcomp) ?_ ?_).symm
  · filter_upwards [ae_ae_factorDisintegration hπ] with z hz
    rw [Kernel.map_apply _ he,
      ae_map_iff he.aemeasurable (measurableSet_eq_fun hπ' measurable_const)]
    filter_upwards [hz] with x hx
    rw [← hx, ← hcomp, Function.comp_apply]
  · rw [← Measure.map_comp _ _ he, factorDisintegration_comp hπ]

/-- **Functoriality over the base.** Let `π` and `q` carry `μ` and `ν` to `ρ`, and let `e` and `f`
be measurable maps over the base, `π' ∘ e = π` and `q' ∘ f = q`. Then the relatively independent
product of `μ.map e` and `ν.map f` over `π'` and `q'` is the image of the relatively independent
product of `μ` and `ν` under `Prod.map e f`. -/
theorem relativeIndependentJoining_map_map (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) {e : X → X'} {f : Y → Y'} (he : Measurable e)
    (hf : Measurable f) (hπ' : Measurable π') (hq' : Measurable q') (hπe : π' ∘ e = π)
    (hqf : q' ∘ f = q) :
    relativeIndependentJoining π' q' (μ.map e) (ν.map f) =
      (relativeIndependentJoining π q μ ν).map (Prod.map e f) := by
  rw [relativeIndependentJoining_eq_comp (measurePreserving_map_of_comp_eq hπ he hπ' hπe),
    relativeIndependentJoining_eq_comp hπ, Measure.map_comp _ _ (he.prodMap hf),
    ← Kernel.map_prod_map _ _ he hf]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_map_ae_eq hπ he hπ' hπe,
    factorDisintegration_map_ae_eq hq hf hq' hqf] with z h₁ h₂
  rw [Kernel.prod_apply, Kernel.prod_apply, h₁, h₂]

/-- **Isomorphisms over the base.** Measurable equivalences `e : X ≃ᵐ X'` and `f : Y ≃ᵐ Y'` over
the base carry the relatively independent product over `π` and `q` to the relatively independent
product of the image measures over `π'` and `q'`. -/
theorem relativeIndependentJoining_map_measurableEquiv (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') (hπ' : Measurable π')
    (hq' : Measurable q') (hπe : π' ∘ e = π) (hqf : q' ∘ f = q) :
    relativeIndependentJoining π' q' (μ.map e) (ν.map f) =
      (relativeIndependentJoining π q μ ν).map (Prod.map e f) :=
  relativeIndependentJoining_map_map hπ hq e.measurable f.measurable hπ' hq' hπe hqf

end Functoriality

section Fibre

/-- The **relatively independent product on the fibre product**: the restriction of the
relatively independent product of `μ` and `ν` over `π` and `q` to the fibre product
`{p : X × Y | π p.1 = q p.2}`, as a measure on this subtype. -/
noncomputable def relativeIndependentJoiningFibre (π : X → Z) (q : Y → Z) (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure {p : X × Y | π p.1 = q p.2} :=
  (relativeIndependentJoining π q μ ν).comap Subtype.val

theorem relativeIndependentJoiningFibre_def (π : X → Z) (q : Y → Z) (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    relativeIndependentJoiningFibre π q μ ν =
      (relativeIndependentJoining π q μ ν).comap Subtype.val :=
  (rfl)

variable [MeasurableEq Z]

omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] in
/-- The fibre product of measurable maps is a measurable set. -/
theorem measurableSet_fibreProduct (hπ : Measurable π) (hq : Measurable q) :
    MeasurableSet {p : X × Y | π p.1 = q p.2} :=
  measurableSet_eq_fun (hπ.comp measurable_fst) (hq.comp measurable_snd)

/-- **The fibre product carries the relatively independent product.** If `π` and `q` carry `μ` and
`ν` to `ρ`, the image of the measure on the fibre product under the inclusion is the relatively
independent product. -/
theorem map_subtypeVal_relativeIndependentJoiningFibre (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    (relativeIndependentJoiningFibre π q μ ν).map Subtype.val =
      relativeIndependentJoining π q μ ν := by
  rw [relativeIndependentJoiningFibre_def,
    map_comap_subtypeVal (measurableSet_fibreProduct hπ.measurable hq.measurable),
    Measure.restrict_eq_self_of_ae_mem (ae_relativeIndependentJoining hπ hq)]

/-- The inclusion of the fibre product is measure preserving onto the relatively independent
product. -/
theorem measurePreserving_subtypeVal_relativeIndependentJoiningFibre
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) :
    MeasurePreserving Subtype.val (relativeIndependentJoiningFibre π q μ ν)
      (relativeIndependentJoining π q μ ν) :=
  ⟨measurable_subtypeVal, map_subtypeVal_relativeIndependentJoiningFibre hπ hq⟩

/-- On measurable sets of the fibre product, the measure is that of their image. -/
theorem relativeIndependentJoiningFibre_apply (hπ : Measurable π) (hq : Measurable q)
    (s : Set {p : X × Y | π p.1 = q p.2}) :
    relativeIndependentJoiningFibre π q μ ν s =
      relativeIndependentJoining π q μ ν (Subtype.val '' s) := by
  rw [relativeIndependentJoiningFibre_def,
    comap_subtypeVal_apply (measurableSet_fibreProduct hπ hq)]

/-- The measure on the fibre product of probability measures is a probability measure. -/
theorem isProbabilityMeasure_relativeIndependentJoiningFibre [IsProbabilityMeasure μ]
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) :
    IsProbabilityMeasure (relativeIndependentJoiningFibre π q μ ν) := by
  constructor
  rw [relativeIndependentJoiningFibre_apply hπ.measurable hq.measurable, Set.image_univ,
    Subtype.range_coe, ← Measure.restrict_apply_univ,
    Measure.restrict_eq_self_of_ae_mem (ae_relativeIndependentJoining hπ hq), measure_univ]

end Fibre

end TauCeti
