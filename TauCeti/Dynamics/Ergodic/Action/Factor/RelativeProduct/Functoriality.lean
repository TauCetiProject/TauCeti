/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct

/-!
# Functoriality of the relatively independent product

Let `π : X → Z` and `q : Y → Z` carry finite measures `μ` and `ν` to `ρ`. If `e : X → X'` and
`f : Y → Y'` are measurable maps over the base, `π' ∘ e = π` and `q' ∘ f = q`, then the relatively
independent product of the image measures over `π'` and `q'` is the image of
`relativeIndependentJoining π q μ ν` under `Prod.map e f`
(`TauCeti.relativeIndependentJoining_map_map`). The disintegration of `μ.map e` over `π'` is the
image of the disintegration of `μ` over `π` (`TauCeti.factorDisintegration_map_ae_eq`), by
uniqueness of disintegrations. In particular this applies to measurable equivalences over the
base, the isomorphisms of factors.

## Main results

* `TauCeti.relativeIndependentJoining_map_map`: functoriality of the relatively independent
  product under maps over the base.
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

/-- **Functoriality over the base.** Let `π` and `q` carry `μ` and `ν` to `ρ`, and let `e` and `f`
be measurable maps over the base, `π' ∘ e = π` and `q' ∘ f = q`. Then the relatively independent
product of `μ.map e` and `ν.map f` over `π'` and `q'` is the image of the relatively independent
product of `μ` and `ν` under `Prod.map e f`. This applies in particular to measurable
equivalences `e : X ≃ᵐ X'` and `f : Y ≃ᵐ Y'` over the base, via `e.measurable` and `f.measurable`.
-/
theorem relativeIndependentJoining_map_map (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) {e : X → X'} {f : Y → Y'} (he : Measurable e)
    (hf : Measurable f) (hπ' : Measurable π') (hq' : Measurable q') (hπe : π' ∘ e = π)
    (hqf : q' ∘ f = q) :
    relativeIndependentJoining π' q' (μ.map e) (ν.map f) =
      (relativeIndependentJoining π q μ ν).map (Prod.map e f) := by
  rw [relativeIndependentJoining_eq_comp ((hπe ▸ hπ).map_of_comp hπ' he),
    relativeIndependentJoining_eq_comp hπ, Measure.map_comp _ _ (he.prodMap hf),
    ← Kernel.map_prod_map _ _ he hf]
  refine Measure.comp_congr ?_
  filter_upwards [factorDisintegration_map_ae_eq hπ he hπ' hπe,
    factorDisintegration_map_ae_eq hq hf hq' hqf] with z h₁ h₂
  rw [Kernel.prod_apply, Kernel.prod_apply, h₁, h₂]

end Functoriality

end TauCeti
