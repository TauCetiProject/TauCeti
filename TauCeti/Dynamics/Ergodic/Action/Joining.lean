/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Joinings of measure-preserving actions

Let a monoid `M` act on measurable spaces `X` and `Y` preserving `μ` and `ν`. A *joining* of the
two actions is a measure `ξ` on `X × Y` with marginals `μ` and `ν` that is invariant under the
diagonal action. The product measure is a joining; interchanging the coordinates turns a joining
of `μ` and `ν` into one of `ν` and `μ`; the image of a joining under a product of factor maps is
a joining of the factors; and the graph measure `μ.map (fun x ↦ (x, π x))` of a factor map `π` is
a joining of `μ` with its factor. The coordinate projections of a joining are factor maps.

## Main definitions

* `TauCeti.IsJoiningSMul M μ ν ξ`, `TauCeti.IsJoiningVAdd M μ ν ξ`: `ξ` is a joining of the
  `M`-actions on `(X, μ)` and `(Y, ν)`.

## Main results

* `TauCeti.IsJoiningSMul.prod`: the product of invariant probabilities is a joining.
* `TauCeti.IsJoiningSMul.swap`: interchanging the coordinates swaps the marginals.
* `TauCeti.IsJoiningSMul.map_prodMap`: factor maps push joinings forward.
* `TauCeti.IsJoiningSMul.graph`: the graph measure of a factor map is a joining.
* `TauCeti.IsJoiningSMul.isFactorMapSMul_fst`, `TauCeti.IsJoiningSMul.isFactorMapSMul_snd`: the
  coordinate projections of a joining are factor maps.
-/

public section

namespace TauCeti

open MeasureTheory Filter

variable {M X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X']
  [MeasurableSpace Y'] {μ : Measure X} {ν : Measure Y} {μ' : Measure X'} {ν' : Measure Y'}
  {ξ : Measure (X × Y)}

/-- A joining of the additive `M`-actions on `(X, μ)` and `(Y, ν)`: a measure on `X × Y` with
marginals `μ` and `ν`, invariant under the diagonal additive action. -/
structure IsJoiningVAdd (M : Type*) [VAdd M X] [VAdd M Y] (μ : Measure X) (ν : Measure Y)
    (ξ : Measure (X × Y)) : Prop where
  /-- The first marginal is `μ`. -/
  map_fst : ξ.map Prod.fst = μ
  /-- The second marginal is `ν`. -/
  map_snd : ξ.map Prod.snd = ν
  /-- The measure is invariant under the diagonal action. -/
  vaddInvariantMeasure : VAddInvariantMeasure M (X × Y) ξ

/-- A joining of the `M`-actions on `(X, μ)` and `(Y, ν)`: a measure on `X × Y` with marginals
`μ` and `ν`, invariant under the diagonal action. -/
@[to_additive existing]
structure IsJoiningSMul (M : Type*) [SMul M X] [SMul M Y] (μ : Measure X) (ν : Measure Y)
    (ξ : Measure (X × Y)) : Prop where
  /-- The first marginal is `μ`. -/
  map_fst : ξ.map Prod.fst = μ
  /-- The second marginal is `ν`. -/
  map_snd : ξ.map Prod.snd = ν
  /-- The measure is invariant under the diagonal action. -/
  smulInvariantMeasure : SMulInvariantMeasure M (X × Y) ξ

namespace IsJoiningSMul

variable [SMul M X] [SMul M Y] [SMul M X'] [SMul M Y']

/-- A joining of probability measures is a probability measure. -/
@[to_additive /-- A joining of probability measures is a probability measure. -/]
theorem isProbabilityMeasure [IsProbabilityMeasure μ] (h : IsJoiningSMul M μ ν ξ) :
    IsProbabilityMeasure ξ :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (h.map_fst ▸ inferInstance)

/-- The first coordinate projection of a joining is a factor map onto the first action. -/
@[to_additive /-- The first coordinate projection of a joining is a factor map onto the first
additive action. -/]
theorem isFactorMapSMul_fst (h : IsJoiningSMul M μ ν ξ) : IsFactorMapSMul M Prod.fst ξ μ :=
  .of_map_smul ⟨measurable_fst, h.map_fst⟩ fun _ _ ↦ rfl

/-- The second coordinate projection of a joining is a factor map onto the second action. -/
@[to_additive /-- The second coordinate projection of a joining is a factor map onto the second
additive action. -/]
theorem isFactorMapSMul_snd (h : IsJoiningSMul M μ ν ξ) : IsFactorMapSMul M Prod.snd ξ ν :=
  .of_map_smul ⟨measurable_snd, h.map_snd⟩ fun _ _ ↦ rfl

/-- **The product joining.** The product of two invariant probability measures is a joining. -/
@[to_additive prod /-- **The product joining.** The product of two invariant probability
measures is a joining. -/]
protected theorem prod [MeasurableConstSMul M X] [MeasurableConstSMul M Y]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SMulInvariantMeasure M X μ]
    [SMulInvariantMeasure M Y ν] : IsJoiningSMul M μ ν (μ.prod ν) where
  map_fst := by simp
  map_snd := by simp
  smulInvariantMeasure := inferInstance

/-- **Interchanging the coordinates.** The image of a joining of `μ` and `ν` under `Prod.swap` is
a joining of `ν` and `μ`. -/
@[to_additive /-- **Interchanging the coordinates.** The image of a joining of `μ` and `ν` under
`Prod.swap` is a joining of `ν` and `μ`. -/]
theorem swap [MeasurableConstSMul M X] [MeasurableConstSMul M Y] (h : IsJoiningSMul M μ ν ξ) :
    IsJoiningSMul M ν μ (ξ.map Prod.swap) where
  map_fst := by
    rw [Measure.map_map measurable_fst measurable_swap]
    exact h.map_snd
  map_snd := by
    rw [Measure.map_map measurable_snd measurable_swap]
    exact h.map_fst
  smulInvariantMeasure :=
    have := h.smulInvariantMeasure
    smulInvariantMeasure_map ξ Prod.swap (fun _ _ ↦ rfl) measurable_swap

/-- **Factor maps push joinings forward.** If `π` and `q` are factor maps of the actions from
`(X, μ)` to `(X', μ')` and from `(Y, ν)` to `(Y', ν')`, the image of a joining of `μ` and `ν`
under `Prod.map π q` is a joining of `μ'` and `ν'`. -/
@[to_additive map_prodMap /-- **Factor maps push joinings forward.** If `π` and `q` are factor
maps of the additive actions, the image of a joining under `Prod.map π q` is a joining of the
factors. -/]
theorem map_prodMap [MeasurableConstSMul M X'] [MeasurableConstSMul M Y'] {π : X → X'}
    {q : Y → Y'} (hπ : IsFactorMapSMul M π μ μ') (hq : IsFactorMapSMul M q ν ν')
    (h : IsJoiningSMul M μ ν ξ) : IsJoiningSMul M μ' ν' (ξ.map (Prod.map π q)) := by
  have hπm := hπ.measurePreserving.measurable
  have hqm := hq.measurePreserving.measurable
  have hm : Measurable (Prod.map π q) := hπm.prodMap hqm
  have : SMulInvariantMeasure M (X × Y) ξ := h.smulInvariantMeasure
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, Prod.map_fst', ← Measure.map_map hπm measurable_fst,
      h.map_fst, hπ.measurePreserving.map_eq]
  · rw [Measure.map_map measurable_snd hm, Prod.map_snd', ← Measure.map_map hqm measurable_snd,
      h.map_snd, hq.measurePreserving.map_eq]
  · refine IsFactorMapSMul.smulInvariantMeasure
      (⟨⟨hm, rfl⟩, fun m ↦ ?_⟩ : IsFactorMapSMul M (Prod.map π q) ξ _)
    filter_upwards [h.isFactorMapSMul_fst.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hπ.comp_smul_ae_eq m),
      h.isFactorMapSMul_snd.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hq.comp_smul_ae_eq m)] with p h₁ h₂
    exact Prod.ext h₁ h₂

/-- **Graph joinings.** If `π` is a factor map of the actions from `(X, μ)` to `(Y, ν)` and `μ` is
invariant, the graph measure `μ.map (fun x ↦ (x, π x))` is a joining of `μ` and `ν`. -/
@[to_additive /-- **Graph joinings.** If `π` is a factor map of the additive actions from
`(X, μ)` to `(Y, ν)` and `μ` is invariant, the graph measure is a joining of `μ` and `ν`. -/]
theorem graph [MeasurableConstSMul M X] [MeasurableConstSMul M Y] [SMulInvariantMeasure M X μ]
    {π : X → Y} (hπ : IsFactorMapSMul M π μ ν) :
    IsJoiningSMul M μ ν (μ.map fun x ↦ (x, π x)) := by
  have hπm := hπ.measurePreserving.measurable
  have hm : Measurable fun x ↦ (x, π x) := measurable_id.prodMk hπm
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd hm]
    exact hπ.measurePreserving.map_eq
  · refine IsFactorMapSMul.smulInvariantMeasure
      (⟨⟨hm, rfl⟩, fun m ↦ ?_⟩ : IsFactorMapSMul M (fun x ↦ (x, π x)) μ _)
    filter_upwards [hπ.comp_smul_ae_eq m] with x hx
    exact Prod.ext rfl hx

end IsJoiningSMul

end TauCeti
