/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor
public import TauCeti.MeasureTheory.Group.Action
public import TauCeti.MeasureTheory.Group.Arithmetic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Joinings of measure-preserving actions

Let a monoid `M` act on measurable spaces `X` and `Y` preserving `μ` and `ν`. A *joining* of the
two actions is a coupling `ξ` of `μ` and `ν` (`TauCeti.IsCoupling`), that is a measure on `X × Y`
with marginals `μ` and `ν`, that is invariant under the diagonal action. The product measure is a
joining; interchanging the coordinates turns a joining of `μ` and `ν` into one of `ν` and `μ`; the
image of a joining under a product of factor maps is a joining of the factors; and the graph
measure `TauCeti.graphPlan π μ = μ.map (fun x ↦ (x, π x))` of a factor map `π` is a joining of `μ`
with its factor.
The coordinate projections of a joining are factor maps.

## Main definitions

* `TauCeti.IsJoiningSMul M μ ν ξ`, `TauCeti.IsJoiningVAdd M μ ν ξ`: `ξ` is a joining of the
  `M`-actions on `(X, μ)` and `(Y, ν)`.

## Main results

* `TauCeti.IsJoiningSMul.prod`: the product of invariant probabilities is a joining.
* `TauCeti.IsJoiningSMul.swap`: interchanging the coordinates swaps the marginals.
* `TauCeti.IsJoiningSMul.map_prodMap`: factor maps push joinings forward.
* `TauCeti.IsJoiningSMul.graphPlan`: the graph measure of a factor map is a joining.
* `TauCeti.IsJoiningSMul.isFactorMapSMul_fst`, `TauCeti.IsJoiningSMul.isFactorMapSMul_snd`: the
  coordinate projections of a joining are factor maps.

## References

* H. Furstenberg, *Disjointness in ergodic theory, minimal sets, and a problem in Diophantine
  approximation*, Math. Systems Theory 1 (1967), where joinings were introduced.
* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs 101, AMS, 2003,
  the chapter on joinings.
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
  /-- The measure is a coupling of `μ` and `ν`: its marginals are `μ` and `ν`. -/
  isCoupling : IsCoupling ξ μ ν
  /-- The measure is invariant under the diagonal action. -/
  vaddInvariantMeasure : VAddInvariantMeasure M (X × Y) ξ

/-- A joining of the `M`-actions on `(X, μ)` and `(Y, ν)`: a measure on `X × Y` with marginals
`μ` and `ν`, invariant under the diagonal action. -/
@[to_additive existing]
structure IsJoiningSMul (M : Type*) [SMul M X] [SMul M Y] (μ : Measure X) (ν : Measure Y)
    (ξ : Measure (X × Y)) : Prop where
  /-- The measure is a coupling of `μ` and `ν`: its marginals are `μ` and `ν`. -/
  isCoupling : IsCoupling ξ μ ν
  /-- The measure is invariant under the diagonal action. -/
  smulInvariantMeasure : SMulInvariantMeasure M (X × Y) ξ

namespace IsJoiningSMul

variable [SMul M X] [SMul M Y] [SMul M X'] [SMul M Y']

/-- A joining of probability measures is a probability measure. -/
@[to_additive /-- A joining of probability measures is a probability measure. -/]
theorem isProbabilityMeasure [IsProbabilityMeasure μ] (h : IsJoiningSMul M μ ν ξ) :
    IsProbabilityMeasure ξ :=
  h.isCoupling.isProbabilityMeasure

/-- The first coordinate projection of a joining is a factor map onto the first action. -/
@[to_additive /-- The first coordinate projection of a joining is a factor map onto the first
additive action. -/]
theorem isFactorMapSMul_fst (h : IsJoiningSMul M μ ν ξ) : IsFactorMapSMul M Prod.fst ξ μ :=
  .of_map_smul h.isCoupling.measurePreserving_fst fun _ _ ↦ rfl

/-- The second coordinate projection of a joining is a factor map onto the second action. -/
@[to_additive /-- The second coordinate projection of a joining is a factor map onto the second
additive action. -/]
theorem isFactorMapSMul_snd (h : IsJoiningSMul M μ ν ξ) : IsFactorMapSMul M Prod.snd ξ ν :=
  .of_map_smul h.isCoupling.measurePreserving_snd fun _ _ ↦ rfl

/-- **The product joining.** The product of two invariant probability measures is a joining. -/
@[to_additive prod /-- **The product joining.** The product of two invariant probability
measures is a joining. -/]
protected theorem prod [MeasurableConstSMul M X] [MeasurableConstSMul M Y]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SMulInvariantMeasure M X μ]
    [SMulInvariantMeasure M Y ν] : IsJoiningSMul M μ ν (μ.prod ν) where
  isCoupling := isCoupling_prod μ ν
  smulInvariantMeasure := inferInstance

/-- **Interchanging the coordinates.** The image of a joining of `μ` and `ν` under `Prod.swap` is
a joining of `ν` and `μ`. -/
@[to_additive /-- **Interchanging the coordinates.** The image of a joining of `μ` and `ν` under
`Prod.swap` is a joining of `ν` and `μ`. -/]
theorem swap (h : IsJoiningSMul M μ ν ξ) : IsJoiningSMul M ν μ (ξ.map Prod.swap) where
  isCoupling := h.isCoupling.swap
  smulInvariantMeasure := ⟨fun c s hs ↦ by
    have he : MeasurableEmbedding (Prod.swap : X × Y → Y × X) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    rw [he.map_apply, he.map_apply]
    exact h.smulInvariantMeasure.measure_preimage_smul c (measurable_swap hs)⟩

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
  refine ⟨?_, ?_⟩
  · rw [← hπ.measurePreserving.map_eq, ← hq.measurePreserving.map_eq]
    exact h.isCoupling.map hπm hqm
  · refine IsFactorMapSMul.smulInvariantMeasure
      (⟨⟨hm, rfl⟩, fun m ↦ ?_⟩ : IsFactorMapSMul M (Prod.map π q) ξ _)
    filter_upwards [h.isFactorMapSMul_fst.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hπ.comp_smul_ae_eq m),
      h.isFactorMapSMul_snd.measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (hq.comp_smul_ae_eq m)] with p h₁ h₂
    exact Prod.ext h₁ h₂

/-- **Graph joinings.** If `π` is a factor map of the actions from `(X, μ)` to `(Y, ν)` and `μ` is
invariant, the graph measure `graphPlan π μ = μ.map (fun x ↦ (x, π x))` is a joining of `μ` and
`ν`. -/
@[to_additive /-- **Graph joinings.** If `π` is a factor map of the additive actions from
`(X, μ)` to `(Y, ν)` and `μ` is invariant, the graph measure `graphPlan π μ` is a joining of `μ`
and `ν`. -/]
theorem graphPlan [MeasurableConstSMul M X] [MeasurableConstSMul M Y] [SMulInvariantMeasure M X μ]
    {π : X → Y} (hπ : IsFactorMapSMul M π μ ν) : IsJoiningSMul M μ ν (graphPlan π μ) := by
  have hm : Measurable fun x ↦ (x, π x) := measurable_id.prodMk hπ.measurePreserving.measurable
  refine ⟨isCoupling_graphPlan hπ.measurePreserving.hasLaw, ?_⟩
  · rw [graphPlan_def]
    refine IsFactorMapSMul.smulInvariantMeasure
      (⟨⟨hm, rfl⟩, fun m ↦ ?_⟩ : IsFactorMapSMul M (fun x ↦ (x, π x)) μ _)
    filter_upwards [hπ.comp_smul_ae_eq m] with x hx
    exact Prod.ext rfl hx

end IsJoiningSMul

end TauCeti
