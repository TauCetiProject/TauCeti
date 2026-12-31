/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The canonical measure on a product of groups is a Haar measure

The measure space structure on `G × H` takes `volume` to be `volume.prod volume`. Mathlib proves
that a product of Haar measures is a Haar measure (`MeasureTheory.Measure.prod.instIsHaarMeasure`),
but instance search does not see through `volume` to the product measure. This file records the
instance for `volume` itself (`TauCeti.isHaarMeasure_volume_prod`, and its additive version
`TauCeti.isAddHaarMeasure_volume_prod`), so that for instance Lebesgue measure on `ℝ × ℝ` is known
to be translation invariant.

Invariance under inversion or negation passes to arbitrary product measures. The instances
`TauCeti.isInvInvariant_volume_prod` and `TauCeti.isNegInvariant_volume_prod` specialize this
to the canonical measure.

Inverting the second coordinate preserves `μ.prod ν` as soon as `ν` is inversion invariant
(`TauCeti.measurePreserving_prodMap_id_inv`). If moreover both measures are s-finite, the map
`(x, y) ↦ (y⁻¹, x)` sends `μ.prod ν` to `ν.prod μ`
(`TauCeti.measurePreserving_prodMap_inv_id_comp_swap`). The additive versions are
`TauCeti.measurePreserving_prodMap_id_neg` and, for the quarter turn `(x, y) ↦ (-y, x)`,
`TauCeti.measurePreserving_prodMap_neg_id_comp_swap`.
-/

public section

open MeasureTheory Measure

namespace MeasureTheory.Measure

/-- A product of inversion-invariant measures is inversion-invariant. -/
@[to_additive /-- A product of negation-invariant measures is negation-invariant. -/]
instance prod.instIsInvInvariant {G H : Type*} [Inv G] [MeasurableSpace G] [MeasurableInv G]
    [Inv H] [MeasurableSpace H] [MeasurableInv H] {μ : Measure G} {ν : Measure H}
    [μ.IsInvInvariant] [ν.IsInvInvariant] : (μ.prod ν).IsInvInvariant where
  inv_eq_self := by
    rw [inv_def]
    by_cases h : SFinite ν
    · exact (map_prod_map μ ν measurable_inv measurable_inv).symm.trans
        (by rw [map_inv_eq_self, map_inv_eq_self])
    · simp [prod_eq_zero_of_not_sfinite h]

end MeasureTheory.Measure

namespace TauCeti

/-- On a product of groups whose canonical measures are Haar measures, the canonical product
measure `volume = volume.prod volume` is a Haar measure. -/
@[to_additive isAddHaarMeasure_volume_prod /-- The canonical product measure is an additive
Haar measure when both canonical measures are additive Haar measures and the second is
s-finite. -/]
instance isHaarMeasure_volume_prod {G H : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G]
    [Group H] [TopologicalSpace H] [MeasureSpace H] [MeasurableMul G] [MeasurableMul H]
    [(volume : Measure G).IsHaarMeasure] [(volume : Measure H).IsHaarMeasure]
    [SFinite (volume : Measure H)] : (volume : Measure (G × H)).IsHaarMeasure :=
  by rw [volume_eq_prod]; infer_instance

/-- The canonical product measure is invariant under inversion if both factors are. -/
@[to_additive isNegInvariant_volume_prod /-- The canonical product measure is invariant under
negation if both factors are. -/]
instance isInvInvariant_volume_prod {G H : Type*} [Inv G] [MeasureSpace G] [MeasurableInv G]
    [Inv H] [MeasureSpace H] [MeasurableInv H] [(volume : Measure G).IsInvInvariant]
    [(volume : Measure H).IsInvInvariant] :
    (volume : Measure (G × H)).IsInvInvariant := by
  rw [volume_eq_prod]
  infer_instance

section Inv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [Inv β] [MeasurableInv β] [ν.IsInvInvariant]

/-- Inverting the second coordinate, `(x, y) ↦ (x, y⁻¹)`, preserves `μ.prod ν` when `ν` is
inversion invariant. No finiteness assumption is needed. -/
@[to_additive measurePreserving_prodMap_id_neg /-- Negating the second coordinate,
`(x, y) ↦ (x, -y)`, preserves `μ.prod ν` when `ν` is negation invariant. No finiteness assumption
is needed. -/]
theorem measurePreserving_prodMap_id_inv :
    MeasurePreserving (Prod.map id Inv.inv : α × β → α × β) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).prodMap_of_sfinite_imp (measurePreserving_inv ν) id

/-- The map `(x, y) ↦ (y⁻¹, x)` sends `μ.prod ν` to `ν.prod μ` when `ν` is inversion invariant
and both measures are s-finite. -/
@[to_additive measurePreserving_prodMap_neg_id_comp_swap /-- The quarter turn `(x, y) ↦ (-y, x)`
sends `μ.prod ν` to `ν.prod μ` when `ν` is negation invariant and both measures are s-finite. -/]
theorem measurePreserving_prodMap_inv_id_comp_swap [SFinite μ] [SFinite ν] :
    MeasurePreserving (Prod.map Inv.inv id ∘ Prod.swap : α × β → β × α) (μ.prod ν) (ν.prod μ) :=
  ((measurePreserving_inv ν).prod (MeasurePreserving.id μ)).comp measurePreserving_swap

end Inv

end TauCeti

end
