/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Measure-preserving maps of composition-products

A map of base spaces and a map of fibres together transport the joint law. In particular,
this computes the marginals obtained by extending a coupling with conditional couplings.
-/

public section

open ProbabilityTheory

namespace MeasureTheory

/-- A product map preserves composition-products if the base map preserves the base measures
and the fibre map preserves the corresponding kernel laws almost everywhere. -/
theorem MeasurePreserving.compProd {X Y S T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace S] [MeasurableSpace T] {μ : Measure X} {ν : Measure Y} [SFinite μ]
    {κ : Kernel X S} {η : Kernel Y T} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {f : X → Y} {g : S → T} (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, MeasurePreserving g (κ x) (η (f x))) :
    MeasurePreserving (Prod.map f g) (μ ⊗ₘ κ) (ν ⊗ₘ η) := by
  have heq : κ.map g =ᵐ[μ] η.comap f hf.measurable := by
    filter_upwards [h] with x hx
    rw [Kernel.map_apply _ hg, Kernel.comap_apply, hx.map_eq]
  refine ⟨hf.measurable.prodMap hg, ?_⟩
  calc
    _ = (μ ⊗ₘ κ.map g).map (Prod.map f id) := by
      rw [Measure.compProd_map hg,
        Measure.map_map (hf.measurable.prodMap measurable_id) (measurable_id.prodMap hg)]
      simp only [Prod.map_comp_map, Function.comp_id, Function.id_comp]
    _ = (μ ⊗ₘ η.comap f hf.measurable).map (Prod.map f id) := by rw [Measure.compProd_congr heq]
    _ = ν ⊗ₘ η := by rw [Measure.map_prodMap_compProd_comap, hf.map_eq]

end MeasureTheory
