/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of inner products moved by a measure-preserving map

Moving two functions `v` and `w` by a measure-preserving measurable embedding `g` and their values
by a linear isometry `R` preserves the integral of their pointwise inner product: the integral of
`⟪(R ∘ v ∘ g) z, (R ∘ w ∘ g) z⟫` against `μ` is that of `⟪v z, w z⟫` against `ν`
(`MeasureTheory.MeasurePreserving.integral_inner_comp_comp`). No integrability is needed, since
the change of variables `MeasureTheory.MeasurePreserving.integral_comp` holds for every integrand.
Functions given by almost-everywhere representatives, such as `L²` classes, are handled by
`MeasureTheory.integral_congr_ae` at the call site.

Set integrals over preimages are computed by `MeasureTheory.MeasurePreserving.setIntegral_preimage`:
the integral of `f ∘ g` over `g ⁻¹' t` is that of `f` over `t`, for any measure-preserving `g`,
not necessarily an embedding.
-/

public section

open scoped InnerProductSpace

namespace MeasureTheory

variable {α β 𝕜 E F G : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  {ν : Measure β} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Change of variables for an inner-product pairing.** Moving both functions by a
measure-preserving measurable embedding `g` and their values by a linear isometry `R` preserves the
integral of their pointwise inner product. -/
theorem MeasurePreserving.integral_inner_comp_comp {g : α → β} (hg : MeasurePreserving g μ ν)
    (hge : MeasurableEmbedding g) (R : E →ₗᵢ[𝕜] F) (v w : β → E) :
    ∫ z, ⟪(R ∘ v ∘ g) z, (R ∘ w ∘ g) z⟫_𝕜 ∂μ = ∫ z, ⟪v z, w z⟫_𝕜 ∂ν := by
  simp only [Function.comp_apply, LinearIsometry.inner_map_map]
  exact hg.integral_comp hge fun z ↦ ⟪v z, w z⟫_𝕜

/-- The integral of `f ∘ g` over the preimage `g ⁻¹' t` is the integral of `f` over `t`. Unlike
Mathlib's `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, the map need not be a
measurable embedding, but `f` must be almost everywhere strongly measurable on `t`. -/
theorem MeasurePreserving.setIntegral_preimage [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : α → β} (hg : MeasurePreserving g μ ν) {t : Set β} (ht : MeasurableSet t) {f : β → G}
    (hf : AEStronglyMeasurable f (ν.restrict t)) :
    ∫ x in g ⁻¹' t, f (g x) ∂μ = ∫ y in t, f y ∂ν := by
  have hgt := hg.restrict_preimage ht
  rw [← hgt.map_eq] at hf ⊢
  exact (integral_map hgt.measurable.aemeasurable hf).symm

end MeasureTheory
