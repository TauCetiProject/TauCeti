/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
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

For a measure-preserving measurable equivalence `e`, `Function.invFun e` is `e.symm`, so
precomposing with it preserves integrability and integrals
(`MeasureTheory.MeasurePreserving.integrable_comp_invFun`,
`MeasureTheory.MeasurePreserving.integral_comp_invFun`). This is the form `ω ∘ (φ t)⁻¹` in which a
density is transported by the time maps `φ t` of a flow.

Averaging an integrable function over a nonempty finite family of measure-preserving maps
leaves its Bochner integral unchanged
(`MeasureTheory.integral_inv_card_smul_sum_of_measurePreserving`).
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

/-- Precomposing with `Function.invFun e` of a measure-preserving measurable equivalence `e`, that
is with `e.symm`, preserves integrals. -/
theorem MeasurePreserving.integral_comp_invFun [NormedAddCommGroup G]
    [NormedSpace ℝ G] [Nonempty α] {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) (f : α → G) :
    ∫ y, f (Function.invFun e y) ∂ν = ∫ x, f x ∂μ := by
  rw [Function.invFun_eq_of_injective_of_rightInverse e.injective e.apply_symm_apply]
  exact (he.symm e).integral_comp e.symm.measurableEmbedding f

/-- Precomposing with `Function.invFun e` of a measure-preserving measurable equivalence `e`, that
is with `e.symm`, preserves integrability. -/
theorem MeasurePreserving.integrable_comp_invFun [NormedAddCommGroup G]
    [Nonempty α] {e : α ≃ᵐ β} (he : MeasurePreserving e μ ν) {f : α → G} (hf : Integrable f μ) :
    Integrable (fun y ↦ f (Function.invFun e y)) ν := by
  rw [Function.invFun_eq_of_injective_of_rightInverse e.injective e.apply_symm_apply]
  exact ((he.symm e).integrable_comp_emb e.symm.measurableEmbedding).2 hf

end MeasureTheory

namespace MeasureTheory

/-- **Averaging over finitely many measure-preserving maps.** If a nonempty finite family
`act i : α → β` consists of measure-preserving maps from `μ` to `ν`, then the Bochner integral of
the average `(s.card : ℝ)⁻¹ • ∑ i ∈ s, f (act i x)` against `μ` equals `∫ y, f y ∂ν` for any
`ν`-integrable function `f`. -/
theorem integral_inv_card_smul_sum_of_measurePreserving {α β ι E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {s : Finset ι} (hs : s.Nonempty) {act : ι → α → β}
    (hact : ∀ i ∈ s, MeasurePreserving (act i) μ ν) {f : β → E} (hf : Integrable f ν) :
    ∫ x, (s.card : ℝ)⁻¹ • ∑ i ∈ s, f (act i x) ∂μ = ∫ y, f y ∂ν := by
  have hint : ∀ i ∈ s, Integrable (fun x ↦ f (act i x)) μ :=
    fun i hi ↦ (hact i hi).integrable_comp_of_integrable hf
  have hinv : ∀ i ∈ s, ∫ x, f (act i x) ∂μ = ∫ y, f y ∂ν := fun i hi ↦ by
    rw [← integral_map (hact i hi).measurable.aemeasurable
      (by rw [(hact i hi).map_eq]; exact hf.aestronglyMeasurable), (hact i hi).map_eq]
  rw [integral_smul, integral_finsetSum s hint, Finset.sum_congr rfl hinv, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne'), one_smul]

end MeasureTheory
