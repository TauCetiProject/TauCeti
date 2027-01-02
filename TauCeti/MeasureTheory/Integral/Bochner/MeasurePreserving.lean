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
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Prod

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

For a measure-preserving automorphism, `MeasureTheory.MeasurePreserving.integral_smul_comp_sub_eq`
transfers a difference from a vector-valued function to its scalar factor along the inverse map.

The reflection `(x, y) ↦ (-x, y)` preserves integrals against a product measure whose first factor
is invariant under negation (`MeasureTheory.integral_comp_neg_fst`).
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
    ∫ x in g ⁻¹' t, f (g x) ∂μ = ∫ y in t, f y ∂ν :=
  (hg.restrict_preimage ht).hasLaw.integral_comp hf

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

/-- **Summation by parts for a measure-preserving equivalence.** A difference along `e` on
the vector factor moves to a difference along `e.symm` on the scalar factor. Only the shifted
pairing must be integrable. If the unshifted pairing is not integrable, both sides vanish. -/
theorem MeasurePreserving.integral_smul_comp_sub_eq {R F : Type*} [Ring R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module R F] {e : α ≃ᵐ α}
    (he : MeasurePreserving e μ μ) {f : α → F} {φ : α → R}
    (h₁ : Integrable (fun y ↦ φ (e.symm y) • f y) μ) :
    ∫ x, φ x • (f (e x) - f x) ∂μ = ∫ y, (φ (e.symm y) - φ y) • f y ∂μ := by
  have h₂ : Integrable (fun x ↦ φ x • f (e x)) μ := by
    simpa [Function.comp_def] using he.integrable_comp_of_integrable h₁
  simp only [smul_sub, sub_smul]
  by_cases h₀ : Integrable (fun y ↦ φ y • f y) μ
  · rw [integral_sub h₂ h₀, integral_sub h₁ h₀,
      ← he.integral_comp' (fun y ↦ φ (e.symm y) • f y)]
    simp
  · rw [integral_undef, integral_undef]
    · exact fun h ↦ h₀ (by simpa [Pi.sub_def] using h₁.sub h)
    · exact fun h ↦ h₀ (by simpa [Pi.sub_def] using h₂.sub h)

/-- Negating the first coordinate preserves integrals against a product measure `μ.prod ν` whose
first factor is invariant under negation. No integrability or finiteness is needed. -/
theorem integral_comp_neg_fst {Γ : Type*} [InvolutiveNeg Γ] [MeasurableSpace Γ] [MeasurableNeg Γ]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (μ : Measure Γ) [μ.IsNegInvariant] (ν : Measure β)
    (f : Γ × β → G) :
    ∫ z, f (-z.1, z.2) ∂(μ.prod ν) = ∫ z, f z ∂(μ.prod ν) :=
  ((Measure.measurePreserving_neg μ).prodMap_of_sfinite_imp (.id ν) id).integral_comp
    ((MeasurableEquiv.neg Γ).prodCongr (MeasurableEquiv.refl β)).measurableEmbedding f

end MeasureTheory
