/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Haar
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.MeasureTheory.Group.QuotientMeasure.Probability

/-!
# The invariant probability measure on a coset space of a compact group

For a subgroup `K` of a compact group `G`, the image of the normalized Haar measure of `G` is a
`G`-invariant probability measure `TauCeti.quotientHaarProb K` on `G ⧸ K`. For a compact subgroup
`K` it is the only one, and integration over `G` is integration over the cosets followed by
integration over `G ⧸ K`: `∫_G f(g) dg = ∫_{G ⧸ K} ∫_K f(g k) dk d(gK)`. Integrals over the product
of `G ⧸ K` with another space lift to `G` in the same way.

The σ-algebra on `G ⧸ K` is the quotient σ-algebra. Joint measurability of the multiplication of
`G` holds for example if `G` is second countable, as every compact Lie group is.

## Main definitions

* `TauCeti.quotientHaarProb K`: the image of `TauCeti.haarProb G` on `G ⧸ K`.

## Main results

* `TauCeti.lintegral_haarProb_eq_lintegral_quotientHaarProb`,
  `TauCeti.integral_haarProb_eq_integral_quotientHaarProb`: the quotient integration formula.
* `TauCeti.lintegral_quotientHaarProb_prod`, `TauCeti.integral_quotientHaarProb_prod`: integrals
  over a product `(G ⧸ K) × X` as iterated integrals over `G` and `X`.
* `TauCeti.eq_quotientHaarProb`: uniqueness of the invariant probability measure.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, CRC Press, 1995, §2.6.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter I, §5.
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

section Basic

variable (K : Subgroup G)

/-- The image of the normalized Haar measure of a compact group `G` on the coset space `G ⧸ K`. -/
def quotientHaarProb : Measure (G ⧸ K) :=
  (haarProb G).map QuotientGroup.mk

theorem quotientHaarProb_def : quotientHaarProb K = (haarProb G).map QuotientGroup.mk := by
  rw [quotientHaarProb]

/-- The projection `G → G ⧸ K` preserves the normalized measures. -/
theorem measurePreserving_quotientMk_haarProb :
    MeasurePreserving (QuotientGroup.mk : G → G ⧸ K) (haarProb G) (quotientHaarProb K) :=
  ⟨QuotientGroup.measurable_coe, (quotientHaarProb_def K).symm⟩

instance isProbabilityMeasure_quotientHaarProb : IsProbabilityMeasure (quotientHaarProb K) := by
  rw [quotientHaarProb_def]
  exact (Measure.isProbabilityMeasure_map_iff QuotientGroup.measurable_coe.aemeasurable).2
    inferInstance

/-- The measure on `G ⧸ K` is invariant under the translations by elements of `G`. -/
instance smulInvariantMeasure_quotientHaarProb :
    SMulInvariantMeasure G (G ⧸ K) (quotientHaarProb K) :=
  smulInvariantMeasure_map (haarProb G) _ (fun _ _ ↦ rfl) QuotientGroup.measurable_coe

/-- The lower integral over `G ⧸ K` of a function of the coset `gK` is its lower integral
over `G`. -/
theorem lintegral_quotientHaarProb {f : G ⧸ K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂quotientHaarProb K = ∫⁻ g : G, f g ∂haarProb G :=
  ((measurePreserving_quotientMk_haarProb K).lintegral_comp hf).symm

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]

/-- **The product integration formula for nonnegative functions**: the lower integral of `f` over
`(G ⧸ K) × X` is the iterated lower integral of `f (gK, x)` over `X` and `G`. -/
theorem lintegral_quotientHaarProb_prod {f : (G ⧸ K) × X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(quotientHaarProb K).prod ν = ∫⁻ g : G, ∫⁻ x, f (g, x) ∂ν ∂haarProb G := by
  rw [lintegral_prod _ hf.aemeasurable, lintegral_quotientHaarProb K hf.lintegral_prod_right']

/-- **The product integration formula for integrable functions**: the integral of `f` over
`(G ⧸ K) × X` is the iterated integral of `f (gK, x)` over `X` and `G`. -/
theorem integral_quotientHaarProb_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (G ⧸ K) × X → F} (hf : Integrable f ((quotientHaarProb K).prod ν)) :
    ∫ p, f p ∂(quotientHaarProb K).prod ν = ∫ g : G, ∫ x, f (g, x) ∂ν ∂haarProb G := by
  have h := hf.integral_prod_left.aestronglyMeasurable
  rw [quotientHaarProb_def] at h
  rw [integral_prod _ hf, quotientHaarProb_def,
    integral_map QuotientGroup.measurable_coe.aemeasurable h]

end Basic

section Op

variable {G : Type*} [Group G] [MeasurableSpace G] (K : Subgroup G)

/-- The bijection `K ≃ K.op` is an isomorphism of measurable spaces. -/
private def measurableEquivOp : K ≃ᵐ K.op where
  toEquiv := K.equivOp
  measurable_toFun := (measurable_mul_op.comp measurable_subtypeVal).subtype_mk
  measurable_invFun := (measurable_mul_unop.comp measurable_subtypeVal).subtype_mk

private instance measurableMul_op [MeasurableMul G] : MeasurableMul K.op where
  measurable_const_mul c :=
    ((measurable_const_mul (c : Gᵐᵒᵖ)).comp measurable_subtypeVal).subtype_mk
  measurable_mul_const c :=
    ((measurable_mul_const (c : Gᵐᵒᵖ)).comp measurable_subtypeVal).subtype_mk

end Op

section CompactSubgroup

variable (K : Subgroup G) [CompactSpace K]

/-- The normalized Haar measure of `K`, on the group `K.op` that acts on `G` by right
multiplication. -/
private def opHaarProb : Measure K.op :=
  (haarProb K).map (measurableEquivOp K)

private instance isProbabilityMeasure_opHaarProb : IsProbabilityMeasure (opHaarProb K) :=
  (Measure.isProbabilityMeasure_map_iff (measurableEquivOp K).measurable.aemeasurable).2
    inferInstance

private instance isMulRightInvariant_opHaarProb : (opHaarProb K).IsMulRightInvariant := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (measurableEquivOp K).surjective h
  have hcomm : (· * measurableEquivOp K k) ∘ measurableEquivOp K =
      measurableEquivOp K ∘ (k * ·) := rfl
  rw [opHaarProb, Measure.map_map (measurable_mul_const _) (measurableEquivOp K).measurable, hcomm,
    ← Measure.map_map (measurableEquivOp K).measurable (measurable_const_mul k),
    map_mul_left_eq_self]

variable [MeasurableMul₂ G]

/-- The unfolding of a measure on `G ⧸ K` to `G` along the cosets. -/
private def cosetUnfold (ρ : Measure (G ⧸ K)) : Measure G :=
  (opHaarProb K).orbitUnfold ρ

private theorem cosetUnfold_quotientHaarProb : cosetUnfold K (quotientHaarProb K) = haarProb G := by
  rw [cosetUnfold, quotientHaarProb_def]
  exact Measure.orbitUnfold_map_quotient_mk (haarProb G)

omit [CompactSpace G] in
private theorem lintegral_cosetUnfold (ρ : Measure (G ⧸ K)) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂cosetUnfold K ρ = ∫⁻ x, ∫⁻ k : K, f (x.out * k) ∂haarProb K ∂ρ := by
  refine (Measure.lintegral_orbitUnfold ρ hf.aemeasurable).trans (lintegral_congr fun x ↦ ?_)
  exact lintegral_map (hf.comp (measurable_smul_const x.out)) (measurableEquivOp K).measurable

/-- **The quotient integration formula for nonnegative functions**:
`∫_G f(g) dg = ∫_{G ⧸ K} ∫_K f(g k) dk d(gK)` for the normalized measures. -/
theorem lintegral_haarProb_eq_lintegral_quotientHaarProb {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂haarProb G = ∫⁻ x, ∫⁻ k : K, f (x.out * k) ∂haarProb K ∂quotientHaarProb K := by
  rw [← lintegral_cosetUnfold K _ hf, cosetUnfold_quotientHaarProb]

/-- **The quotient integration formula for integrable functions**:
`∫_G f(g) dg = ∫_{G ⧸ K} ∫_K f(g k) dk d(gK)` for the normalized measures. -/
theorem integral_haarProb_eq_integral_quotientHaarProb {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : G → F} (hf : Integrable f (haarProb G)) :
    ∫ g, f g ∂haarProb G = ∫ x, ∫ k : K, f (x.out * k) ∂haarProb K ∂quotientHaarProb K := by
  have hK := cosetUnfold_quotientHaarProb K
  rw [← hK] at hf
  rw [← hK]
  refine (Measure.integral_orbitUnfold hf).trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  exact integral_map_equiv (measurableEquivOp K) fun h ↦ f (h • x.out)

/-- **Uniqueness of the invariant probability measure**: for a compact subgroup `K`, a probability
measure on `G ⧸ K` that is invariant under the translations by elements of `G` is the image of the
normalized Haar measure of `G`. -/
theorem eq_quotientHaarProb (ρ : Measure (G ⧸ K)) [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure G (G ⧸ K) ρ] : ρ = quotientHaarProb K := by
  have hprob : IsProbabilityMeasure (cosetUnfold K ρ) := ⟨by
    rw [← lintegral_one, lintegral_cosetUnfold K ρ measurable_const]
    simp only [lintegral_one, measure_univ]⟩
  have hinv : (cosetUnfold K ρ).IsMulLeftInvariant := by
    -- The coset space `G ⧸ K` is by definition the orbit space of the action of `K.op` on `G`.
    have hρ : SMulInvariantMeasure G (MulAction.orbitRel.Quotient K.op G) ρ :=
      ‹SMulInvariantMeasure G (G ⧸ K) ρ›
    have h : SMulInvariantMeasure G G (cosetUnfold K ρ) :=
      Measure.smulInvariantMeasure_orbitUnfold (H := K.op) (ρ := ρ) G
    exact ⟨fun g ↦ (measurePreserving_smul g (cosetUnfold K ρ)).map_eq⟩
  rw [quotientHaarProb_def,
    ← eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure G (cosetUnfold K ρ)]
  exact (Measure.map_quotient_mk_orbitUnfold ρ).symm

end CompactSubgroup

end TauCeti
