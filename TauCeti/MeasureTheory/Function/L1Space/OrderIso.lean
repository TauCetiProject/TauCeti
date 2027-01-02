/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.MeasureAlgebra.Hom.OrderIso
public import TauCeti.MeasureTheory.Function.L1Space.MeasureAlgebraHom
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Transport of Bochner L¹ by an isometric order isomorphism

An isometric order isomorphism `e` of the metric spaces of finite-measure sets modulo null sets
determines a linear isometric equivalence `OrderIso.transportL1Equiv` of Bochner spaces. It sends
the indicator of a finite-measure set to the indicator of any representative of the image class,
with the same coefficient. This characterizes the equivalence and gives the inverse and
composition laws.

The construction uses `TauCeti.IsMeasureAlgebraHom.transportL1Equiv` on representatives.
Its description by set integrals and preservation of essential bounds allow one to transport
bounded integrable densities using only `e`, even when no map of point spaces is available.

## References

* D. H. Fremlin, *Measure Theory*, Volume 3, §365 (L¹ of a measure algebra).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  proof of Theorem 1.3.26.
-/

public section

open MeasureTheory SeparationQuotient TauCeti TauCeti.FiniteMeasuredSets
open scoped ENNReal

namespace OrderIso

variable {S T U X : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
  {μ : Measure S} {ν : Measure T} {ρ : Measure U}
  (e : SeparationQuotient (FiniteMeasuredSets μ) ≃o SeparationQuotient (FiniteMeasuredSets ν))
  (he : Isometry e)
  {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

variable (𝕜) in
/-- The linear isometric equivalence on Bochner L¹ sending `𝟙_s x` to `𝟙_t x` whenever `e`
sends the class of `s` to the class of `t`. -/
noncomputable def transportL1Equiv : Lp X 1 μ ≃ₗᵢ[𝕜] Lp X 1 ν :=
  let h := (e.isometry_iff_exists_isMeasureAlgebraHom.mp he).choose_spec
  h.1.transportL1Equiv 𝕜 (e.exists_ae_eq_of_apply_mk fun s t ↦ (h.2 s t).mp)

/-- Computing the transport with any map of representatives gives the same linear isometry. -/
theorem transportL1Equiv_toLinearIsometry {θ : Set S → Set T} (hθ : IsMeasureAlgebraHom θ μ ν)
    (h : ∀ (s : FiniteMeasuredSets μ) (t : FiniteMeasuredSets ν),
      e (mk s) = mk t → θ s =ᵐ[ν] (t : Set T)) :
    (e.transportL1Equiv he 𝕜).toLinearIsometry = (hθ.transportL1 𝕜 : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν) := by
  have h' := (e.isometry_iff_exists_isMeasureAlgebraHom.mp he).choose_spec
  have heq : h'.1.transportL1 𝕜 = (hθ.transportL1 𝕜 : Lp X 1 μ →ₗᵢ[𝕜] Lp X 1 ν) := by
    refine h'.1.transportL1_congr hθ fun s hs hμs ↦ ?_
    obtain ⟨t, ht⟩ := surjective_mk (e (mk (ofMeasurableSet s hs hμs)))
    simpa only [coe_ofMeasurableSet] using
      ((h'.2 _ _).mp ht.symm).trans (h _ _ ht.symm).symm
  rw [← heq]
  exact LinearIsometry.ext (h'.1.transportL1Equiv_apply
    (e.exists_ae_eq_of_apply_mk fun s t ↦ (h'.2 s t).mp))

/-- The image of an indicator can be computed with any representative of its image class. -/
theorem transportL1Equiv_indicatorConstLp {s : FiniteMeasuredSets μ} {t : FiniteMeasuredSets ν}
    (hst : e (mk s) = mk t) (x : X) :
    e.transportL1Equiv he 𝕜 (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
      indicatorConstLp 1 t.measurableSet t.measure_ne_top x := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  rw [← LinearIsometryEquiv.coe_toLinearIsometry,
    e.transportL1Equiv_toLinearIsometry he hθ (fun a b ↦ (h a b).mp),
    hθ.transportL1_indicatorConstLp]
  exact indicatorConstLp_congr_ae _ _ _ _ ((h s t).mp hst) x

/-- The indicator formula determines the transport uniquely. -/
theorem eq_transportL1Equiv_iff {V : Lp X 1 μ ≃ₗᵢ[𝕜] Lp X 1 ν} :
    V = e.transportL1Equiv he 𝕜 ↔
      ∀ (s : FiniteMeasuredSets μ) (t : FiniteMeasuredSets ν), e (mk s) = mk t → ∀ x : X,
        V (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
          indicatorConstLp 1 t.measurableSet t.measure_ne_top x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl s t hst x
    exact e.transportL1Equiv_indicatorConstLp he hst x
  apply LinearIsometryEquiv.toLinearIsometry_injective
  refine LinearIsometry.ext_indicatorConstLp ENNReal.one_ne_top fun s hs hμs x ↦ ?_
  obtain ⟨t, ht⟩ := surjective_mk (e (mk (ofMeasurableSet s hs hμs)))
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry, coe_ofMeasurableSet] using
    (h _ _ ht.symm x).trans (e.transportL1Equiv_indicatorConstLp he ht.symm x).symm

/-- The identity isomorphism acts trivially on L¹. -/
@[simp]
theorem transportL1Equiv_refl :
    (OrderIso.refl (SeparationQuotient (FiniteMeasuredSets μ))).transportL1Equiv
      isometry_id 𝕜 = LinearIsometryEquiv.refl 𝕜 (Lp X 1 μ) := by
  symm
  refine (eq_transportL1Equiv_iff _ _).2 fun s t hst x ↦ ?_
  rw [OrderIso.refl_apply, mk_eq_mk_iff_ae_eq] at hst
  simpa using indicatorConstLp_congr_ae (p := 1) s.measurableSet t.measurableSet
    s.measure_ne_top t.measure_ne_top hst x

/-- Transport along the inverse is the inverse transport. -/
@[simp]
theorem transportL1Equiv_symm (h : Isometry e.symm) :
    e.symm.transportL1Equiv h 𝕜 =
      (e.transportL1Equiv (h.right_inv e.symm_apply_apply) 𝕜 : Lp X 1 μ ≃ₗᵢ[𝕜] Lp X 1 ν).symm := by
  symm
  refine (eq_transportL1Equiv_iff _ _).2 fun t s hts x ↦ ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (e.transportL1Equiv_indicatorConstLp (h.right_inv e.symm_apply_apply)
    (e.symm_apply_eq.mp hts).symm x).symm

/-- Transport is compatible with composition of isomorphisms. -/
theorem transportL1Equiv_trans
    (e' : SeparationQuotient (FiniteMeasuredSets ν) ≃o SeparationQuotient (FiniteMeasuredSets ρ))
    (he' : Isometry e') :
    (e.trans e').transportL1Equiv (he'.comp he) 𝕜 =
      (e.transportL1Equiv he 𝕜 : Lp X 1 μ ≃ₗᵢ[𝕜] Lp X 1 ν).trans (e'.transportL1Equiv he' 𝕜) := by
  symm
  refine (eq_transportL1Equiv_iff _ _).2 fun s u hsu x ↦ ?_
  obtain ⟨t, ht⟩ := surjective_mk (e (mk s))
  rw [LinearIsometryEquiv.trans_apply, e.transportL1Equiv_indicatorConstLp he ht.symm]
  exact e'.transportL1Equiv_indicatorConstLp he' (by rw [ht, ← trans_apply, hsu]) x

/-- Essential bounds are preserved, including the case of unbounded integrable functions. -/
@[simp]
theorem eLpNorm_top_transportL1Equiv (f : Lp X 1 μ) :
    eLpNorm (e.transportL1Equiv he 𝕜 f) ∞ ν = eLpNorm f ∞ μ := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  rw [← LinearIsometryEquiv.coe_toLinearIsometry,
    e.transportL1Equiv_toLinearIsometry he hθ (fun a b ↦ (h a b).mp), hθ.eLpNorm_top_transportL1]

/-- Transport preserves the Bochner integral over the whole space for arbitrary measures. -/
@[simp]
theorem integral_transportL1Equiv (f : Lp X 1 μ) :
    ∫ b, e.transportL1Equiv he 𝕜 f b ∂ν = ∫ a, f a ∂μ := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  rw [← LinearIsometryEquiv.coe_toLinearIsometry,
    e.transportL1Equiv_toLinearIsometry he hθ (fun a b ↦ (h a b).mp), hθ.integral_transportL1]

/-- Corresponding finite-measure sets have equal integrals of corresponding functions. -/
theorem setIntegral_transportL1Equiv {s : FiniteMeasuredSets μ} {t : FiniteMeasuredSets ν}
    (hst : e (mk s) = mk t) (f : Lp X 1 μ) :
    ∫ b in (t : Set T), e.transportL1Equiv he 𝕜 f b ∂ν = ∫ a in (s : Set S), f a ∂μ := by
  obtain ⟨θ, hθ, h⟩ := e.isometry_iff_exists_isMeasureAlgebraHom.mp he
  rw [← LinearIsometryEquiv.coe_toLinearIsometry,
    e.transportL1Equiv_toLinearIsometry he hθ (fun a b ↦ (h a b).mp),
    ← setIntegral_congr_set ((h s t).mp hst), hθ.setIntegral_transportL1 s.measurableSet
      s.measure_ne_top]

/-- Equality of integrals on corresponding finite-measure sets characterizes transport,
even for measures that are not σ-finite. -/
theorem transportL1Equiv_apply_eq_iff {f : Lp X 1 μ} {g : Lp X 1 ν} :
    e.transportL1Equiv he 𝕜 f = g ↔
      ∀ (s : FiniteMeasuredSets μ) (t : FiniteMeasuredSets ν), e (mk s) = mk t →
        ∫ b in (t : Set T), g b ∂ν = ∫ a in (s : Set S), f a ∂μ := by
  constructor
  · rintro rfl s t hst
    exact e.setIntegral_transportL1Equiv he hst f
  · intro h
    apply Lp.ext
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn _)
      (L1.integrable_coeFn _) fun t ht hνt ↦ ?_
    obtain ⟨s, hst⟩ := (e.surjective.comp surjective_mk) (mk (ofMeasurableSet t ht hνt.ne))
    simpa only [coe_ofMeasurableSet] using
      (e.setIntegral_transportL1Equiv he (𝕜 := 𝕜) hst f).trans (h _ _ hst).symm

end OrderIso
