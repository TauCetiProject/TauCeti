/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.VariationMeasure
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv
public import TauCeti.Analysis.Distribution.TestFunction.IntegrationCurrent
public import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Extension
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Perimeter as the boundary mass of the integration current

On an oriented Euclidean space, contraction with the unit volume form identifies test
vector fields with test forms of codimension one and carries the pointwise norm to the
comass. The exterior derivative of the contracted form is the divergence times the
volume form. Hence the mass of the boundary of the integration current restricted to
a measurable set is the De Giorgi perimeter of that set.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.7 and 4.5.6.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, §12.1.
-/

public noncomputable section

open ContinuousAlternatingMap Distribution MeasureTheory Module Set TestFunction TopologicalSpace
open scoped Distributions ENNReal

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exterior differentiation after contraction by a test vector field of a constant top-degree
form gives the divergence of that field times the top form. -/
theorem extDerivCLM_postcompCLM_curryLeft_eq_divergence (hk : finrank ℝ E ≤ k + 1)
    (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (φ : 𝓓(Ω, E)) :
    extDerivCLM (postcompCLM α.curryLeft φ) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (divergenceCLM φ) := by
  classical
  let b := finBasis ℝ E
  let g (i : Fin (finrank ℝ E)) : 𝓓(Ω, ℝ) := postcompCLM (b.coord i).toContinuousLinearMap φ
  have hφ : φ = ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i) := by
    exact (sum_postcompCLM_toSpanSingleton_coord b φ).symm
  have hι (i : Fin (finrank ℝ E)) :
      postcompCLM α.curryLeft
          (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i)) =
        postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft (b i))) (g i) := by
    ext x
    simp
  rw [hφ]
  simp only [_root_.map_sum, hι, extDerivCLM_postcompCLM_toSpanSingleton_curryLeft hk,
    divergenceCLM_postcompCLM_toSpanSingleton]

end TestFunction

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} [Fact (finrank ℝ E = k + 1)]
  (o : Orientation ℝ E (Fin (k + 1)))

omit [FiniteDimensional ℝ E] in
private theorem norm_volumeFormL_curryLeft (v : E) : ‖o.volumeFormL.curryLeft v‖ = ‖v‖ := by
  have hupper : ‖o.volumeFormL.curryLeft v‖ ≤ ‖v‖ := by
    apply ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg v)
    intro w
    simpa only [curryLeft_apply_apply, volumeFormL_apply, Real.norm_eq_abs, Fin.prod_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using
      o.abs_volumeForm_apply_le (Matrix.vecCons v w)
  refine le_antisymm hupper ?_
  by_cases hv : v = 0
  · simp [hv]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨b, hb⟩ := TauCeti.exists_orthonormalBasis_fin_apply_zero_eq
    (Fact.out : finrank ℝ E = k + 1) hu
  let w : Fin k → E := Fin.tail b
  have hbw : Matrix.vecCons u w = (b : Fin (k + 1) → E) := by
    rw [← hb]
    exact Fin.cons_self_tail b
  have hprod : ∏ i, ‖w i‖ = 1 := by simp [w, Fin.tail, b.orthonormal.norm_eq_one]
  have hval : ‖o.volumeFormL.curryLeft u w‖ = 1 := by
    rw [curryLeft_apply_apply, hbw, volumeFormL_apply, Real.norm_eq_abs,
      o.abs_volumeForm_apply_of_orthonormal]
  have htest := (o.volumeFormL.curryLeft u).le_opNorm w
  rw [hval, hprod, mul_one] at htest
  have hscale : v = ‖v‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  calc
    ‖v‖ = ‖v‖ * 1 := by ring
    _ ≤ ‖v‖ * ‖o.volumeFormL.curryLeft u‖ := mul_le_mul_of_nonneg_left htest (norm_nonneg _)
    _ = ‖o.volumeFormL.curryLeft v‖ := by
      conv_rhs => rw [hscale]
      simp only [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v)]

omit [FiniteDimensional ℝ E] in
private def volumeFormInteriorLinearIsometryEquiv : E ≃ₗᵢ[ℝ] E [⋀^Fin k]→L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_succ k
  let P : E →ₗᵢ[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ⟨o.volumeFormL.curryLeft.toLinearMap, o.norm_volumeFormL_curryLeft⟩
  have hdim : finrank ℝ E = finrank ℝ (E [⋀^Fin k]→L[ℝ] ℝ) := by
    let e := (InnerProductSpace.toDual ℝ E).toLinearEquiv.trans
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toLinearEquiv.trans
        (o.formHodgeStar (k := 1) (l := k) (by simpa [add_comm] using
          (Fact.out : finrank ℝ E = k + 1).symm)))
    exact e.finrank_eq
  exact LinearIsometryEquiv.ofSurjective P
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp P.injective)

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {A : Set E}

omit [Fact (finrank ℝ E = k + 1)] in
/-- The restriction to a measurable set of the standard top-dimensional integration current
evaluates a test form by integrating its oriented coefficient over that set. -/
theorem massRestrict_integrationCurrent_apply (hA : MeasurableSet A)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ E) (hb : b.toBasis.orientation = o)
    (ω : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ)) :
    massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ω =
      ∫ x in A, ω x b ∂volume := by
  have hdim : finrank ℝ E = k + 1 := by simpa using finrank_eq_card_basis b.toBasis
  have hμ : (μHE[k + 1] : Measure E) = volume := by
    rw [← hdim]
    exact InnerProductSpace.euclideanHausdorffMeasure_eq_volume
  have h₁ : LocallyIntegrableOn (1 : E → ℝ) Ω μHE[k + 1] := by
    rw [hμ]
    exact (locallyIntegrable_const (1 : ℝ)).locallyIntegrableOn _
  have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω μHE[k + 1] :=
    LocallyIntegrableOn.indicator_of_closure (s := (Ω : Set E)) (t := A)
      (h₁.mono_set inter_subset_left) hA.nullMeasurableSet
  have hframe : (frameCurrent (1 : E → ℝ) (fun _ ↦ b) :
      𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] ℝ) = o.integrationCurrent Ω := by
    ext ζ
    rw [frameCurrent_apply h₁ measurable_const (fun _ _ ↦ b.orthonormal),
      o.integrationCurrent_apply_eq_integral_volume b hb, hμ]
    simp
  rw [← hframe, massRestrict_frameCurrent h₁ measurable_const (fun _ _ ↦ b.orthonormal) hA,
    frameCurrent_indicator_one_apply hA hAi measurable_const (fun _ _ ↦ b.orthonormal), hμ]


/-- The boundary of the set current evaluated on a contracted test vector field is the integral
of the divergence over the set. -/
theorem boundary_massRestrict_integrationCurrent_apply_curryLeft (hA : MeasurableSet A)
    (φ : 𝓓(Ω, E)) :
    (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      extDerivCLM) (postcompCLM o.volumeFormL.curryLeft φ) =
      ∫ x in A, divergenceCLM φ x ∂volume := by
  let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
  simp only [ContinuousLinearMap.comp_apply,
    extDerivCLM_postcompCLM_curryLeft_eq_divergence (Fact.out : finrank ℝ E = k + 1).le,
    o.massRestrict_integrationCurrent_apply hA b hb, postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousAlternatingMap.smul_apply,
    o.volumeFormL_apply_orthonormal b hb, smul_eq_mul, mul_one]

/-- The mass of the boundary of the top-dimensional integration current restricted to `A` is
the perimeter of `A` relative to the open set `Ω`. Either side may be infinite. -/
theorem mass_boundary_massRestrict_integrationCurrent (hA : MeasurableSet A) :
    mass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) = TauCeti.perimeter volume Ω A := by
  let T := massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
    (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)
  let e := o.volumeFormInteriorLinearIsometryEquiv
  let C : 𝓓(Ω, E) →L[ℝ] 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
    postcompCLM e.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : C = postcompCLM o.volumeFormL.curryLeft := rfl
  change mass T = _
  rw [← mass_comp_postcompCLM_linearIsometryEquiv T e]
  change mass (T ∘L C) = _
  rw [← localMass_univ, localMass_eq_iSup_ofReal_apply,
    TauCeti.perimeter_eq_iSup hA.nullMeasurableSet]
  simp only [subset_univ, iSup_pos]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [ContinuousLinearMap.comp_apply, hC]
  exact o.boundary_massRestrict_integrationCurrent_apply_curryLeft hA φ

/-- Restricting the tests to an open subset gives the perimeter of the same set in that
open subset. -/
theorem localMass_boundary_massRestrict_integrationCurrent (hA : MeasurableSet A)
    {Ω' : Opens E} (h : Ω' ≤ Ω) :
    localMass (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) Ω' =
      TauCeti.perimeter volume Ω' A := by
  let T := massRestrict (o.integrationCurrent (n := ⊤) Ω) (hA.preimage measurable_subtypeVal)
  let T' := massRestrict (o.integrationCurrent (n := ⊤) Ω') (hA.preimage measurable_subtypeVal)
  let D : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _ := extDerivCLM
  have hT : T' = T ∘L monoCLM ℝ := by
    let b := o.finOrthonormalBasis k.succ_pos (Fact.out : finrank ℝ E = k + 1)
    have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation _ _
    ext ω
    simp [T, T', o.massRestrict_integrationCurrent_apply hA b hb, monoCLM_apply, h]
  change localMass (T ∘L D) Ω' = _
  rw [← mass_comp_monoCLM h]
  change mass ((T ∘L D) ∘L monoCLM ℝ) = _
  rw [← ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM, ← hT]
  exact o.mass_boundary_massRestrict_integrationCurrent hA

/-- The boundary current's mass measure is the variation measure of the indicator. Both measures
are zero by convention when the set fails to have locally finite perimeter. -/
theorem massMeasure_boundary_massRestrict_integrationCurrent (hA : MeasurableSet A) :
    massMeasure (massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
      (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) =
      TauCeti.variationMeasure volume Ω (A.indicator 1) := by
  let T := massRestrict (o.integrationCurrent Ω) (hA.preimage measurable_subtypeVal) ∘L
    (extDerivCLM : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)
  have hfin : HasLocallyFiniteMass T ↔
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U (A.indicator 1) ≠ ∞ := by
    simp only [← TauCeti.perimeter_def]
    constructor
    · intro hT K hK hKΩ
      obtain ⟨U, hKU, hUfin⟩ := hT.exists_open_localMass_ne_top hK hKΩ
      refine ⟨Ω ⊓ U, subset_inter hKΩ hKU, ?_⟩
      rw [← o.localMass_boundary_massRestrict_integrationCurrent hA inf_le_left]
      exact ne_top_of_le_ne_top hUfin (localMass_mono inf_le_right)
    · refine fun hfin ↦ (hasLocallyFiniteMass_iff_localMass_ne_top T).2 fun K hK hKΩ ↦ ?_
      obtain ⟨U, hKU, hUfin⟩ := hfin K hK hKΩ
      have hle : localMass T (↑(Ω ⊓ U) : Set E) ≤ TauCeti.perimeter volume U A := by
        exact (o.localMass_boundary_massRestrict_integrationCurrent hA inf_le_left).trans_le
          (TauCeti.perimeter_mono inf_le_right)
      exact ne_top_of_le_ne_top hUfin
        ((localMass_mono (f := T) (subset_inter hKΩ hKU)).trans hle)
  change massMeasure T = _
  by_cases hT : HasLocallyFiniteMass T
  · have hAi : LocallyIntegrableOn (A.indicator (1 : E → ℝ)) Ω volume :=
      locallyIntegrableOn_indicator_const hA.nullMeasurableSet (1 : ℝ)
    apply Measure.OuterRegular.ext_isOpen
    intro U hU
    let W : Opens E := ⟨Subtype.val '' U, Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U hU⟩
    have hW : W ≤ Ω := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hUW : ((↑) : Ω → E) ⁻¹' (W : Set E) = U :=
      preimage_image_eq _ Subtype.val_injective
    rw [← hUW, massMeasure_preimage_coe hT W.isOpen,
      o.localMass_boundary_massRestrict_integrationCurrent hA hW,
      TauCeti.variationMeasure_preimage_coe hAi (hfin.mp hT) hW, TauCeti.perimeter_def]
  · rw [massMeasure_of_not_hasLocallyFiniteMass hT,
      TauCeti.variationMeasure_eq_zero_of_not (fun h ↦ hT (hfin.mpr h.2))]

end Orientation
