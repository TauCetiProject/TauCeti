/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.MeasureTheory.Group.QuasiInvariant
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The invariant measure on `ℍ` and the Lebesgue measure on `ℂ`

Comparison of Mathlib's invariant measure `volume : Measure ℍ` (`dx dy / y²`) with the
pullback of the Lebesgue measure along the embedding `ℍ ↪ ℂ`: the two are mutually
absolutely continuous, since the density `(Im τ)⁻²` is everywhere positive. Consequently
the invariant measure is positive on nonempty open sets, and preimages of Lebesgue-null
subsets of `ℂ` are null in `ℍ`. Conversely the Lebesgue measure is the invariant measure
weighted by `(Im τ)²`, so it is not invariant under `GL(2, ℝ)` but quasi-invariant: its translate
by `g` has density `(Im (g⁻¹ • τ) / Im τ)²`, which for `g ∈ SL(2, ℝ)` is `|a - c τ|⁻⁴`.

## Main results

* `UpperHalfPlane.volume_absolutelyContinuous_comap`,
  `UpperHalfPlane.comap_absolutelyContinuous_volume`: mutual absolute continuity.
* the `IsOpenPosMeasure` instance for `volume : Measure ℍ`.
* `UpperHalfPlane.volume_preimage_coe_null`: preimages of Lebesgue-null sets are null.
* `UpperHalfPlane.integral_eq_setIntegral_inv_im_sq_smul`: the invariant integral of `φ` is the
  Lebesgue integral of `(Im w)⁻² φ(w)` over the upper half-plane of `ℂ`.
* `UpperHalfPlane.lintegral_eq_setLIntegral_inv_im_sq_mul`: the same for lower Lebesgue integrals
  of arbitrary functions `φ : ℍ → ℝ≥0∞`, with `UpperHalfPlane.setLIntegral_preimage_coe` for the
  integral over a measurable set.
* `UpperHalfPlane.setLIntegral_comp_ofComplex_le`: over a set on which `im ≤ M`, the Lebesgue
  integral is at most `M²` times the invariant one.
* `UpperHalfPlane.aestronglyMeasurable_comp_ofComplex`: almost everywhere strong measurability
  passes from the invariant measure to the Lebesgue measure.
* `IsCompact.integrableOn_volume_iff_integrableOn_comap_coe`: on a compact set, integrability for
  the invariant measure and for the pulled-back Lebesgue measure agree.
* `UpperHalfPlane.locallyIntegrable_iff_locallyIntegrableOn_comp_ofComplex`: local integrability on
  `ℍ` for the invariant measure is local integrability on the upper half-plane of `ℂ` for the
  Lebesgue measure.
* the `NullSingletonClass` instance for `volume : Measure ℍ`: points, hence countable sets, are
  null.
* `UpperHalfPlane.volume_setOf_re_mem_and_lt_im`: for `A > 0`, the region
  `{re z ∈ S, A < im z}` has invariant measure `volume S * ENNReal.ofReal A⁻¹`.
* `UpperHalfPlane.setLIntegral_setOf_re_mem_and_lt_im`: over the region `{re z ∈ S, A < im z}`,
  `A ≥ 0`, the invariant lintegral is the iterated integral `∫_A^∞ y⁻² ∫_S φ(x + iy) dx dy`.
* `UpperHalfPlane.comap_coe_volume_eq_withDensity`: the pulled-back Lebesgue measure is the
  invariant measure weighted by `(Im τ)²`.
* `UpperHalfPlane.isQuasiInvariantWith_comap_coe_volume`: the pulled-back Lebesgue measure is
  quasi-invariant under `GL(2, ℝ)`, with density `ρ(g, τ) = (Im (g⁻¹ • τ) / Im τ)²`.
* `UpperHalfPlane.isQuasiInvariantWith_comap_coe_volume_specialLinearGroup`: for
  `g = [[a, b], [c, d]] ∈ SL(2, ℝ)` this density is `|a - c τ|⁻⁴`, the Jacobian of `g⁻¹`.

Split out of the Petersson inner-product development ported from the AINTLIB
`LeanModularForms` project
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>,
`Modularforms/PeterssonInnerProduct.lean`, Chris Birkbeck).
-/

public section

noncomputable section

open MeasureTheory Measure Set

open scoped NNReal ENNReal MatrixGroups

namespace UpperHalfPlane

/-- The extension of the identity on the upper half-plane to all of `ℂ` is measurable. -/
@[fun_prop]
theorem measurable_ofComplex : Measurable ofComplex := by
  classical
  apply measurableEmbedding_coe.measurable_comp_iff.mp
  have h : UpperHalfPlane.coe ∘ ofComplex =
      {w : ℂ | 0 < w.im}.piecewise id (fun _ ↦ ((Classical.choice inferInstance : ℍ) : ℂ)) := by
    ext1 w
    by_cases hw : 0 < w.im <;> simp [ofComplex_apply_eq_ite, hw]
  rw [h]
  exact measurable_id.piecewise (isOpen_lt continuous_const Complex.continuous_im).measurableSet
    measurable_const

/-- The pullback of the Lebesgue measure along `ℍ ↪ ℂ` is positive on nonempty open sets. -/
instance : IsOpenPosMeasure (Measure.comap UpperHalfPlane.coe (volume : Measure ℂ)) :=
  IsOpenPosMeasure.comap volume isOpenEmbedding_coe

/-- The invariant measure is absolutely continuous w.r.t. the pullback of the Lebesgue
measure along `ℍ ↪ ℂ`. -/
theorem volume_absolutelyContinuous_comap :
    (volume : Measure ℍ) ≪ Measure.comap UpperHalfPlane.coe volume := by
  rw [volume_def]
  exact withDensity_absolutelyContinuous _ _

/-- The pullback of the Lebesgue measure along `ℍ ↪ ℂ` is absolutely continuous w.r.t. the
invariant measure, since the density `(Im τ)⁻²` is everywhere positive on `ℍ`. -/
theorem comap_absolutelyContinuous_volume :
    Measure.comap UpperHalfPlane.coe (volume : Measure ℂ) ≪ (volume : Measure ℍ) := by
  rw [volume_def]
  refine withDensity_absolutelyContinuous' (Measurable.aemeasurable (by fun_prop))
    (ae_of_all _ fun τ ↦ ?_)
  simp [τ.im_ne_zero]

/-- The invariant measure gives positive mass to nonempty open sets. -/
instance : IsOpenPosMeasure (volume : Measure ℍ) :=
  comap_absolutelyContinuous_volume.isOpenPosMeasure

/-- If a subset of `ℂ` has zero Lebesgue measure, its preimage in `ℍ` has zero invariant
measure. -/
theorem volume_preimage_coe_null {S : Set ℂ} (hS : volume S = 0) :
    (volume : Measure ℍ) (UpperHalfPlane.coe ⁻¹' S) = 0 := by
  refine volume_absolutelyContinuous_comap ?_
  rw [isOpenEmbedding_coe.measurableEmbedding.comap_apply]
  exact measure_mono_null (image_preimage_subset _ _) hS

/-- Points of `ℍ` have zero invariant measure. -/
instance : NullSingletonClass (volume : Measure ℍ) where
  measure_singleton τ := by
    have h := volume_preimage_coe_null (measure_singleton (τ : ℂ))
    rwa [← image_singleton, isOpenEmbedding_coe.injective.preimage_image] at h

/-- **The invariant integral as a Lebesgue integral.** For every `φ : ℍ → E`, the integral of
`φ` against the invariant measure `dx dy / y²` is the Lebesgue integral over the open upper
half-plane of `ℂ` of `φ` read through `UpperHalfPlane.ofComplex`, weighted by `(Im w)⁻²`. -/
theorem integral_eq_setIntegral_inv_im_sq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : ℍ → E) :
    ∫ z, φ z = ∫ w in upperHalfPlaneSet, (w.im ^ 2)⁻¹ • φ (ofComplex w) := by
  rw [volume_def, integral_withDensity_eq_integral_smul, ← range_coe,
    ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integral_map]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [ofComplex_apply, NNReal.smul_def]
  · fun_prop

/-- **The invariant lintegral as a Lebesgue integral.** For every `φ : ℍ → ℝ≥0∞`, measurable or
not, the integral of `φ` against the invariant measure `dx dy / y²` is the Lebesgue integral over
the open upper half-plane of `ℂ` of `φ` read through `UpperHalfPlane.ofComplex`, weighted by
`(Im w)⁻²`. -/
theorem lintegral_eq_setLIntegral_inv_im_sq_mul (φ : ℍ → ℝ≥0∞) :
    ∫⁻ z, φ z = ∫⁻ w in upperHalfPlaneSet, ENNReal.ofReal (w.im ^ 2)⁻¹ * φ (ofComplex w) := by
  rw [volume_def, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top), ← range_coe,
    ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.lintegral_map]
  refine lintegral_congr fun τ ↦ ?_
  simp [ofComplex_apply, ← ENNReal.ofReal_coe_nnreal]

/-- **The invariant lintegral over a set as a Lebesgue integral.** For a measurable set `V` in the
open upper half-plane of `ℂ` and every `φ : ℍ → ℝ≥0∞`, the integral over `V ⊆ ℍ` of `φ` against the
invariant measure `dx dy / y²` is the Lebesgue integral over `V` of `φ` read through
`UpperHalfPlane.ofComplex`, weighted by `(Im w)⁻²`. -/
theorem setLIntegral_preimage_coe {V : Set ℂ} (hVm : MeasurableSet V)
    (hV : V ⊆ upperHalfPlaneSet) (φ : ℍ → ℝ≥0∞) :
    ∫⁻ z in UpperHalfPlane.coe ⁻¹' V, φ z =
      ∫⁻ w in V, ENNReal.ofReal (w.im ^ 2)⁻¹ * φ (ofComplex w) := by
  rw [← lintegral_indicator (hVm.preimage UpperHalfPlane.continuous_coe.measurable),
    lintegral_eq_setLIntegral_inv_im_sq_mul]
  conv_rhs => rw [← inter_eq_left.2 hV, ← setLIntegral_indicator hVm]
  refine setLIntegral_congr_fun isOpen_upperHalfPlaneSet.measurableSet fun w hw ↦ ?_
  by_cases hwV : w ∈ V <;> simp [indicator, ofComplex_apply_of_im_pos hw, hwV]

/-- **The Lebesgue lintegral is controlled by the invariant one at bounded height.** On a measurable
set `V` in the open upper half-plane of `ℂ` on which `im ≤ M`, the Lebesgue integral of `φ`, read
through `UpperHalfPlane.ofComplex`, is at most `M²` times its integral against the invariant measure
`dx dy / y²`. -/
theorem setLIntegral_comp_ofComplex_le {V : Set ℂ} (hVm : MeasurableSet V)
    (hV : V ⊆ upperHalfPlaneSet) {M : ℝ} (hM : ∀ w ∈ V, w.im ≤ M) (φ : ℍ → ℝ≥0∞) :
    ∫⁻ w in V, φ (ofComplex w) ≤
      ENNReal.ofReal (M ^ 2) * ∫⁻ z in UpperHalfPlane.coe ⁻¹' V, φ z := by
  rw [setLIntegral_preimage_coe hVm hV, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hVm fun w hw ↦ ?_
  have him : 0 < w.im := hV hw
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg M)]
  refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_left₀ him.le (hM w hw) 2

/-- The region of `ℍ` lying above the height `A > 0` and over a set `S` of real parts has
invariant measure `volume S * ENNReal.ofReal A⁻¹`. -/
theorem volume_setOf_re_mem_and_lt_im (S : Set ℝ) {A : ℝ} (hA : 0 < A) :
    volume {z : ℍ | z.re ∈ S ∧ A < z.im} = volume S * ENNReal.ofReal A⁻¹ := by
  have himage : (↑) '' {z : ℍ | z.re ∈ S ∧ A < z.im} =
      Complex.measurableEquivRealProd ⁻¹' (S ×ˢ Ioi A) := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨⟨w, hA.trans hw.2⟩, by simpa using hw, rfl⟩⟩
    rintro ⟨z, hz, rfl⟩
    simpa using hz
  rw [volume_eq_lintegral, himage]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) _).trans ?_
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  simp only
  rw [TauCeti.lintegral_Ioi_inv_sq hA, setLIntegral_const, mul_comm]

/-- A function on `ℍ` that is almost everywhere strongly measurable for the invariant measure is so,
read through `UpperHalfPlane.ofComplex`, for the Lebesgue measure of the open upper half-plane. -/
theorem aestronglyMeasurable_comp_ofComplex {E : Type*} [TopologicalSpace E] {f : ℍ → E}
    (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (f ∘ ofComplex) (volume.restrict upperHalfPlaneSet) := by
  rw [← range_coe, ← measurableEmbedding_coe.map_comap,
    measurableEmbedding_coe.aestronglyMeasurable_map_iff]
  have hcomp : (f ∘ ofComplex) ∘ UpperHalfPlane.coe = f := by
    funext z
    simp
  rw [hcomp]
  exact hf.mono_ac comap_absolutelyContinuous_volume

/-- **Integrability on a compact set of `ℍ`**: the density `(Im τ)⁻²` is bounded above and below on
a compact set, so integrability there for the invariant measure `dx dy / y²` and for the pulled-back
Lebesgue measure agree. -/
theorem _root_.IsCompact.integrableOn_volume_iff_integrableOn_comap_coe {E : Type*}
    [NormedAddCommGroup E] {f : ℍ → E} {K : Set ℍ} (hK : IsCompact K) :
    IntegrableOn f K ↔ IntegrableOn f K (Measure.comap UpperHalfPlane.coe volume) := by
  -- It is enough to treat the real-valued function `‖f‖`: the null sets of the measures agree.
  have hmeas : AEStronglyMeasurable f (volume.restrict K) ↔
      AEStronglyMeasurable f ((Measure.comap UpperHalfPlane.coe volume).restrict K) :=
    ⟨fun h ↦ h.mono_ac (comap_absolutelyContinuous_volume.restrict K),
      fun h ↦ h.mono_ac (volume_absolutelyContinuous_comap.restrict K)⟩
  have hnorm : IntegrableOn (fun τ ↦ ‖f τ‖) K ↔
      IntegrableOn (fun τ ↦ ‖f τ‖) K (Measure.comap UpperHalfPlane.coe volume) := by
    rw [IntegrableOn, volume_def, restrict_withDensity hK.measurableSet,
      integrable_withDensity_iff_integrable_smul (by fun_prop)]
    have hd (c g : ℍ → ℝ) (hc : Continuous c)
        (hg : IntegrableOn g K (Measure.comap UpperHalfPlane.coe volume)) :
        IntegrableOn (fun τ ↦ c τ • g τ) K (Measure.comap UpperHalfPlane.coe volume) :=
      hg.continuousOn_smul hc.continuousOn hK
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · refine (hd (fun τ ↦ τ.im ^ 2) _ (by fun_prop) h).congr (ae_of_all _ fun τ ↦ ?_)
      simp [NNReal.smul_def, τ.im_pos.ne']
    · refine (hd (fun τ ↦ (1 / τ.im) ^ 2) _
        (by fun_prop (disch := exact fun τ ↦ τ.im_pos.ne')) h).congr (ae_of_all _ fun τ ↦ ?_)
      simp [NNReal.smul_def]
  exact ⟨fun h ↦ (integrable_norm_iff (hmeas.1 h.1)).1 (hnorm.1 h.norm),
    fun h ↦ (integrable_norm_iff (hmeas.2 h.1)).1 (hnorm.2 h.norm)⟩

/-- **Local integrability on `ℍ`**: a function on `ℍ` is locally integrable for the invariant
measure `dx dy / y²` exactly when, read through `ofComplex`, it is locally integrable on the upper
half-plane of `ℂ` for the Lebesgue measure. -/
theorem locallyIntegrable_iff_locallyIntegrableOn_comp_ofComplex {E : Type*}
    [NormedAddCommGroup E] {f : ℍ → E} :
    LocallyIntegrable f ↔ LocallyIntegrableOn (f ∘ ofComplex) upperHalfPlaneSet := by
  have hcomp : (f ∘ ofComplex) ∘ UpperHalfPlane.coe = f := funext fun z ↦ by simp
  have hset {K : Set ℂ} (hK : K ⊆ upperHalfPlaneSet) (hKc : IsCompact K) :
      IntegrableOn f (UpperHalfPlane.coe ⁻¹' K) ↔ IntegrableOn (f ∘ ofComplex) K := by
    have hK' : K ⊆ range UpperHalfPlane.coe := by rwa [range_coe]
    rw [(isOpenEmbedding_coe.isInducing.isCompact_preimage'
      hKc hK').integrableOn_volume_iff_integrableOn_comap_coe,
      measurableEmbedding_coe.integrableOn_iff_comap hK', hcomp]
  rw [locallyIntegrable_iff, locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed]
  refine ⟨fun h K hK hKc ↦ (hset hK hKc).1 (h _ ?_), fun h K hK ↦ ?_⟩
  · exact isOpenEmbedding_coe.isInducing.isCompact_preimage' hKc (by rwa [range_coe])
  · have hsub : UpperHalfPlane.coe '' K ⊆ upperHalfPlaneSet := by
      rintro _ ⟨z, -, rfl⟩
      exact z.im_pos
    have hKc := hK.image continuous_coe
    have := (hset hsub hKc).2 (h _ hsub hKc)
    rwa [preimage_image_eq _ isOpenEmbedding_coe.injective] at this

/-- **The invariant lintegral over a vertical strip as an iterated integral.** For a measurable set
`S` of real parts and a height `A ≥ 0`, the integral of an almost everywhere measurable
`φ : ℍ → ℝ≥0∞` over the region `{re z ∈ S, A < im z}` against the invariant measure is
`∫_A^∞ y⁻² ∫_S φ(x + iy) dx dy`. -/
theorem setLIntegral_setOf_re_mem_and_lt_im {S : Set ℝ} (hS : MeasurableSet S) {A : ℝ}
    (hA : 0 ≤ A) {φ : ℍ → ℝ≥0∞} (hφ : AEMeasurable φ) :
    ∫⁻ z in {z : ℍ | z.re ∈ S ∧ A < z.im}, φ z =
      ∫⁻ y in Ioi A, ENNReal.ofReal (y ^ 2)⁻¹ *
        ∫⁻ x in S, φ (ofComplex (x + y * Complex.I)) := by
  set T : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (S ×ˢ Ioi A)
  have hSA : MeasurableSet (S ×ˢ Ioi A) := hS.prod measurableSet_Ioi
  have hT : MeasurableSet T := Complex.measurableEquivRealProd.measurable hSA
  have hTsub : T ⊆ upperHalfPlaneSet := fun w hw ↦ by
    simp only [T, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod, mem_Ioi] at hw
    exact hA.trans_lt hw.2
  have hpre : UpperHalfPlane.coe ⁻¹' T = {z : ℍ | z.re ∈ S ∧ A < z.im} := by
    ext z
    simp [T, Complex.measurableEquivRealProd_apply]
  set Φ : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (w.im ^ 2)⁻¹ * φ (ofComplex w)
  have hΦ : AEMeasurable Φ (volume.restrict T) :=
    (by fun_prop : Measurable fun w : ℂ ↦ ENNReal.ofReal (w.im ^ 2)⁻¹).aemeasurable.mul
      ((aestronglyMeasurable_comp_ofComplex hφ.aestronglyMeasurable).aemeasurable.mono_measure
        (Measure.restrict_mono hTsub le_rfl))
  have hΦ' : AEMeasurable (fun p ↦ Φ (Complex.measurableEquivRealProd.symm p))
      (volume.restrict (S ×ˢ Ioi A)) := by
    rw [← (Complex.volume_preserving_equiv_real_prod.restrict_preimage hSA).aemeasurable_comp_iff
      Complex.measurableEquivRealProd.measurableEmbedding]
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hΦ
  calc ∫⁻ z in {z : ℍ | z.re ∈ S ∧ A < z.im}, φ z
      = ∫⁻ w in T, Φ w := by
        rw [← hpre]
        exact setLIntegral_preimage_coe hT hTsub φ
    _ = ∫⁻ p in S ×ˢ Ioi A, Φ (Complex.measurableEquivRealProd.symm p) := by
        simpa only [MeasurableEquiv.symm_apply_apply] using
          Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
            Complex.measurableEquivRealProd.measurableEmbedding
            (fun p ↦ Φ (Complex.measurableEquivRealProd.symm p)) (S ×ˢ Ioi A)
    _ = _ := by
        rw [Measure.volume_eq_prod] at hΦ' ⊢
        rw [setLIntegral_prod_symm (fun p ↦ Φ _) hΦ']
        refine lintegral_congr fun y ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x ↦ ?_
        simp [Φ, Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

/-- The pullback of the Lebesgue measure along `ℍ ↪ ℂ` is the invariant measure weighted by
`(Im τ)²`. -/
theorem comap_coe_volume_eq_withDensity :
    Measure.comap UpperHalfPlane.coe (volume : Measure ℂ) =
      (volume : Measure ℍ).withDensity fun τ ↦ ENNReal.ofReal (τ.im ^ 2) := by
  rw [volume_def, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  -- The densities `(Im τ)⁻²` and `(Im τ)²` cancel.
  refine withDensity_one.symm.trans (congrArg _ (funext fun τ ↦ ?_))
  simp [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg τ.im)),
    τ.im_pos.ne']

/-- **The Lebesgue measure on `ℍ` is quasi-invariant under `GL(2, ℝ)`**, with density
`ρ(g, τ) = (Im (g⁻¹ • τ) / Im τ)²`: pushing it forward by `g` weights it by this ratio. -/
theorem isQuasiInvariantWith_comap_coe_volume :
    (Measure.comap UpperHalfPlane.coe (volume : Measure ℂ)).IsQuasiInvariantWith
      fun (g : GL (Fin 2) ℝ) τ ↦ ENNReal.ofReal ((g⁻¹ • τ).im / τ.im) ^ 2 := by
  rw [comap_coe_volume_eq_withDensity]
  refine (isQuasiInvariantWith_withDensity (by fun_prop) (ae_of_all _ fun τ ↦ ?_)
    (ae_of_all _ fun τ ↦ ?_)).congr fun g ↦ ae_of_all _ fun τ ↦ ?_
  · simp [τ.im_pos.ne']
  · simp
  · dsimp only
    rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity),
      div_pow]

/-- **The Lebesgue measure on `ℍ` is quasi-invariant under `SL(2, ℝ)`**: for
`g = [[a, b], [c, d]]` the translate by `g` has density `ρ(g, τ) = |a - c τ|⁻⁴`. -/
theorem isQuasiInvariantWith_comap_coe_volume_specialLinearGroup :
    (Measure.comap UpperHalfPlane.coe (volume : Measure ℂ)).IsQuasiInvariantWith
      fun (g : SL(2, ℝ)) τ ↦ (‖(g 0 0 : ℂ) - g 1 0 * τ‖ₑ ^ 4)⁻¹ := by
  refine isQuasiInvariantWith_iff.2 fun g ↦ ?_
  -- `SL(2, ℝ)` acts through `mapGL`; the density for `GL(2, ℝ)` is then computed with
  -- `g⁻¹ = [[d, -b], [-c, a]]`, so that `denom g⁻¹ τ = a - c τ`.
  have hg : (fun τ : ℍ ↦ g • τ) = fun τ ↦ Matrix.SpecialLinearGroup.mapGL ℝ g • τ :=
    funext fun τ ↦ MulAction.compHom_smul_def _ g τ
  rw [hg, isQuasiInvariantWith_comap_coe_volume.map_smul]
  congr 1
  ext τ
  rw [← map_inv, im_smul_eq_div_normSq]
  have hd : denom (Matrix.SpecialLinearGroup.mapGL ℝ g⁻¹) τ = (g 0 0 : ℂ) - g 1 0 * τ := by
    simp [denom, Matrix.inv_def, Matrix.adjugate_fin_two]
    ring
  have h0 : (g 0 0 : ℂ) - g 1 0 * τ ≠ 0 := hd ▸ denom_ne_zero _ τ
  simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.det_coe, abs_one, one_mul]
  -- the density is `(Im τ / |w|² / Im τ)² = (|w|²)⁻²`; `‖w‖ₑ ^ 4` is `ENNReal.ofReal |w|²` squared
  rw [hd, div_div_cancel_left₀ τ.im_pos.ne', ENNReal.ofReal_inv_of_pos (Complex.normSq_pos.2 h0),
    Complex.eNorm_pow_four_eq_ofReal_normSq_sq, ENNReal.inv_pow]

end UpperHalfPlane
