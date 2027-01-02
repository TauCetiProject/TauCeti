/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.PrincipalValue
import TauCeti.Analysis.Convolution.Commutator
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Measurability, `Lᵖ` membership, and Fourier coefficients of conjugate truncations

For a function `f` on the circle `ℝ / ℤ` (`AddCircle 1`) with values in a real normed space, the
truncation `TauCeti.circleConjugateTruncated f ε` integrates `cot (π t) • f (x - t)` over
`ε < |t| ≤ 1/2`. This file records the properties of a single fixed truncation before taking the
limit `ε → 0⁺`:

* `TauCeti.setOf_lt_abs_and_abs_le_ae_eq_setOf_lt_abs_and_abs_lt`: the half-open truncation
  domain `ε < |t| ≤ 1/2` agrees almost everywhere with the open annulus `ε < |t| < 1/2`.
* `TauCeti.aestronglyMeasurable_circleConjugateTruncated`: every truncation is almost everywhere
  strongly measurable, with no measurability or integrability hypothesis on `f`.
* `MeasureTheory.Integrable.norm_circleConjugateTruncated_le`: for integrable `f` and `ε > 0`, the
  truncation is uniformly bounded by `(2ε)⁻¹ ∫ ‖f‖`.
* `MeasureTheory.Integrable.memLp_circleConjugateTruncated`: for integrable `f` and `ε > 0`, the
  truncation belongs to `Lᵖ` for every `0 ≤ p ≤ ∞`.
* `MeasureTheory.Integrable.fourierCoeff_circleConjugateTruncated`: for an integrable function `f`
  taking values in a complex normed space and `ε > 0`, the `m`-th Fourier coefficient of the
  truncation is the truncation of the character `e_m` at `0` times the `m`-th Fourier coefficient
  of `f`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §4.1.
* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, §6.2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

/-- The half-open truncation domain `{t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}` of
`TauCeti.circleConjugateTruncated` agrees almost everywhere with the open annulus
`{t : ℝ | ε < |t| ∧ |t| < 1 / 2}`. -/
theorem setOf_lt_abs_and_abs_le_ae_eq_setOf_lt_abs_and_abs_lt {ε : ℝ} :
    {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} =ᵐ[volume] {t : ℝ | ε < |t| ∧ |t| < 1 / 2} := by
  filter_upwards
    [volume.addHaar_setOf_le_norm_sub_le_ae_eq_setOf_lt_norm_sub_lt (0 : ℝ) ε (1 / 2)] with t ht
  simp only [sub_zero, Real.norm_eq_abs] at ht ⊢
  exact ⟨fun h ↦ ht.1 ⟨h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.le⟩⟩

private theorem aestronglyMeasurable_restrict_of_integrableOn_cot_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E} {ε : ℝ}
    (x : AddCircle (1 : ℝ))
    (hx : IntegrableOn (fun t : ℝ ↦ Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))))
      {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}) :
    AEStronglyMeasurable f
      (AddCircle.haarAddCircle.restrict
        ((fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' {t : ℝ | ε < |t| ∧ |t| < 1 / 2})) := by
  set s₀ : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < 1 / 2}
  set V : Set (AddCircle (1 : ℝ)) := (fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' s₀
  have hs₀_sub : s₀ ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun _ ht ↦ abs_lt.1 ht.2
  have hcot_meas : Measurable fun t : ℝ ↦ Real.cot (π * t) := by fun_prop
  have hf_t : AEStronglyMeasurable (fun t : ℝ ↦ f (x - (t : AddCircle (1 : ℝ))))
      (volume.restrict s₀) :=
    (hcot_meas.inv.aestronglyMeasurable.smul
      (hx.mono_set fun _ (ht : _ ∈ s₀) ↦ ⟨ht.1, ht.2.le⟩).aestronglyMeasurable).congr
      ((ae_restrict_of_ae (Real.ae_cot_mul_ne_zero Real.pi_ne_zero)).mono
        fun t ht ↦ inv_smul_smul₀ ht _)
  let ψ : AddCircle (1 : ℝ) → ℝ := fun y ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x - y) : ℝ)
  have hψ_mp : MeasurePreserving ψ AddCircle.haarAddCircle
      (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
    (UnitAddCircle.measurePreserving_coe_equivIco_Ioo (by norm_num)).comp
      (Measure.measurePreserving_sub_left _ x)
  have hmaps : MapsTo ψ V s₀ := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
      ⟨(hs₀_sub ht).1.le, by linarith [(hs₀_sub ht).2]⟩
    simpa [ψ, AddCircle.equivIco_coe_of_mem hmem] using ht
  have hψ_qmp : QuasiMeasurePreserving ψ (AddCircle.haarAddCircle.restrict V)
      (volume.restrict s₀) := by
    simpa only [Measure.restrict_restrict_of_subset hs₀_sub] using
      hψ_mp.quasiMeasurePreserving.restrict hmaps
  exact (hf_t.comp_quasiMeasurePreserving hψ_qmp).congr
    (.of_forall fun y ↦ by simp [ψ, AddCircle.coe_equivIco])

/-- Every truncation `TauCeti.circleConjugateTruncated f ε` is almost everywhere strongly
measurable, with no measurability or integrability hypothesis on `f`. -/
theorem aestronglyMeasurable_circleConjugateTruncated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (1 : ℝ) → E) (ε : ℝ) :
    AEStronglyMeasurable (circleConjugateTruncated f ε) AddCircle.haarAddCircle := by
  by_cases hε₂ : ε < 1 / 2
  swap
  · suffices circleConjugateTruncated f ε = 0 by rw [this]; exact aestronglyMeasurable_const
    ext x
    have hempty : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun ht ↦ (not_lt.1 hε₂).trans_lt ht
    rw [circleConjugateTruncated_def, hempty, setIntegral_empty, Pi.zero_apply]
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  set s₀ : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < 1 / 2}
  have hs₀ : IsOpen s₀ :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  let U : Set (AddCircle (1 : ℝ)) :=
    {x | IntegrableOn (fun t : ℝ ↦ Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) s}
  let V x := (fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' s₀
  set W : Set (AddCircle (1 : ℝ)) := ⋃ x ∈ U, V x
  have hW : IsOpen W := isOpen_biUnion fun x _ ↦ hs₀.image_sub_coe x
  have hg : AEStronglyMeasurable (W.indicator f) AddCircle.haarAddCircle := by
    rw [aestronglyMeasurable_indicator_iff hW.measurableSet]
    obtain ⟨T, hTc, hTW⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ V x)
      fun x ↦ hs₀.image_sub_coe x.val
    have := hTc.to_subtype
    rw [show W = ⋃ x : T, V x.val.val by
      rw [← show ⋃ x : U, V x = W by simp [W], ← hTW, biUnion_eq_iUnion],
      aestronglyMeasurable_iUnion_iff]
    exact fun x ↦ aestronglyMeasurable_restrict_of_integrableOn_cot_smul x.val.val x.val.property
  have heq : circleConjugateTruncated f ε = {x | V x ⊆ W}.indicator fun x ↦
      ∫ t in s, Real.cot (π * t) • W.indicator f (x - (t : AddCircle (1 : ℝ))) := by
    ext x; by_cases hx : V x ⊆ W
    · rw [indicator_of_mem hx, circleConjugateTruncated_def]
      refine integral_congr_ae ?_
      have hs_meas : MeasurableSet s := measurableSet_Ioc.preimage continuous_abs.measurable
      have hss₀ : ∀ᵐ t : ℝ ∂volume.restrict s, t ∈ s₀ := by
        rw [ae_iff, Measure.restrict_apply' hs_meas, inter_comm]
        exact (ae_eq_set.1 setOf_lt_abs_and_abs_le_ae_eq_setOf_lt_abs_and_abs_lt).1
      exact hss₀.mono fun t ht ↦ by dsimp only; rw [indicator_of_mem (hx ⟨t, ht, rfl⟩)]
    · rw [indicator_of_notMem hx, circleConjugateTruncated_def]
      exact integral_undef fun hU ↦ hx (subset_biUnion_of_mem hU)
  rw [heq]
  exact ((by fun_prop : Measurable fun t : ℝ ↦ Real.cot (π * t)).aestronglyMeasurable
    |>.integral_smul_comp_sub_comp (ν := volume.restrict s)
      AddCircle.measurable_mk'.aemeasurable hg).indicator
    (hs₀.isClosed_setOf_image_sub_coe_subset W).measurableSet

/-- For `f ∈ L¹(AddCircle 1; E)` and `ε > 0`, the truncation
`TauCeti.circleConjugateTruncated f ε` is uniformly bounded by `(2 * ε)⁻¹ * ∫ ‖f‖`. -/
theorem _root_.MeasureTheory.Integrable.norm_circleConjugateTruncated_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    (hf : Integrable f AddCircle.haarAddCircle) {ε : ℝ} (hε : 0 < ε)
    (x : AddCircle (1 : ℝ)) :
    ‖circleConjugateTruncated f ε x‖ ≤ (2 * ε)⁻¹ * ∫ y, ‖f y‖ ∂AddCircle.haarAddCircle := by
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  have hs_meas : MeasurableSet s := measurableSet_Ioc.preimage continuous_abs.measurable
  have hsub : s ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) := fun _ ht ↦ abs_le.1 ht.2
  have hfIcc : IntegrableOn (fun t : ℝ ↦ ‖f (x - (t : AddCircle (1 : ℝ)))‖)
      (Icc (-(1 / 2)) (1 / 2)) :=
    (hf.integrableOn_comp_sub_coe_Icc x (a := -(1 / 2)) (b := 1 / 2) (by norm_num)).norm
  have hnorm_eq : ∫ t in Icc (-(1 / 2) : ℝ) (1 / 2), ‖f (x - (t : AddCircle (1 : ℝ)))‖ =
      ∫ y, ‖f y‖ ∂AddCircle.haarAddCircle := by
    rw [integral_Icc_eq_integral_Ioc]
    have h := AddCircle.integral_preimage 1 (-(1 / 2)) fun y ↦ ‖f (x - y)‖
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, UnitAddCircle.volume_eq_haarAddCircle,
      integral_sub_left_eq_self (fun y ↦ ‖f y‖) AddCircle.haarAddCircle x] at h
    exact h
  calc ‖circleConjugateTruncated f ε x‖
      ≤ ∫ t in s, ‖Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))‖ := by
        rw [circleConjugateTruncated_def]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in s, (2 * ε)⁻¹ * ‖f (x - (t : AddCircle (1 : ℝ)))‖ := by
        refine setIntegral_mono_on (integrableOn_cot_smul_comp_sub hf x hε).norm
          ((hfIcc.mono_set hsub).const_mul (2 * ε)⁻¹) hs_meas fun t ht ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((Real.abs_cot_pi_mul_le ht.2).trans (by gcongr; exact ht.1.le)) (norm_nonneg _)
    _ = (2 * ε)⁻¹ * ∫ t in s, ‖f (x - (t : AddCircle (1 : ℝ)))‖ := integral_const_mul _ _
    _ ≤ (2 * ε)⁻¹ * ∫ t in Icc (-(1 / 2) : ℝ) (1 / 2), ‖f (x - (t : AddCircle (1 : ℝ)))‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hfIcc (.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsub))
          (by positivity)
    _ = (2 * ε)⁻¹ * ∫ y, ‖f y‖ ∂AddCircle.haarAddCircle := by rw [hnorm_eq]

/-- For `f ∈ L¹(AddCircle 1; E)` and `ε > 0`, the truncation
`TauCeti.circleConjugateTruncated f ε` lies in `Lᵖ` for every `0 ≤ p ≤ ∞`, by the uniform
bound `MeasureTheory.Integrable.norm_circleConjugateTruncated_le`. -/
theorem _root_.MeasureTheory.Integrable.memLp_circleConjugateTruncated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    (hf : Integrable f AddCircle.haarAddCircle) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} :
    MemLp (circleConjugateTruncated f ε) p AddCircle.haarAddCircle :=
  MemLp.of_bound (aestronglyMeasurable_circleConjugateTruncated f ε)
    ((2 * ε)⁻¹ * ∫ y, ‖f y‖ ∂AddCircle.haarAddCircle)
    (.of_forall (hf.norm_circleConjugateTruncated_le hε))

private theorem integrable_fourier_smul_circleTrunc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle)
    {ε : ℝ} (hε : 0 < ε) (m : ℤ) :
    Integrable
      (Function.uncurry fun (x : AddCircle (1 : ℝ)) (t : ℝ) ↦
        AddCircle.fourier (-m) x • (Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))))
      (AddCircle.haarAddCircle.prod (volume.restrict {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2})) := by
  have hcot : Integrable (fun t : ℝ ↦ Real.cot (π * t))
      (volume.restrict {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}) := by
    simpa [IntegrableOn, one_div] using
      integrableOn_cot_smul_comp_sub (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) 0 hε
  have hbase := hcot.smul_comp_sub_comp AddCircle.measurable_mk'.aemeasurable hf
  exact hbase.bdd_smul 1
    ((AddCircle.fourier (T := 1) (-m)).continuous.comp continuous_fst).aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [AddCircle.fourier_apply])

/-- For an integrable function `f` on `AddCircle 1` taking values in a complex normed space and
`ε > 0`, the `m`-th Fourier coefficient of the truncated conjugate function is the truncation of
the character `e_m` at `0` times the `m`-th Fourier coefficient of `f`. -/
theorem _root_.MeasureTheory.Integrable.fourierCoeff_circleConjugateTruncated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : AddCircle (1 : ℝ) → E}
    (hf : Integrable f AddCircle.haarAddCircle) {ε : ℝ} (hε : 0 < ε) (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugateTruncated f ε) m =
      circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
        AddCircle.fourierCoeff f m := by
  by_cases hE : CompleteSpace E
  swap
  · simp [AddCircle.fourierCoeff, circleConjugateTruncated_def,
      integral_of_not_completeSpace hE]
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  calc AddCircle.fourierCoeff (circleConjugateTruncated f ε) m
      = ∫ x, ∫ t in s, AddCircle.fourier (-m) x •
          (Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) ∂volume
          ∂AddCircle.haarAddCircle := by
        rw [AddCircle.fourierCoeff]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [circleConjugateTruncated_def, ← integral_smul])
    _ = ∫ t in s, ∫ x, AddCircle.fourier (-m) x •
          (Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_integral_swap (integrable_fourier_smul_circleTrunc hf hε m)
    _ = ∫ t in s, (Real.cot (π * t) • AddCircle.fourier (T := 1) m (0 - (t : AddCircle (1 : ℝ)))) •
          AddCircle.fourierCoeff f m := by
        refine setIntegral_congr_fun (measurableSet_Ioc.preimage continuous_abs.measurable)
          fun t _ ↦ ?_
        simp_rw [smul_comm (AddCircle.fourier (T := 1) (-m) _) (Real.cot (π * t)), integral_smul,
          sub_eq_add_neg]
        have h := TauCeti.fourierCoeff_comp_add_right f (-(t : AddCircle (1 : ℝ))) m
        nth_rw 1 [AddCircle.fourierCoeff] at h
        rw [h, zero_add, ← smul_assoc]
    _ = circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
          AddCircle.fourierCoeff f m := by
        rw [integral_smul_const, circleConjugateTruncated_def]

end TauCeti
