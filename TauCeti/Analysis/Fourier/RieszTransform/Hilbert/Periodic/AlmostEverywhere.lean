/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.PrincipalValue
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
import TauCeti.Analysis.Convolution.Commutator
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Annular.Limits
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.AlmostEverywhere
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.L1
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Complexification
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.MeasureTheory.Function.Lp.Integral.BoundedSmul
import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Almost everywhere existence, `Lᵖ` convergence, and multiplier of the conjugate function

For a function `f` on the circle `ℝ / ℤ` (`AddCircle 1`) with values in a Banach space with finite
randomized UMD constants at `p ≥ 1`, in particular in a real or complex Hilbert space at
`1 < p < ∞`, the principal value `TauCeti.circleConjugate f` exists almost everywhere, lies in
`Lᵖ`, and is the `Lᵖ` limit of the truncations `TauCeti.circleConjugateTruncated f ε` as `ε → 0⁺`.
On `Lᵖ` for `1 < p ≤ ∞`, the conjugate function acts on Fourier coefficients by the multiplier
`-i sign m`, and iterating it yields inversion: `(f~)~ = -f + ∫ f` almost everywhere (with
`∫ f = c₀(f)` over `ℂ` by `TauCeti.fourierCoeff_zero_eq_integral`).

The proof compares the circle kernel `cot (π t)` with the line kernel `(π t)⁻¹` on `|t| ≤ 1/2`.
Their difference is bounded (`Real.abs_cot_sub_inv_le`), so on `(-1/2, 1/2)` the circle truncations
of `f` differ from the line truncations of the localization `1_{(-1,1)} f` by an absolutely
convergent integral and a far-field tail over `|t| ≥ 1/2`. Almost everywhere existence and `Lᵖ`
convergence then follow from the corresponding results on the line
(`TauCeti.ae_hasHilbertTransformAt_of_randomBound` and
`TauCeti.tendsto_eLpNorm_integral_hilbertKernel_sub_hilbertTransform_of_randomBound`). Fubini's
theorem identifies the Fourier coefficients of each truncation, and passing to the limit using
`L¹` convergence and `TauCeti.hasCircleConjugateAt_fourier` yields the multiplier and inversion.

## Main results

* `TauCeti.aestronglyMeasurable_circleConjugateTruncated`,
  `TauCeti.memLp_circleConjugateTruncated`: a.e. strong measurability and `Lᵖ` membership of
  the truncations (`1 ≤ p ≤ ∞`).
* `TauCeti.fourierCoeff_circleConjugateTruncated`: the `m`-th Fourier coefficient of a truncation
  is the truncation of `e_m` at `0` times `c_m(f)`.
* `TauCeti.ae_hasCircleConjugateAt_of_randomBound`,
  `TauCeti.memLp_circleConjugate_of_randomBound`,
  `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound`,
  `TauCeti.circleConjugate_circleConjugate_ae_eq_of_randomBound`: almost everywhere existence,
  `Lᵖ` membership, `Lᵖ` convergence of truncations, and inversion for real UMD spaces.
* `TauCeti.fourierCoeff_circleConjugate_of_randomBound`: the Fourier multiplier for complex UMD
  spaces.
* `TauCeti.ae_hasCircleConjugateAt_of_memLp`,
  `TauCeti.memLp_circleConjugate`,
  `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub`,
  `TauCeti.fourierCoeff_circleConjugate`,
  `TauCeti.circleConjugate_circleConjugate_ae_eq`: the Hilbert-space specializations (inversion
  holds for real or complex Hilbert spaces).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer GTM 249, 2014, §4.1 (Theorem 4.1.7,
  Exercises 4.1.2 and 4.1.5).
* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (6.81)–(6.82),
  pp. 302–303.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace TauCeti

/-! ### Measure-theoretic and kernel helpers -/

private theorem measurePreserving_mk_Ioo :
    MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) (-(1 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, UnitAddCircle.volume_eq_haarAddCircle] at h
  refine ⟨h.measurable, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h.map_eq

private theorem measurePreserving_coe_equivIco_Ioo :
    MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) θ : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) := by
  refine ⟨AddCircle.measurable_coe_equivIco (-(1 / 2)), ?_⟩
  have h := AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) (-(1 / 2))
  rw [UnitAddCircle.volume_eq_haarAddCircle] at h
  refine h.trans ?_
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]

private theorem memLp_indicator_Ioo_comp_coe {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp ((Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) p volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine MemLp.comp_of_map ?_ AddCircle.measurable_mk'.aemeasurable
  have hmap := UnitAddCircle.map_coe_restrict_Ioc (-1) 2
  norm_num at hmap
  rw [hmap]
  exact hf.smul_measure_nnreal

private theorem measurable_cot_pi_mul : Measurable fun t : ℝ ↦ Real.cot (π * t) :=
  Real.measurable_cot.comp (measurable_const.mul measurable_id)

private theorem measurable_cot_pi_mul_sub_inv :
    Measurable fun t : ℝ ↦ Real.cot (π * t) - (π * t)⁻¹ :=
  measurable_cot_pi_mul.sub (measurable_const.mul measurable_id).inv

private theorem abs_cot_pi_mul_sub_inv_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.cot (π * t) - (π * t)⁻¹| ≤ π / 4 := by
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  refine (Real.abs_cot_sub_inv_le (by rw [habs]; nlinarith [Real.pi_pos])).trans ?_
  rw [habs]
  nlinarith [Real.pi_pos]

private theorem isOpen_sub_coe_image {s₀ : Set ℝ} (hs₀ : IsOpen s₀) (x : AddCircle (1 : ℝ)) :
    IsOpen ((fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' s₀) := by
  simpa only [image_image, Function.comp_def, Homeomorph.subLeft_apply] using
    (Homeomorph.subLeft x).isOpenMap _ (QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ hs₀)

private theorem ae_eq_circleTrunc_open (ε : ℝ) :
    {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} =ᵐ[volume] {t : ℝ | ε < |t| ∧ |t| < 1 / 2} := by
  have h1 : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = {t : ℝ | ε < |t|} ∩ Icc (-(1 / 2)) (1 / 2) := by
    ext t; simp [abs_le]
  have h2 : {t : ℝ | ε < |t| ∧ |t| < 1 / 2} = {t : ℝ | ε < |t|} ∩ Ioo (-(1 / 2)) (1 / 2) := by
    ext t; simp [abs_lt]
  rw [h1, h2]
  exact ae_eq_set_inter .rfl Ioo_ae_eq_Icc.symm

private theorem cot_pi_mul_ne_zero_ae {s₀ : Set ℝ} (hs₀ : s₀ ⊆ Ioo (-(1 / 2)) (1 / 2)) :
    ∀ᵐ t : ℝ ∂volume.restrict s₀, Real.cot (π * t) ≠ 0 := by
  have hm : MeasurableSet (Ioo (-(1 / 2) : ℝ) (1 / 2)) := measurableSet_Ioo
  refine ae_restrict_of_ae_restrict_of_subset hs₀ ?_
  filter_upwards [ae_restrict_mem hm,
    ae_restrict_of_ae ((countable_singleton (0 : ℝ)).ae_notMem volume)] with t ht ht0
  have hlt : |π * t| < π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, abs_lt.2 ht]
  have hcos : 0 < Real.cos (π * t) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hlt)
  have hsin : Real.sin (π * t) ≠ 0 := by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(π * t) by nlinarith [Real.pi_pos])
        (by linarith [(abs_lt.1 hlt).1, Real.pi_pos])
      rw [Real.sin_neg] at this; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos)
        (by linarith [(abs_lt.1 hlt).2, Real.pi_pos])).ne'
  rw [Real.cot_eq_cos_div_sin]; exact div_ne_zero hcos.ne' hsin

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
  have hs₀_open : IsOpen s₀ :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  have hs₀_sub : s₀ ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun _ ht ↦ abs_lt.1 ht.2
  have hf_t : AEStronglyMeasurable (fun t : ℝ ↦ f (x - (t : AddCircle (1 : ℝ))))
      (volume.restrict s₀) :=
    (measurable_cot_pi_mul.inv.aestronglyMeasurable.smul
      (hx.mono_set fun _ (ht : _ ∈ s₀) ↦ ⟨ht.1, ht.2.le⟩).aestronglyMeasurable).congr
      ((cot_pi_mul_ne_zero_ae hs₀_sub).mono fun t ht ↦ inv_smul_smul₀ ht _)
  let ψ : AddCircle (1 : ℝ) → ℝ := fun y ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) (x - y) : ℝ)
  have hψ_mp : MeasurePreserving ψ AddCircle.haarAddCircle
      (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
    measurePreserving_coe_equivIco_Ioo.comp (Measure.measurePreserving_sub_left _ x)
  have hψ_ac : (AddCircle.haarAddCircle.restrict V).map ψ ≪ volume.restrict s₀ := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [Measure.map_apply hψ_mp.measurable hA, Measure.restrict_apply (hψ_mp.measurable hA)]
    have hsub : ψ ⁻¹' A ∩ V ⊆ ψ ⁻¹' (s₀ ∩ A) := by
      rintro y ⟨hyA, t, ht, rfl⟩
      have hmem : t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
        ⟨(hs₀_sub ht).1.le, by linarith [(hs₀_sub ht).2]⟩
      exact ⟨by simpa [ψ, AddCircle.equivIco_coe_of_mem hmem] using ht, hyA⟩
    refine measure_mono_null hsub ?_
    rw [hψ_mp.measure_preimage (hs₀_open.measurableSet.inter hA).nullMeasurableSet,
      Measure.restrict_apply (hs₀_open.measurableSet.inter hA),
      inter_eq_left.2 (inter_subset_left.trans hs₀_sub), inter_comm]
    exact Measure.restrict_apply hA ▸ hA0
  exact (hf_t.comp_quasiMeasurePreserving ⟨hψ_mp.measurable.aemeasurable, hψ_ac⟩)
    |>.congr (.of_forall fun y ↦ by simp [ψ, AddCircle.coe_equivIco])

private theorem isClosed_setOf_sub_coe_image_subset {s₀ : Set ℝ} (hs₀ : IsOpen s₀)
    (W : Set (AddCircle (1 : ℝ))) :
    IsClosed {x : AddCircle (1 : ℝ) | (fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' s₀ ⊆ W} := by
  rw [← isOpen_compl_iff]
  have hcompl :
      {x : AddCircle (1 : ℝ) | (fun t : ℝ ↦ x - (t : AddCircle (1 : ℝ))) '' s₀ ⊆ W}ᶜ =
        ⋃ w ∈ Wᶜ, (fun t : ℝ ↦ w - (t : AddCircle (1 : ℝ))) '' (Neg.neg ⁻¹' s₀) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_subset, mem_iUnion, mem_image, mem_preimage]
    exact ⟨fun ⟨w, ⟨t, ht, hwt⟩, hw⟩ ↦ ⟨w, hw, -t, by simpa using ht, by simp [← hwt]⟩,
      fun ⟨w, hw, t, ht, hwt⟩ ↦ ⟨w, ⟨-t, ht, by simp [← hwt]⟩, hw⟩⟩
  rw [hcompl]
  exact isOpen_biUnion fun w _ ↦ isOpen_sub_coe_image (hs₀.preimage continuous_neg) w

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
  have hW : IsOpen W := isOpen_biUnion fun x _ ↦ isOpen_sub_coe_image hs₀ x
  have hg : AEStronglyMeasurable (W.indicator f) AddCircle.haarAddCircle := by
    rw [aestronglyMeasurable_indicator_iff hW.measurableSet]
    obtain ⟨T, hTc, hTW⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ V x)
      fun x ↦ isOpen_sub_coe_image hs₀ x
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
      have hss₀ : ∀ᵐ t : ℝ ∂volume.restrict s, t ∈ s₀ := by
        rw [ae_iff, Measure.restrict_apply' (measurableSet_setOf_lt_abs_and_abs_le ε), inter_comm]
        exact (ae_eq_set.1 (ae_eq_circleTrunc_open ε)).1
      exact hss₀.mono fun t ht ↦ by dsimp only; rw [indicator_of_mem (hx ⟨t, ht, rfl⟩)]
    · rw [indicator_of_notMem hx, circleConjugateTruncated_def]
      exact integral_undef fun hU ↦ hx (subset_biUnion_of_mem hU)
  rw [heq]
  exact (MeasureTheory.aestronglyMeasurable_integral_smul_comp_sub_comp (ν := volume.restrict s)
    measurable_cot_pi_mul.aestronglyMeasurable AddCircle.measurable_mk'.aemeasurable hg).indicator
    (isClosed_setOf_sub_coe_image_subset hs₀ W).measurableSet

/-- For `f ∈ Lᵖ(AddCircle 1; E)` with `1 ≤ p ≤ ∞` and `ε > 0`, the truncation
`TauCeti.circleConjugateTruncated f ε` lies in `Lᵖ`. -/
theorem memLp_circleConjugateTruncated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp (circleConjugateTruncated f ε) p AddCircle.haarAddCircle := by
  have heq : circleConjugateTruncated f ε =
      fun x ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))) :=
    funext (circleConjugateTruncated_def f ε)
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  have hfin_s : volume s < ∞ :=
    (measure_mono (s := s) (t := Icc (-(1 / 2) : ℝ) (1 / 2)) fun _ ht ↦ abs_le.1 ht.2).trans_lt
      (by simp [Real.volume_Icc])
  have hlint : ∫⁻ t in s, ‖Real.cot (π * t)‖ₑ ≤ ENNReal.ofReal (2 * ε)⁻¹ * volume s :=
    (setLIntegral_mono_ae (by fun_prop) (.of_forall fun t ht ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((Real.abs_cot_pi_mul_le ht.2).trans (by gcongr; exact ht.1.le)))).trans_eq
      (setLIntegral_const s _)
  refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 ?_
  rw [heq]
  exact (MeasureTheory.eLpNorm_integral_smul_comp_sub_comp_le (ν := volume.restrict s)
    measurable_cot_pi_mul.aestronglyMeasurable AddCircle.measurable_mk'.aemeasurable
    hf.aestronglyMeasurable hp).trans_lt
    (ENNReal.mul_lt_top (hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_s))
      hf.eLpNorm_lt_top)

private theorem integrableOn_cot_sub_inv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (Real.cot (π * t) - (π * t)⁻¹) •
      f (x - (t : AddCircle (1 : ℝ)))) (Icc (-(1 / 2)) (1 / 2)) := by
  have h := hf.integrableOn_comp_sub_coe_Icc x (-(1 / 2))
  norm_num at h
  exact h.bdd_smul (π / 4) measurable_cot_pi_mul_sub_inv.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_cot_pi_mul_sub_inv_le (abs_le.2 ht))

private theorem Icc_sdiff_closedBall_eq_circleTrunc (ε : ℝ) :
    Icc (-(1 / 2) : ℝ) (1 / 2) \ Metric.closedBall 0 ε = {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} := by
  ext t
  simp only [Set.mem_sdiff, mem_Icc, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    not_le, mem_ofPred_eq]
  rw [← abs_le, and_comm]

private theorem setIntegral_inv_pi_mul_circleTrunc_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    {x ε : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    let g : ℝ → E := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        (π * t)⁻¹ • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) =
      ∫ t in {t : ℝ | ε < |t| ∧ |t| < 1 / 2}, (π * t)⁻¹ • g (x - t) := by
  intro g
  rw [setIntegral_congr_set (ae_eq_circleTrunc_open ε)]
  refine setIntegral_congr_fun
    ((measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)) fun t ht ↦ ?_
  have htx := abs_lt.1 ht.2
  have hmem : x - t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, htx.2], by linarith [hx.2, htx.1]⟩
  simp [g, indicator_of_mem hmem]

private theorem circleConjugateTruncated_eq_hilbertTruncated_add_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    (hf : Integrable f AddCircle.haarAddCircle) {x ε : ℝ}
    (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2) :
    let g : ℝ → E := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) =
      hilbertTruncated g ε x +
        (∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
          (Real.cot (π * t) - (π * t)⁻¹) • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) -
        ∫ t in {t : ℝ | 1 / 2 ≤ |t|}, (π * t)⁻¹ • g (x - t) := by
  intro g
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  set s₀ : Set ℝ := {t : ℝ | ε < |t| ∧ |t| < 1 / 2}
  set far : Set ℝ := {t : ℝ | 1 / 2 ≤ |t|}
  have hinv_s : IntegrableOn (fun t : ℝ ↦ (π * t)⁻¹ •
      f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) s := by
    have h := hf.integrableOn_comp_sub_coe_Icc (x : AddCircle (1 : ℝ)) (-(1 / 2))
    norm_num at h
    exact (integrableOn_hilbertKernel_smul (b := 1 / 2) hε₀
      (h.mono_set fun _ ht ↦ abs_le.1 ht.2)).mono_set fun _ (ht : _ ∈ s) ↦ ⟨ht.1.le, ht.2⟩
  have hdiff_s := (integrableOn_cot_sub_inv_Icc hf (x : AddCircle (1 : ℝ))).mono_set
    fun t (ht : t ∈ s) ↦ abs_le.1 ht.2
  have hg_int : IntegrableOn (fun t : ℝ ↦ (π * t)⁻¹ • g (x - t)) {t : ℝ | ε < |t|} :=
    integrableOn_inv_sub_smul_iff_integrableOn_hilbertKernel.1
      (integrableOn_inv_sub_smul_of_memLp le_rfl ENNReal.one_ne_top
        (memLp_indicator_Ioo_comp_coe (memLp_one_iff_integrable.2 hf)) x hε₀)
  have hH : hilbertTruncated g ε x =
      (∫ t in s₀, (π * t)⁻¹ • g (x - t)) + ∫ t in far, (π * t)⁻¹ • g (x - t) :=
    hilbertTruncated_eq_integral_hilbertKernel_add hε₂.le hg_int
  have hadd : circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) =
      (∫ t in s, (π * t)⁻¹ • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) +
        ∫ t in s, (Real.cot (π * t) - (π * t)⁻¹) •
          f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
    rw [circleConjugateTruncated_def, ← integral_add hinv_s hdiff_s]
    exact setIntegral_congr_fun (measurableSet_setOf_lt_abs_and_abs_le ε) fun t _ ↦ by
      rw [← add_smul, add_sub_cancel]
  rw [hadd, setIntegral_inv_pi_mul_circleTrunc_eq hx, hH]
  abel

private theorem hilbertTruncated_indicator_Ioo_eq_annular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E} {x ε R : ℝ}
    (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hR : 2 ≤ R) :
    let g : ℝ → E := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    hilbertTruncated g ε x =
      ∫ t in {t : ℝ | ε < |t| ∧ |t| < R}, (π * t)⁻¹ • g (x - t) := by
  intro g
  rw [hilbertTruncated_eq_integral_hilbertKernel]
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet
    (fun t (ht : t ∈ {t : ℝ | ε < |t| ∧ |t| < R}) ↦ ht.1) (.of_forall fun t ht ↦ ?_)
  have hRt : R ≤ |t| := not_lt.1 fun hlt ↦ ht.2 ⟨ht.1, hlt⟩
  have hxt : x - t ∉ Ioo (-1 : ℝ) 1 := by
    intro hmem
    have h1 : |x - t| < 1 := abs_lt.2 hmem
    have h2 : |t| ≤ |x - t| + |x| := by
      have := norm_add_le (t - x) x
      simpa [Real.norm_eq_abs, abs_sub_comm] using this
    have h3 : |x| < 1 / 2 := abs_lt.2 hx
    linarith
  simp [g, indicator_of_notMem hxt]

/-! ### Fourier coefficients of the truncations -/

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

/-- The `m`-th Fourier coefficient of the truncated conjugate function is the truncation of the
character `e_m` at `0` times the `m`-th Fourier coefficient of `f`. -/
theorem fourierCoeff_circleConjugateTruncated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle) {ε : ℝ}
    (hε : 0 < ε) (m : ℤ) :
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
        refine setIntegral_congr_fun (measurableSet_setOf_lt_abs_and_abs_le ε) fun t _ ↦ ?_
        simp_rw [smul_comm (AddCircle.fourier (T := 1) (-m) _) (Real.cot (π * t)), integral_smul,
          sub_eq_add_neg]
        have h := TauCeti.fourierCoeff_comp_add_right f (-(t : AddCircle (1 : ℝ))) m
        nth_rw 1 [AddCircle.fourierCoeff] at h
        rw [h, zero_add, ← smul_assoc]
    _ = circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
          AddCircle.fourierCoeff f m := by
        rw [integral_smul_const, circleConjugateTruncated_def]

private theorem tendsto_cot_sub_inv_Icc_bound {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hvol : Tendsto (fun ε : ℝ ↦ volume (Icc (-ε) ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_measure_Icc_nhdsWithin_right' (volume : Measure ℝ) 0
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul hvol
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne))

/-! ### Values in a UMD space -/

section UMD

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {f : AddCircle (1 : ℝ) → X}
  (hp : 1 ≤ p) (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
  (hf : MemLp f p AddCircle.haarAddCircle)

include hp hA hB hf

private theorem ae_hasCircleConjugateAt_Ioo_of_randomBound :
    let g : ℝ → X := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    let K : ℝ → ℝ := fun t ↦ Real.cot (π * t) - (π * t)⁻¹
    let L : ℝ → X := fun x ↦ hilbertTransform g x +
      (∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
        K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) -
      ∫ t in {t : ℝ | 1 / 2 ≤ |t|}, (π * t)⁻¹ • g (x - t)
    ∀ᵐ x : ℝ ∂volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2)),
      HasCircleConjugateAt f (L x) (x : AddCircle (1 : ℝ)) := by
  intro g K L
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  have hg : MemLp g p volume := memLp_indicator_Ioo_comp_coe hf
  have hH : ∀ᵐ x : ℝ ∂volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2)),
      HasHilbertTransformAt g (hilbertTransform g x) x :=
    ae_restrict_of_ae (ae_hasHilbertTransformAt_of_randomBound hp hA hB hg)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hH] with x hx hHx
  have hK_int := integrableOn_cot_sub_inv_Icc hf1 (x : AddCircle (1 : ℝ))
  have hK_lim : Tendsto (fun ε ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))
      (𝓝[>] 0) (𝓝 (∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
        K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))) := by
    refine (hK_int.tendsto_integral_sdiff_closedBall_nhdsGT (ξ := 0) (by simp)).congr fun ε ↦ ?_
    rw [Icc_sdiff_closedBall_eq_circleTrunc]
  refine hasCircleConjugateAt_iff.2
    ((((hasHilbertTransformAt_iff_tendsto.1 hHx).add hK_lim).sub tendsto_const_nhds).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact (circleConjugateTruncated_eq_hilbertTruncated_add_sub hf1 hx hε.1 hε.2).symm

private theorem ae_circleConjugateTruncated_sub_eq
    {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2) :
    let g : ℝ → X := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    let K : ℝ → ℝ := fun t ↦ Real.cot (π * t) - (π * t)⁻¹
    (fun x : ℝ ↦ circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) -
        circleConjugate f (x : AddCircle (1 : ℝ))) =ᵐ[volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))]
      fun x : ℝ ↦ (hilbertTruncated g ε x - hilbertTransform g x) -
        ∫ t in Icc (-ε) ε, K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
  intro g K
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_hasCircleConjugateAt_Ioo_of_randomBound hp hA hB hf] with x hx hLx
  have hK_int := integrableOn_cot_sub_inv_Icc hf1 (x : AddCircle (1 : ℝ))
  have hsdiff : ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) =
      (∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
          K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) -
        ∫ t in Icc (-ε) ε, K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
    rw [← Icc_sdiff_closedBall_eq_circleTrunc ε, Real.closedBall_zero_eq_Icc]
    exact setIntegral_sdiff measurableSet_Icc hK_int (Icc_subset_Icc (by linarith) hε₂.le)
  rw [hLx.circleConjugate_eq, circleConjugateTruncated_eq_hilbertTruncated_add_sub hf1 hx hε₀ hε₂,
    hsdiff]
  abel

private theorem eLpNorm_circleConjugateTruncated_sub_le
    (hmeas : AEStronglyMeasurable (circleConjugate f) AddCircle.haarAddCircle)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 1 / 2) :
    let g : ℝ → X := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
        p AddCircle.haarAddCircle ≤
      eLpNorm ((fun x ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| < max 2 ε⁻¹},
          (π * t)⁻¹ • g (x - t)) - hilbertTransform g) p volume +
        ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε) := by
  intro g
  let K : ℝ → ℝ := fun t ↦ Real.cot (π * t) - (π * t)⁻¹
  have hK_meas := MeasureTheory.aestronglyMeasurable_integral_smul_comp_sub_comp
    (ν := volume.restrict (Icc (-ε) ε)) measurable_cot_pi_mul_sub_inv.aestronglyMeasurable
    AddCircle.measurable_mk'.aemeasurable hf.aestronglyMeasurable
  calc eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
          p AddCircle.haarAddCircle
      = eLpNorm (fun x : ℝ ↦ circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) -
          circleConjugate f (x : AddCircle (1 : ℝ)))
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
        (eLpNorm_comp_measurePreserving
          ((aestronglyMeasurable_circleConjugateTruncated f ε).sub hmeas)
          measurePreserving_mk_Ioo).symm
    _ = eLpNorm (fun x : ℝ ↦ (hilbertTruncated g ε x - hilbertTransform g x) -
          ∫ t in Icc (-ε) ε, K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
        eLpNorm_congr_ae (ae_circleConjugateTruncated_sub_eq hp hA hB hf hε₀ hε₂)
    _ ≤ eLpNorm (fun x : ℝ ↦ hilbertTruncated g ε x - hilbertTransform g x)
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) +
        eLpNorm (fun x : ℝ ↦ ∫ t in Icc (-ε) ε,
            K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) := eLpNorm_sub_le hp
    _ ≤ _ := by
        gcongr
        · refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Pi.sub_apply, hilbertTruncated_indicator_Ioo_eq_annular hx (le_max_left 2 ε⁻¹)]
        · have hlint : ∫⁻ t in Icc (-ε) ε, ‖K t‖ₑ ≤ ENNReal.ofReal (π / 4) * volume (Icc (-ε) ε) :=
            (setLIntegral_mono_ae (by fun_prop) (.of_forall fun t ht ↦ by
              rw [Real.eNorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal
                (abs_cot_pi_mul_sub_inv_le ((abs_le.2 ht).trans hε₂.le)))).trans_eq
              (setLIntegral_const _ _)
          refine (eLpNorm_comp_measurePreserving hK_meas measurePreserving_mk_Ioo).trans_le
            ((MeasureTheory.eLpNorm_integral_smul_comp_sub_comp_le
              (ν := volume.restrict (Icc (-ε) ε))
              measurable_cot_pi_mul_sub_inv.aestronglyMeasurable
              AddCircle.measurable_mk'.aemeasurable hf.aestronglyMeasurable hp).trans ?_)
          exact (mul_le_mul_left hlint _).trans_eq (by ring)

private theorem circleConjugate_spec :
    (∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x) ∧
      MemLp (circleConjugate f) p AddCircle.haarAddCircle ∧
      Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
        p AddCircle.haarAddCircle) (𝓝[>] 0) (𝓝 0) := by
  rcases subsingleton_or_nontrivial X with _ | _
  · refine ⟨.of_forall fun x ↦ ?_,
      by rw [Subsingleton.elim (circleConjugate f) 0]; exact MemLp.zero,
      tendsto_const_nhds.congr fun ε ↦ by
        rw [Subsingleton.elim (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x) 0,
          eLpNorm_zero]⟩
    rw [Subsingleton.elim f 0, circleConjugate_zero]
    exact hasCircleConjugateAt_zero x
  let g : ℝ → X := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
  have hg : MemLp g p volume := memLp_indicator_Ioo_comp_coe hf
  have hae : ∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
    (measurePreserving_coe_equivIco_Ioo.quasiMeasurePreserving.ae
      (ae_hasCircleConjugateAt_Ioo_of_randomBound hp hA hB hf)).mono fun x hx ↦ by
      rw [AddCircle.coe_equivIco] at hx; exact hasCircleConjugateAt_circleConjugate_iff.2 ⟨_, hx⟩
  have hmeas : AEStronglyMeasurable (circleConjugate f) AddCircle.haarAddCircle :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (fun ε ↦ aestronglyMeasurable_circleConjugateTruncated f ε)
      (hae.mono fun _ hx ↦ hasCircleConjugateAt_iff.1 hx)
  have hterm₁ := (tendsto_eLpNorm_integral_hilbertKernel_sub_hilbertTransform_of_randomBound
    hp hA hB hg).comp
    (tendsto_id.prodMk (tendsto_atTop_mono (fun _ ↦ le_max_right 2 _) tendsto_inv_nhdsGT_zero))
  dsimp only [Function.comp_def, id_eq] at hterm₁
  have hlim : Tendsto (fun ε ↦
      eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
        p AddCircle.haarAddCircle) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hterm₁.add (tendsto_cot_sub_inv_Icc_bound hf))
      (.of_forall fun _ ↦ zero_le)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε ↦
        eLpNorm_circleConjugateTruncated_sub_le hp hA hB hf hmeas hε.1 hε.2)
  have hmem : MemLp (circleConjugate f) p AddCircle.haarAddCircle :=
    memLp_of_tendsto_eLpNorm_sub (zero_lt_one.trans_le hp).ne'
      (eventually_nhdsWithin_of_forall fun _ hε ↦ memLp_circleConjugateTruncated hp hε hf)
      hlim
  exact ⟨hae, hmem, hlim⟩

/-- **Almost everywhere existence of the conjugate function.** For `f ∈ Lᵖ(AddCircle 1; X)` with
values in a Banach space having finite randomized UMD constants at `p ≥ 1`, the principal value
exists almost everywhere. -/
theorem ae_hasCircleConjugateAt_of_randomBound :
    ∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
  (circleConjugate_spec hp hA hB hf).1

/-- For `f ∈ Lᵖ(AddCircle 1; X)` with values in a Banach space having finite randomized UMD
constants at `p ≥ 1`, the conjugate function `TauCeti.circleConjugate f` lies in `Lᵖ`. -/
theorem memLp_circleConjugate_of_randomBound :
    MemLp (circleConjugate f) p AddCircle.haarAddCircle :=
  (circleConjugate_spec hp hA hB hf).2.1

/-- **M. Riesz's theorem for the principal value, UMD spaces.** For `f ∈ Lᵖ(AddCircle 1; X)` with
values in a Banach space having finite randomized UMD constants at `p ≥ 1`, the truncations
`TauCeti.circleConjugateTruncated f ε` converge to `TauCeti.circleConjugate f` in `Lᵖ` as
`ε → 0⁺`. -/
theorem tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
      p AddCircle.haarAddCircle) (𝓝[>] 0) (𝓝 0) :=
  (circleConjugate_spec hp hA hB hf).2.2

end UMD

section UMDComplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {A B : ℝ≥0} {f : AddCircle (1 : ℝ) → X}
  (hp : 1 ≤ p) (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B)
  (hf : MemLp f p AddCircle.haarAddCircle)

include hp hA hB hf

/-- **The Fourier multiplier of the conjugate function, UMD spaces.** For `f ∈ Lᵖ(AddCircle 1; X)`
with values in a complex Banach space having finite randomized UMD constants at `p ≥ 1`,
`c_m(f~) = -i sign m • c_m(f)` for every `m : ℤ`. -/
theorem fourierCoeff_circleConjugate_of_randomBound (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugate f) m =
      (-Complex.I * (m.sign : ℂ)) • AddCircle.fourierCoeff f m := by
  rcases subsingleton_or_nontrivial X with _ | _
  · exact Subsingleton.elim _ _
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  have hcf := memLp_circleConjugate_of_randomBound hp hA hB hf
  have hlim₁ : Tendsto (fun ε ↦ AddCircle.fourierCoeff (circleConjugateTruncated f ε) m)
      (𝓝[>] 0) (𝓝 (AddCircle.fourierCoeff (circleConjugate f) m)) := by
    simp only [AddCircle.fourierCoeff]
    exact tendsto_integral_smul_of_tendsto_eLpNorm_sub (W := univ) (B := 1)
      (k := fun x ↦ AddCircle.fourier (T := 1) (-m) x)
      (by simp) zero_le_one
      (AddCircle.fourier (T := 1) (-m)).continuous.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [AddCircle.fourier_apply])
      hp
      (eventually_nhdsWithin_of_forall fun _ hε ↦ memLp_circleConjugateTruncated hp hε hf)
      hcf
      (.of_forall fun _ ↦ .of_forall fun _ h ↦ (h (mem_univ _)).elim)
      (.of_forall fun _ h ↦ (h (mem_univ _)).elim)
      (tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound hp hA hB hf)
  have hlim₂ : Tendsto (fun ε ↦ AddCircle.fourierCoeff (circleConjugateTruncated f ε) m)
      (𝓝[>] 0) (𝓝 ((-Complex.I * (m.sign : ℂ)) • AddCircle.fourierCoeff f m)) := by
    have hch : Tendsto (fun ε ↦
        circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
          AddCircle.fourierCoeff f m)
        (𝓝[>] 0) (𝓝 ((-Complex.I * (m.sign : ℂ)) • AddCircle.fourierCoeff f m)) := by
      have h0 := (hasCircleConjugateAt_iff.1 (hasCircleConjugateAt_fourier m 0)).smul_const
        (AddCircle.fourierCoeff f m)
      simpa [AddCircle.fourier_apply] using h0
    refine hch.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (fourierCoeff_circleConjugateTruncated hf1 hε m).symm
  exact tendsto_nhds_unique hlim₁ hlim₂

private theorem circleConjugate_circleConjugate_ae_eq_of_randomBound_complex :
    circleConjugate (circleConjugate f) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ -f x + ∫ y, f y ∂AddCircle.haarAddCircle := by
  have hcf := memLp_circleConjugate_of_randomBound hp hA hB hf
  have hccf := memLp_circleConjugate_of_randomBound hp hA hB hcf
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  refine (hccf.integrable hp).ae_eq_of_forall_fourierCoeff_eq
    (hf1.neg.add (integrable_const _)) fun m ↦ ?_
  have hsum : (fun x : AddCircle (1 : ℝ) ↦ -f x + ∫ y, f y ∂AddCircle.haarAddCircle) =
      fun x ↦ (∫ y, f y ∂AddCircle.haarAddCircle) - f x := funext fun _ ↦ neg_add_eq_sub _ _
  rw [fourierCoeff_circleConjugate_of_randomBound hp hA hB hcf m,
    fourierCoeff_circleConjugate_of_randomBound hp hA hB hf m, smul_smul, hsum,
    TauCeti.fourierCoeff_sub (integrable_const _) hf1, AddCircle.fourierCoeff_const]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm]; simp [hm.ne]
  · simp [TauCeti.fourierCoeff_zero_eq_integral]
  · rw [Int.sign_eq_one_of_pos hm]; simp [hm.ne']

end UMDComplex

/-- **Inversion of the conjugate function, UMD spaces.** For `f ∈ Lᵖ(AddCircle 1; X)` with values
in a real Banach space having finite randomized UMD constants at `p ≥ 1`,
`(f~)~ = -f + ∫ f` almost everywhere. Over `ℂ`, the mean `∫ y, f y ∂AddCircle.haarAddCircle`
equals `AddCircle.fourierCoeff f 0` by `TauCeti.fourierCoeff_zero_eq_integral`. -/
theorem circleConjugate_circleConjugate_ae_eq_of_randomBound {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {p : ℝ≥0∞} {A B : ℝ≥0}
    {f : AddCircle (1 : ℝ) → X} (hp : 1 ≤ p) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hf : MemLp f p AddCircle.haarAddCircle) :
    circleConjugate (circleConjugate f) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ -f x + ∫ y, f y ∂AddCircle.haarAddCircle := by
  rcases subsingleton_or_nontrivial X with _ | _
  · exact .of_forall fun _ ↦ Subsingleton.elim _ _
  obtain ⟨_, hp_lt⟩ := (hB.cubeBound hA).one_lt_and_lt_top hp
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (p ≠ ∞) := ⟨hp_lt.ne⟩
  let J : X →L[ℝ] GaussianComplexification p X :=
    (GaussianComplexification.ofRealLI (p := p)).toContinuousLinearMap
  have hg : MemLp (fun x ↦ J (f x)) p AddCircle.haarAddCircle := J.comp_memLp' hf
  have hcf := memLp_circleConjugate_of_randomBound hp hA hB hf
  have h1 : circleConjugate (fun x ↦ J (f x)) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ J (circleConjugate f x) :=
    (ae_hasCircleConjugateAt_of_randomBound hp hA hB hf).mono fun x hx ↦
      (hx.mapL (hf.integrable hp) J).circleConjugate_eq
  have h2 : circleConjugate (circleConjugate (fun x ↦ J (f x))) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ J (circleConjugate (circleConjugate f) x) :=
    (ae_hasCircleConjugateAt_of_randomBound hp hA hB hcf).mono fun x hx ↦ by
      rw [circleConjugate_congr_ae h1]
      exact (hx.mapL (hcf.integrable hp) J).circleConjugate_eq
  have hcomp := circleConjugate_circleConjugate_ae_eq_of_randomBound_complex hp
    hA.gaussianComplexification hB.gaussianComplexification hg
  filter_upwards [h2, hcomp] with x hx2 hxc
  apply (GaussianComplexification.ofRealLI (p := p)).injective
  have hval := hx2.symm.trans hxc
  rw [J.integral_comp_comm (hf.integrable hp), ← map_neg, ← map_add] at hval
  exact hval

/-! ### Values in a Hilbert space -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
  {f : AddCircle (1 : ℝ) → F} (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]

include 𝕜

/-- **Almost everywhere existence of the conjugate function.** For `f ∈ Lᵖ(AddCircle 1; F)`,
`1 < p ≤ ∞`, with values in a real or complex inner product space, the principal value exists
almost everywhere. -/
theorem ae_hasCircleConjugateAt_of_memLp (hp : 1 < p)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    ∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x := by
  by_cases hF : CompleteSpace F
  swap
  · exact .of_forall fun x ↦ hasCircleConjugateAt_circleConjugate_iff.2
      ⟨0, hasCircleConjugateAt_zero_of_not_completeSpace hF f x⟩
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact ae_hasCircleConjugateAt_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

/-- For `f ∈ Lᵖ(AddCircle 1; F)`, `1 < p < ∞`, with values in a real or complex inner product
space, the conjugate function `TauCeti.circleConjugate f` lies in `Lᵖ`. -/
theorem memLp_circleConjugate (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp (circleConjugate f) p AddCircle.haarAddCircle := by
  by_cases hF : CompleteSpace F
  swap
  · rw [funext fun x ↦ (hasCircleConjugateAt_zero_of_not_completeSpace hF f x).circleConjugate_eq]
    exact MemLp.zero'
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact memLp_circleConjugate_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

/-- **M. Riesz's theorem for the principal value.** For `f ∈ Lᵖ(AddCircle 1; F)`, `1 < p < ∞`,
with values in a real or complex inner product space, the truncations
`TauCeti.circleConjugateTruncated f ε` converge to `TauCeti.circleConjugate f` in `Lᵖ` as
`ε → 0⁺`. -/
theorem tendsto_eLpNorm_circleConjugateTruncated_sub (hp : 1 < p) (hp_top : p ≠ ∞)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
      p AddCircle.haarAddCircle) (𝓝[>] 0) (𝓝 0) := by
  by_cases hF : CompleteSpace F
  swap
  · refine tendsto_const_nhds.congr fun ε ↦ ?_
    simp [circleConjugateTruncated_def,
      (hasCircleConjugateAt_zero_of_not_completeSpace hF f _).circleConjugate_eq,
      integral_of_not_completeSpace hF]
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

/-- **Inversion of the conjugate function.** For `f ∈ Lᵖ(AddCircle 1; F)`, `1 < p ≤ ∞`, with
values in a real or complex Hilbert space, `(f~)~ = -f + ∫ f` almost everywhere. Over `ℂ`, the
mean `∫ y, f y ∂AddCircle.haarAddCircle` equals `AddCircle.fourierCoeff f 0` by
`TauCeti.fourierCoeff_zero_eq_integral`. -/
theorem circleConjugate_circleConjugate_ae_eq [CompleteSpace F] (hp : 1 < p)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    circleConjugate (circleConjugate f) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ -f x + ∫ y, f y ∂AddCircle.haarAddCircle := by
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hp hp_top
  exact circleConjugate_circleConjugate_ae_eq_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

end InnerProductSpace

section ComplexHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p : ℝ≥0∞}
  {f : AddCircle (1 : ℝ) → H}

/-- **The Fourier multiplier of the conjugate function.** For `f ∈ Lᵖ(AddCircle 1; H)`,
`1 < p ≤ ∞`, with values in a complex inner product space, `c_m(f~) = -i sign m • c_m(f)` for
every `m : ℤ`. -/
theorem fourierCoeff_circleConjugate (hp : 1 < p)
    (hf : MemLp f p AddCircle.haarAddCircle) (m : ℤ) :
    AddCircle.fourierCoeff (circleConjugate f) m =
      (-Complex.I * (m.sign : ℂ)) • AddCircle.fourierCoeff f m := by
  by_cases hH : CompleteSpace H
  swap
  · simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hH]
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top
  exact fourierCoeff_circleConjugate_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf m

end ComplexHilbert

end TauCeti
