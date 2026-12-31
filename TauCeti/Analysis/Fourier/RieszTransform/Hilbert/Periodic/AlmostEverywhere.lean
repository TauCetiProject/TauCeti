/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.PrincipalValue
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.AlmostEverywhere
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.L1
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Almost everywhere existence, `Lᵖ` convergence, and multiplier of the conjugate function

For a function `f` on the circle `ℝ / ℤ` (`AddCircle 1`) with values in a Banach space with finite
randomized UMD constants at `p ≥ 1`, in particular in a real or complex Hilbert space at
`1 < p < ∞`, the principal value `TauCeti.circleConjugate f` exists almost everywhere, lies in
`Lᵖ`, and is the `Lᵖ` limit of the truncations `TauCeti.circleConjugateTruncated f ε` as `ε → 0⁺`.
On `Lᵖ` for `1 < p ≤ ∞`, the conjugate function acts on Fourier coefficients by the multiplier
`-i sign m`, and iterating it yields inversion: `(f~)~ = -f + c₀(f)` almost everywhere.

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

* `TauCeti.fourierCoeff_circleConjugateTruncated`: the `m`-th Fourier coefficient of a truncation
  is the truncation of `e_m` at `0` times `c_m(f)`.
* `TauCeti.ae_hasCircleConjugateAt_of_randomBound`,
  `TauCeti.memLp_circleConjugate_of_randomBound`,
  `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound`: almost everywhere
  existence, `Lᵖ` membership, and `Lᵖ` convergence of truncations for UMD spaces.
* `TauCeti.fourierCoeff_circleConjugate_of_randomBound`,
  `TauCeti.circleConjugate_circleConjugate_ae_eq_of_randomBound`: the Fourier multiplier and
  inversion for complex UMD spaces.
* `TauCeti.ae_hasCircleConjugateAt_of_memLp`,
  `TauCeti.memLp_circleConjugate`,
  `TauCeti.tendsto_eLpNorm_circleConjugateTruncated_sub`,
  `TauCeti.fourierCoeff_circleConjugate`,
  `TauCeti.circleConjugate_circleConjugate_ae_eq`: the Hilbert-space specializations.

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

private theorem volume_eq_haarAddCircle_one :
    (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private theorem measurePreserving_mk_Ioo :
    MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) (-(1 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, volume_eq_haarAddCircle_one] at h
  refine ⟨h.measurable, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact h.map_eq

private theorem measurePreserving_coe_equivIco_Ioo :
    MeasurePreserving (fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) θ : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) := by
  refine ⟨AddCircle.measurable_coe_equivIco (-(1 / 2)), ?_⟩
  have h := AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) (-(1 / 2))
  rw [volume_eq_haarAddCircle_one] at h
  refine h.trans ?_
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]

private theorem measurePreserving_sub_coe_prod (ν : Measure ℝ) [SFinite ν] :
    MeasurePreserving (fun p : AddCircle (1 : ℝ) × ℝ ↦ (p.1 - (p.2 : AddCircle (1 : ℝ)), p.2))
      (AddCircle.haarAddCircle.prod ν) (AddCircle.haarAddCircle.prod ν) := by
  have hskew : MeasurePreserving
      (fun p : ℝ × AddCircle (1 : ℝ) ↦ (p.1, p.2 - (p.1 : AddCircle (1 : ℝ))))
      (ν.prod AddCircle.haarAddCircle) (ν.prod AddCircle.haarAddCircle) :=
    (MeasurePreserving.id ν).skew_product (g := fun t x ↦ x - (t : AddCircle (1 : ℝ)))
      (measurable_snd.sub (AddCircle.measurable_mk'.comp measurable_fst))
      (.of_forall fun t ↦ (measurePreserving_sub_right AddCircle.haarAddCircle
        (t : AddCircle (1 : ℝ))).map_eq)
  have h := (Measure.measurePreserving_swap.comp hskew).comp Measure.measurePreserving_swap
  simpa [Function.comp_def, Prod.swap] using h

private theorem memLp_indicator_Ioo_comp_coe {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    MemLp ((Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) p volume := by
  have hmp₁ : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc (-1 : ℝ) 0)) AddCircle.haarAddCircle := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) (-1)
    rwa [show (-1 : ℝ) + 1 = 0 by norm_num, volume_eq_haarAddCircle_one] at h
  have hmp₂ : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioc (0 : ℝ) 1)) AddCircle.haarAddCircle := by
    have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
    rwa [zero_add, volume_eq_haarAddCircle_one] at h
  have hmem : MemLp (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) p
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hsub : volume.restrict (Ioo (-1 : ℝ) 1) ≤
        volume.restrict (Ioc (-1 : ℝ) 0) + volume.restrict (Ioc (0 : ℝ) 1) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        show Ioc (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 from
          (Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm]
      exact Measure.restrict_union_le _ _
    exact ((hf.comp_measurePreserving hmp₁).add_measure
      (hf.comp_measurePreserving hmp₂)).mono_measure hsub
  exact (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hmem

private theorem measurableSet_circleTrunc (ε : ℝ) :
    MeasurableSet {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

private theorem measurable_cot_pi_mul : Measurable fun t : ℝ ↦ Real.cot (π * t) :=
  Real.measurable_cot.comp (measurable_const.mul measurable_id)

private theorem measurable_cot_pi_mul_sub_inv :
    Measurable fun t : ℝ ↦ Real.cot (π * t) - (π * t)⁻¹ :=
  measurable_cot_pi_mul.sub (measurable_const.mul measurable_id).inv

private theorem abs_cot_pi_mul_le' {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.cot (π * t)| ≤ (2 * |t|)⁻¹ := by
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  refine (Real.abs_cot_le_inv_abs (by rw [habs]; nlinarith [Real.pi_pos])).trans ?_
  rw [habs, mul_inv, mul_inv]
  gcongr
  exact Real.two_le_pi

private theorem abs_cot_pi_mul_sub_inv_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.cot (π * t) - (π * t)⁻¹| ≤ π / 4 := by
  have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  refine (Real.abs_cot_sub_inv_le (by rw [habs]; nlinarith [Real.pi_pos])).trans ?_
  rw [habs]
  nlinarith [Real.pi_pos]

private theorem hasCircleConjugateAt_zero_of_not_completeSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : ¬CompleteSpace E) (f : AddCircle (1 : ℝ) → E)
    (x : AddCircle (1 : ℝ)) : HasCircleConjugateAt f 0 x := by
  refine hasCircleConjugateAt_iff.2 (tendsto_const_nhds.congr fun ε ↦ ?_)
  rw [circleConjugateTruncated_def, integral_of_not_completeSpace hE]

private theorem aestronglyMeasurable_circleConjugateTruncated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) (ε : ℝ) :
    AEStronglyMeasurable (circleConjugateTruncated f ε) AddCircle.haarAddCircle := by
  have hsub : AEStronglyMeasurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2})) :=
    (hf.comp_fst).comp_quasiMeasurePreserving
      (measurePreserving_sub_coe_prod _).quasiMeasurePreserving
  have hker : AEStronglyMeasurable (fun p : AddCircle (1 : ℝ) × ℝ ↦ Real.cot (π * p.2))
      (AddCircle.haarAddCircle.prod (volume.restrict {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2})) :=
    (measurable_cot_pi_mul.comp measurable_snd).aestronglyMeasurable
  have h := (hker.smul hsub).integral_prod_right'
  have heq : (fun x : AddCircle (1 : ℝ) ↦ ∫ y : ℝ in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
      ((fun p : AddCircle (1 : ℝ) × ℝ ↦ Real.cot (π * p.2)) •
        fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ)))) (x, y)) =
      circleConjugateTruncated f ε :=
    funext fun x ↦ (circleConjugateTruncated_def f ε x).symm
  rwa [heq] at h

private theorem aestronglyMeasurable_cot_sub_inv_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    (hf : AEStronglyMeasurable f AddCircle.haarAddCircle) (ε : ℝ) :
    AEStronglyMeasurable (fun x : AddCircle (1 : ℝ) ↦
      ∫ t in Icc (-ε) ε, (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
      AddCircle.haarAddCircle := by
  have hsub : AEStronglyMeasurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict (Icc (-ε) ε))) :=
    (hf.comp_fst).comp_quasiMeasurePreserving
      (measurePreserving_sub_coe_prod _).quasiMeasurePreserving
  have hker : AEStronglyMeasurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ Real.cot (π * p.2) - (π * p.2)⁻¹)
      (AddCircle.haarAddCircle.prod (volume.restrict (Icc (-ε) ε))) :=
    (measurable_cot_pi_mul_sub_inv.comp measurable_snd).aestronglyMeasurable
  exact (hker.smul hsub).integral_prod_right'

private theorem eLpNorm_circleConjugateTruncated_lt_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε : 0 < ε)
    {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    eLpNorm (circleConjugateTruncated f ε) p AddCircle.haarAddCircle < ∞ := by
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  have hsub : AEStronglyMeasurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict s)) :=
    (hf.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving
      (measurePreserving_sub_coe_prod _).quasiMeasurePreserving
  have hF : AEStronglyMeasurable
      (Function.uncurry fun (x : AddCircle (1 : ℝ)) (t : ℝ) ↦
        Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict s)) :=
    (measurable_cot_pi_mul.comp measurable_snd).aestronglyMeasurable.smul hsub
  have hfin_s : volume s < ∞ := by
    calc volume s ≤ volume (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
          measure_mono fun t ht ↦ abs_le.1 ht.2
      _ < ∞ := by simp [Real.volume_Icc]
  have hle : eLpNorm (circleConjugateTruncated f ε) p AddCircle.haarAddCircle ≤
      ENNReal.ofReal (2 * ε)⁻¹ * eLpNorm f p AddCircle.haarAddCircle * volume s := by
    have hmink := eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp_top
    rw [show (fun x ↦ ∫ t in s, Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) =
      circleConjugateTruncated f ε from funext fun x ↦ (circleConjugateTruncated_def f ε x).symm]
      at hmink
    calc eLpNorm (circleConjugateTruncated f ε) p AddCircle.haarAddCircle
        ≤ ∫⁻ t in s, eLpNorm (fun x ↦ Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ))))
            p AddCircle.haarAddCircle := hmink
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal (2 * ε)⁻¹ * eLpNorm f p AddCircle.haarAddCircle := by
          refine setLIntegral_mono_ae (by fun_prop) (.of_forall fun t ht ↦ ?_)
          have hsmul : eLpNorm (fun x : AddCircle (1 : ℝ) ↦
              Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) p AddCircle.haarAddCircle =
              ‖Real.cot (π * t)‖ₑ * eLpNorm (fun x : AddCircle (1 : ℝ) ↦
                f (x - (t : AddCircle (1 : ℝ)))) p AddCircle.haarAddCircle :=
            eLpNorm_const_smul (Real.cot (π * t))
              (fun x : AddCircle (1 : ℝ) ↦ f (x - (t : AddCircle (1 : ℝ)))) p
              AddCircle.haarAddCircle
          have htr := eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable
            (measurePreserving_sub_right AddCircle.haarAddCircle (t : AddCircle (1 : ℝ)))
          dsimp only [Function.comp_def] at htr
          rw [hsmul, htr, Real.eNorm_eq_ofReal_abs]
          gcongr
          exact (abs_cot_pi_mul_le' ht.2).trans (by gcongr; exact ht.1.le)
      _ = ENNReal.ofReal (2 * ε)⁻¹ * eLpNorm f p AddCircle.haarAddCircle * volume s :=
          setLIntegral_const s _
  exact hle.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) hfin_s)

private theorem eLpNorm_cot_sub_inv_Icc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {ε : ℝ} (hε₂ : ε ≤ 1 / 2)
    {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    eLpNorm (fun x : AddCircle (1 : ℝ) ↦
      ∫ t in Icc (-ε) ε, (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
      p AddCircle.haarAddCircle ≤
        ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε) := by
  have hsub : AEStronglyMeasurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict (Icc (-ε) ε))) :=
    (hf.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving
      (measurePreserving_sub_coe_prod _).quasiMeasurePreserving
  have hF : AEStronglyMeasurable
      (Function.uncurry fun (x : AddCircle (1 : ℝ)) (t : ℝ) ↦
        (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict (Icc (-ε) ε))) :=
    (measurable_cot_pi_mul_sub_inv.comp measurable_snd).aestronglyMeasurable.smul hsub
  calc eLpNorm (fun x ↦ ∫ t in Icc (-ε) ε,
          (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
        p AddCircle.haarAddCircle
      ≤ ∫⁻ t in Icc (-ε) ε, eLpNorm (fun x ↦
          (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
          p AddCircle.haarAddCircle :=
        eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp_top
    _ ≤ ∫⁻ _ in Icc (-ε) ε, ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle := by
        refine setLIntegral_mono_ae (by fun_prop) (.of_forall fun t ht ↦ ?_)
        have hsmul : eLpNorm (fun x : AddCircle (1 : ℝ) ↦
            (Real.cot (π * t) - (π * t)⁻¹) • f (x - (t : AddCircle (1 : ℝ))))
            p AddCircle.haarAddCircle =
            ‖Real.cot (π * t) - (π * t)⁻¹‖ₑ * eLpNorm (fun x : AddCircle (1 : ℝ) ↦
              f (x - (t : AddCircle (1 : ℝ)))) p AddCircle.haarAddCircle :=
          eLpNorm_const_smul (Real.cot (π * t) - (π * t)⁻¹)
            (fun x : AddCircle (1 : ℝ) ↦ f (x - (t : AddCircle (1 : ℝ)))) p
            AddCircle.haarAddCircle
        have htr := eLpNorm_comp_measurePreserving (p := p) hf.aestronglyMeasurable
          (measurePreserving_sub_right AddCircle.haarAddCircle (t : AddCircle (1 : ℝ)))
        dsimp only [Function.comp_def] at htr
        rw [hsmul, htr, Real.eNorm_eq_ofReal_abs]
        gcongr
        exact abs_cot_pi_mul_sub_inv_le ((abs_le.2 ht).trans hε₂)
    _ = ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε) :=
        setLIntegral_const _ _

private theorem integrableOn_cot_sub_inv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (Real.cot (π * t) - (π * t)⁻¹) •
      f (x - (t : AddCircle (1 : ℝ)))) (Icc (-(1 / 2)) (1 / 2)) := by
  have hf_sub := AddCircle.integrableOn_comp_coe_Icc (hf.comp_sub_left x) (-(1 / 2))
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hf_sub
  exact hf_sub.bdd_smul (π / 4) measurable_cot_pi_mul_sub_inv.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact abs_cot_pi_mul_sub_inv_le (abs_le.2 ht))

private theorem setIntegral_inv_pi_mul_circleTrunc_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E}
    {x ε : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    let g : ℝ → E := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
    ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        (π * t)⁻¹ • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) =
      ∫ t in {t : ℝ | ε < |t| ∧ |t| < 1 / 2}, (π * t)⁻¹ • g (x - t) := by
  intro g
  have hs_ae : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} =ᵐ[volume] {t : ℝ | ε < |t| ∧ |t| < 1 / 2} := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := {(-(1 / 2 : ℝ)), (1 / 2 : ℝ)}) (fun t ht ↦ ?_)
        (Set.Finite.measure_zero (by simp) _),
      measure_mono_null (fun t ht ↦ (ht.2 ⟨ht.1.1, ht.1.2.le⟩).elim) measure_empty⟩
    have heq : |t| = 1 / 2 := le_antisymm ht.1.2 (not_lt.1 fun hlt ↦ ht.2 ⟨ht.1.1, hlt⟩)
    exact (eq_or_eq_neg_of_abs_eq heq).elim Or.inr Or.inl
  rw [setIntegral_congr_set hs_ae]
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
    have h := AddCircle.integrableOn_comp_coe_Icc (hf.comp_sub_left (x : AddCircle (1 : ℝ)))
      (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    exact (h.mono_set fun t (ht : t ∈ s) ↦ abs_le.1 ht.2).bdd_smul (π * ε)⁻¹
      (measurable_const.mul measurable_id).inv.aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_circleTrunc ε) fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos Real.pi_pos]; gcongr; exact ht.1.le)
  have hdiff_s := (integrableOn_cot_sub_inv_Icc hf (x : AddCircle (1 : ℝ))).mono_set
    fun t (ht : t ∈ s) ↦ abs_le.1 ht.2
  have hg_mem : Integrable g volume :=
    memLp_one_iff_integrable.1 (memLp_indicator_Ioo_comp_coe (memLp_one_iff_integrable.2 hf))
  have hg_int : IntegrableOn (fun t : ℝ ↦ (π * t)⁻¹ • g (x - t)) {t : ℝ | ε < |t|} :=
    (hg_mem.comp_sub_left x).integrableOn.bdd_smul (π * ε)⁻¹
      (measurable_const.mul measurable_id).inv.aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_lt measurable_const continuous_abs.measurable)
        fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos Real.pi_pos]; gcongr; exact ht.le)
  have hsplit : {t : ℝ | ε < |t|} = s₀ ∪ far := by
    ext t; simp only [mem_ofPred_eq, mem_union, s₀, far]
    exact ⟨fun ht ↦ (lt_or_ge |t| (1 / 2)).elim (fun h ↦ Or.inl ⟨ht, h⟩) Or.inr,
      fun h ↦ h.elim And.left fun h' ↦ hε₂.trans_le h'⟩
  have hH : hilbertTruncated g ε x =
      (∫ t in s₀, (π * t)⁻¹ • g (x - t)) + ∫ t in far, (π * t)⁻¹ • g (x - t) := by
    rw [hilbertTruncated_eq_integral_hilbertKernel, hsplit,
      setIntegral_union (disjoint_left.2 fun _ (ht : _ ∈ s₀) (ht' : _ ∈ far) ↦ ht.2.not_ge ht')
        (measurableSet_le measurable_const continuous_abs.measurable)
        (hg_int.mono_set (hsplit ▸ subset_union_left))
        (hg_int.mono_set (hsplit ▸ subset_union_right))]
  have hadd : circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) =
      (∫ t in s, (π * t)⁻¹ • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) +
        ∫ t in s, (Real.cot (π * t) - (π * t)⁻¹) •
          f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
    rw [circleConjugateTruncated_def, ← integral_add hinv_s hdiff_s]
    exact setIntegral_congr_fun (measurableSet_circleTrunc ε) fun t _ ↦ by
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
  set s : Set ℝ := {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2}
  have hfin_s : volume s < ∞ :=
    (measure_mono (t := Icc (-(1 / 2) : ℝ) (1 / 2)) fun t (ht : t ∈ s) ↦ abs_le.1 ht.2).trans_lt
      (by simp [Real.volume_Icc])
  have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hfin_s⟩
  have hsub_int : Integrable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ f (p.1 - (p.2 : AddCircle (1 : ℝ))))
      (AddCircle.haarAddCircle.prod (volume.restrict s)) :=
    (measurePreserving_sub_coe_prod _).integrable_comp_of_integrable (hf.comp_fst _)
  refine (hsub_int.norm.const_mul (2 * ε)⁻¹).mono' ?_ ?_
  · exact ((AddCircle.fourier (T := 1) (-m)).continuous.comp continuous_fst
      |>.aestronglyMeasurable).smul
      ((measurable_cot_pi_mul.comp measurable_snd).aestronglyMeasurable.smul
        hsub_int.aestronglyMeasurable)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_circleTrunc ε))] with p hp
    rw [Function.uncurry_apply_pair, norm_smul, norm_smul, AddCircle.fourier_apply,
      Circle.norm_coe, one_mul, Real.norm_eq_abs]
    gcongr
    exact (abs_cot_pi_mul_le' hp.2).trans (by gcongr; exact hp.1.le)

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
          ∂AddCircle.haarAddCircle :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [circleConjugateTruncated_def, ← integral_smul])
    _ = ∫ t in s, ∫ x, AddCircle.fourier (-m) x •
          (Real.cot (π * t) • f (x - (t : AddCircle (1 : ℝ)))) ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_integral_swap (integrable_fourier_smul_circleTrunc hf hε m)
    _ = ∫ t in s, (Real.cot (π * t) • AddCircle.fourier (T := 1) m (0 - (t : AddCircle (1 : ℝ)))) •
          AddCircle.fourierCoeff f m := by
        refine setIntegral_congr_fun (measurableSet_circleTrunc ε) fun t _ ↦ ?_
        rw [← integral_add_right_eq_self _ (t : AddCircle (1 : ℝ)), AddCircle.fourierCoeff,
          ← integral_smul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [add_sub_cancel_right, TauCeti.fourier_apply_add, TauCeti.fourier_apply_sub,
          show AddCircle.fourier (T := 1) m 0 = 1 by simp [AddCircle.fourier_apply],
          one_mul, Complex.real_smul, ← Complex.coe_smul (Real.cot (π * t)), smul_smul, smul_smul]
        congr 1; ring
    _ = circleConjugateTruncated (fun y ↦ AddCircle.fourier (T := 1) m y) ε 0 •
          AddCircle.fourierCoeff f m := by
        rw [integral_smul_const, circleConjugateTruncated_def]

private theorem tendsto_cot_sub_inv_Icc_bound {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : AddCircle (1 : ℝ) → E} (hf : MemLp f p AddCircle.haarAddCircle) :
    Tendsto (fun ε : ℝ ↦
      ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε))
      (𝓝[>] 0) (𝓝 0) := by
  have hvol : Tendsto (fun ε : ℝ ↦ volume (Icc (-ε) ε)) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun ε : ℝ ↦ volume (Icc (-ε) ε)) = fun ε ↦ ENNReal.ofReal (2 * ε) := by
      ext ε; rw [Real.volume_Icc]; ring_nf
    rw [heq]
    have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h2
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
    have hset : Icc (-(1 / 2) : ℝ) (1 / 2) \ Metric.closedBall 0 ε =
        {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} := by
      ext t
      constructor
      · rintro ⟨ht, hcb⟩
        exact ⟨lt_of_not_ge (by simpa [Metric.mem_closedBall] using hcb), abs_le.2 ht⟩
      · rintro ⟨hlt, hle⟩
        exact ⟨abs_le.1 hle, by simpa [Metric.mem_closedBall] using hlt.not_ge⟩
    rw [hset]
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
  have hu : Icc (-(1 / 2) : ℝ) (1 / 2) = Icc (-ε) ε ∪ {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} := by
    ext t; simp only [mem_Icc, mem_union, mem_ofPred_eq, ← abs_le]
    exact ⟨fun ht ↦ (le_or_gt |t| ε).elim Or.inl fun h ↦ Or.inr ⟨h, ht⟩,
      fun h ↦ h.elim (fun ht ↦ ht.trans hε₂.le) And.right⟩
  have hd : Disjoint (Icc (-ε) ε) {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} :=
    disjoint_left.2 fun t ht ht' ↦ (abs_le.2 ht).not_gt ht'.1
  have hI_split : ∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
        K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) =
      (∫ t in Icc (-ε) ε, K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) +
        ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
          K t • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
    rw [hu, setIntegral_union hd (measurableSet_circleTrunc ε)
      (hK_int.mono_set (hu ▸ subset_union_left)) (hK_int.mono_set (hu ▸ subset_union_right))]
  rw [hLx.circleConjugate_eq, circleConjugateTruncated_eq_hilbertTruncated_add_sub hf1 hx hε₀ hε₂]
  rw [hI_split]
  abel

private theorem eLpNorm_circleConjugateTruncated_sub_le (hp_top : p ≠ ∞)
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
  have hK_meas := aestronglyMeasurable_cot_sub_inv_Icc hf.aestronglyMeasurable ε
  calc eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
          p AddCircle.haarAddCircle
      = eLpNorm (fun x : ℝ ↦ circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) -
          circleConjugate f (x : AddCircle (1 : ℝ)))
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
        (eLpNorm_comp_measurePreserving
          ((aestronglyMeasurable_circleConjugateTruncated hf.aestronglyMeasurable ε).sub hmeas)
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
    _ ≤ eLpNorm ((fun x ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| < max 2 ε⁻¹},
            (π * t)⁻¹ • g (x - t)) - hilbertTransform g) p volume +
        ENNReal.ofReal (π / 4) * eLpNorm f p AddCircle.haarAddCircle * volume (Icc (-ε) ε) := by
        gcongr
        · refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [Pi.sub_apply, hilbertTruncated_indicator_Ioo_eq_annular hx (le_max_left 2 ε⁻¹)]
        · exact (eLpNorm_comp_measurePreserving hK_meas measurePreserving_mk_Ioo).trans_le
            (eLpNorm_cot_sub_inv_Icc_le hp hp_top hε₂.le hf)

private theorem circleConjugate_spec :
    (∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x) ∧
      MemLp (circleConjugate f) p AddCircle.haarAddCircle ∧
      Tendsto (fun ε ↦ eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
        p AddCircle.haarAddCircle) (𝓝[>] 0) (𝓝 0) := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨.of_forall fun x ↦ ?_,
      by rw [Subsingleton.elim (circleConjugate f) 0]; exact MemLp.zero,
      tendsto_const_nhds.congr fun ε ↦ by
        rw [Subsingleton.elim (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x) 0,
          eLpNorm_zero]⟩
    rw [Subsingleton.elim f 0, circleConjugate_zero]
    exact hasCircleConjugateAt_zero x
  obtain ⟨_, hp_lt⟩ := (hB.cubeBound hA).one_lt_and_lt_top hp
  have hp_top : p ≠ ∞ := hp_lt.ne
  let g : ℝ → X := (Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))
  have hg : MemLp g p volume := memLp_indicator_Ioo_comp_coe hf
  have hae : ∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
    (measurePreserving_coe_equivIco_Ioo.quasiMeasurePreserving.ae
      (ae_hasCircleConjugateAt_Ioo_of_randomBound hp hA hB hf)).mono fun x hx ↦ by
      rw [AddCircle.coe_equivIco] at hx; exact hasCircleConjugateAt_circleConjugate_iff.2 ⟨_, hx⟩
  have hmeas : AEStronglyMeasurable (circleConjugate f) AddCircle.haarAddCircle :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (fun ε ↦ aestronglyMeasurable_circleConjugateTruncated hf.aestronglyMeasurable ε)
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
        eLpNorm_circleConjugateTruncated_sub_le hp hA hB hf hp_top hmeas hε.1 hε.2)
  have hmem : MemLp (circleConjugate f) p AddCircle.haarAddCircle := by
    obtain ⟨ε, hε_err, hε_Ioo⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 ?_
    rw [show circleConjugate f =
        circleConjugateTruncated f ε - (circleConjugateTruncated f ε - circleConjugate f) by
      ext x; simp]
    exact (eLpNorm_sub_le hp).trans_lt (ENNReal.add_lt_top.2
      ⟨eLpNorm_circleConjugateTruncated_lt_top hp hp_top hε_Ioo.1 hf,
        hε_err.trans ENNReal.one_lt_top⟩)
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
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact Subsingleton.elim _ _
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  have hcf := memLp_circleConjugate_of_randomBound hp hA hB hf
  have hc1 : Integrable (circleConjugate f) AddCircle.haarAddCircle := hcf.integrable hp
  have hlim₁ : Tendsto (fun ε ↦ AddCircle.fourierCoeff (circleConjugateTruncated f ε) m)
      (𝓝[>] 0) (𝓝 (AddCircle.fourierCoeff (circleConjugate f) m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp
        (tendsto_eLpNorm_circleConjugateTruncated_sub_of_randomBound hp hA hB hf))
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    obtain ⟨_, hp_lt⟩ := (hB.cubeBound hA).one_lt_and_lt_top hp
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hεp : MemLp (circleConjugateTruncated f ε) p AddCircle.haarAddCircle :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
        (eLpNorm_circleConjugateTruncated_lt_top hp hp_lt.ne hε hf)
    have hε1 : Integrable (circleConjugateTruncated f ε) AddCircle.haarAddCircle :=
      hεp.integrable hp
    have hsub := eNorm_fourierCoeff_le_eLpNorm_one
      (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x) m
    rw [TauCeti.fourierCoeff_sub hε1 hc1] at hsub
    have htop : eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
        p AddCircle.haarAddCircle ≠ ∞ :=
      (hεp.sub hcf).eLpNorm_lt_top.ne
    have hle := hsub.trans (eLpNorm_le_eLpNorm_of_exponent_le hp)
    simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono htop hle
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

/-- **Inversion of the conjugate function, UMD spaces.** For `f ∈ Lᵖ(AddCircle 1; X)` with values
in a complex Banach space having finite randomized UMD constants at `p ≥ 1`,
`(f~)~ = -f + c₀(f)` almost everywhere. -/
theorem circleConjugate_circleConjugate_ae_eq_of_randomBound :
    circleConjugate (circleConjugate f) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ -f x + AddCircle.fourierCoeff f 0 := by
  have hcf := memLp_circleConjugate_of_randomBound hp hA hB hf
  have hccf := memLp_circleConjugate_of_randomBound hp hA hB hcf
  have hf1 : Integrable f AddCircle.haarAddCircle := hf.integrable hp
  refine (hccf.integrable hp).ae_eq_of_forall_fourierCoeff_eq
    (hf1.neg.add (integrable_const _)) fun m ↦ ?_
  have hsum : (fun x : AddCircle (1 : ℝ) ↦ -f x + AddCircle.fourierCoeff f 0) =
      (-f) + fun _ ↦ AddCircle.fourierCoeff f 0 := rfl
  have hneg : AddCircle.fourierCoeff (-f) m = -AddCircle.fourierCoeff f m := by
    have := AddCircle.fourierCoeff_const_smul f (-1 : ℂ) m
    simpa using this
  rw [fourierCoeff_circleConjugate_of_randomBound hp hA hB hcf m,
    fourierCoeff_circleConjugate_of_randomBound hp hA hB hf m, smul_smul, hsum,
    AddCircle.fourierCoeff_add hf1.neg (integrable_const _), Pi.add_apply, hneg,
    AddCircle.fourierCoeff_const]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [Int.sign_eq_neg_one_of_neg hm]; simp [hm.ne]
  · simp [TauCeti.fourierCoeff_zero_eq_integral]
  · rw [Int.sign_eq_one_of_pos hm]; simp [hm.ne']

end UMDComplex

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

/-- **Inversion of the conjugate function.** For `f ∈ Lᵖ(AddCircle 1; H)`, `1 < p ≤ ∞`, with
values in a complex Hilbert space, `(f~)~ = -f + c₀(f)` almost everywhere. -/
theorem circleConjugate_circleConjugate_ae_eq [CompleteSpace H] (hp : 1 < p)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    circleConjugate (circleConjugate f) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ -f x + AddCircle.fourierCoeff f 0 := by
  wlog hp_top : p ≠ ∞ generalizing p
  · obtain rfl := not_ne_iff.1 hp_top
    exact this ENNReal.one_lt_two (hf.mono_exponent le_top) ENNReal.ofNat_ne_top
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := ℂ) (E := H) hp hp_top
  exact circleConjugate_circleConjugate_ae_eq_of_randomBound hp.le
    (hC.real.randomBound hp.le hp_top false) (hC.real.randomBound hp.le hp_top true) hf

end ComplexHilbert

end TauCeti
