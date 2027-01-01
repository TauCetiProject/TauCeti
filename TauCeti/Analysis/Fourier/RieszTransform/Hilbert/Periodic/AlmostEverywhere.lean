/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.PrincipalValue
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
import TauCeti.Analysis.Convolution.Commutator
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Truncation
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.AlmostEverywhere
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.DoubleTruncation
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Module.UMD.Hilbert.Basic
import TauCeti.Analysis.Normed.Module.UMD.L1
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Bounds
import TauCeti.MeasureTheory.Function.Lp.Integral.BoundedSmul
import TauCeti.MeasureTheory.Function.Lp.UnitAddCircle
import TauCeti.MeasureTheory.Function.LpSeminorm.Moment.Transfer
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Measure.AddCircle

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
Their difference is bounded (`Real.abs_cot_pi_mul_sub_inv_le`), so on `(-1/2, 1/2)` the circle
truncations of `f` differ from the line truncations of the localization `1_{(-1,1)} f` by an
absolutely convergent integral and a far-field tail over `|t| ≥ 1/2`. This yields a pointwise
transfer from the line Hilbert transform (`TauCeti.HasHilbertTransformAt.hasCircleConjugateAt`), and
almost everywhere existence and `Lᵖ` convergence follow from the corresponding results on the line
(`TauCeti.ae_hasHilbertTransformAt_of_randomBound` and
`TauCeti.tendsto_eLpNorm_integral_hilbertKernel_sub_hilbertTransform_of_randomBound`). Passing to
the limit in `MeasureTheory.Integrable.fourierCoeff_circleConjugateTruncated` using `L¹` convergence
and `TauCeti.hasCircleConjugateAt_fourier` yields the multiplier and inversion.

The measurability, `Lᵖ` membership, and Fourier coefficients of a single fixed truncation live in
`TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Truncation`.

## Main results

* `TauCeti.HasHilbertTransformAt.hasCircleConjugateAt`: pointwise transfer from the line Hilbert
  transform of the localization `1_{(-1,1)} (f ∘ coe)` to the circle conjugate function.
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

/-! ### Line-to-circle kernel comparison and pointwise transfer -/

private theorem integrableOn_cot_sub_inv_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle (1 : ℝ) → E} (hf : Integrable f AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ (Real.cot (π * t) - (π * t)⁻¹) •
      f (x - (t : AddCircle (1 : ℝ)))) (Icc (-(1 / 2)) (1 / 2)) := by
  have h := hf.integrableOn_comp_sub_coe_Icc x (-(1 / 2))
  norm_num at h
  exact h.bdd_smul (π / 4) (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cot_pi_mul_sub_inv_le (abs_le.2 ht))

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
  have h1 : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} = {t : ℝ | ε < |t|} ∩ Icc (-(1 / 2)) (1 / 2) := by
    ext t; simp [abs_le]
  have h2 : {t : ℝ | ε < |t| ∧ |t| < 1 / 2} = {t : ℝ | ε < |t|} ∩ Ioo (-(1 / 2)) (1 / 2) := by
    ext t; simp [abs_lt]
  have hae : {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2} =ᵐ[volume] {t : ℝ | ε < |t| ∧ |t| < 1 / 2} := by
    rw [h1, h2]; exact ae_eq_set_inter .rfl Ioo_ae_eq_Icc.symm
  rw [setIntegral_congr_set hae]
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
        ((memLp_one_iff_integrable.2 hf).indicator_Ioo_comp_coe (-1) 1) x hε₀)
  have hH : hilbertTruncated g ε x =
      (∫ t in s₀, (π * t)⁻¹ • g (x - t)) + ∫ t in far, (π * t)⁻¹ • g (x - t) :=
    hilbertTruncated_eq_integral_hilbertKernel_add hε₂.le hg_int
  have hadd : circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) =
      (∫ t in s, (π * t)⁻¹ • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) +
        ∫ t in s, (Real.cot (π * t) - (π * t)⁻¹) •
          f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))) := by
    rw [circleConjugateTruncated_def, ← integral_add hinv_s hdiff_s]
    exact setIntegral_congr_fun (measurableSet_Ioc.preimage continuous_abs.measurable) fun t _ ↦ by
      rw [← add_smul, add_sub_cancel]
  rw [hadd, setIntegral_inv_pi_mul_circleTrunc_eq hx, hH]
  abel

/-- **Pointwise transfer from the line Hilbert transform to the circle conjugate function.** If `f`
is integrable on `AddCircle 1`, `x ∈ (-1/2, 1/2)`, and the localized lift `1_{(-1, 1)} (f ∘ coe)`
has a line Hilbert transform `L` at `x`, then the circle conjugate function of `f` exists at `x`
and differs from `L` by the bounded-kernel integral over `[-1/2, 1/2]` minus the far-field line
tail over `|t| ≥ 1/2`. -/
theorem HasHilbertTransformAt.hasCircleConjugateAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : AddCircle (1 : ℝ) → E} {L : E} {x : ℝ}
    (hHx : HasHilbertTransformAt
      ((Ioo (-1 : ℝ) 1).indicator fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) L x)
    (hf : Integrable f AddCircle.haarAddCircle) (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasCircleConjugateAt f
      (L +
        (∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
          (Real.cot (π * t) - (π * t)⁻¹) •
            f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ)))) -
        ∫ t in {t : ℝ | 1 / 2 ≤ |t|},
          (π * t)⁻¹ • (Ioo (-1 : ℝ) 1).indicator
            (fun s : ℝ ↦ f (s : AddCircle (1 : ℝ))) (x - t))
      (x : AddCircle (1 : ℝ)) := by
  have hK_int := integrableOn_cot_sub_inv_Icc hf (x : AddCircle (1 : ℝ))
  have hK_lim : Tendsto (fun ε ↦ ∫ t in {t : ℝ | ε < |t| ∧ |t| ≤ 1 / 2},
        (Real.cot (π * t) - (π * t)⁻¹) • f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))
      (𝓝[>] 0) (𝓝 (∫ t in Icc (-(1 / 2) : ℝ) (1 / 2),
        (Real.cot (π * t) - (π * t)⁻¹) •
          f ((x : AddCircle (1 : ℝ)) - (t : AddCircle (1 : ℝ))))) := by
    refine (hK_int.tendsto_integral_sdiff_closedBall_nhdsGT (ξ := 0) (by simp)).congr fun ε ↦ ?_
    rw [Icc_sdiff_closedBall_eq_circleTrunc]
  refine hasCircleConjugateAt_iff.2
    ((((hasHilbertTransformAt_iff_tendsto.1 hHx).add hK_lim).sub tendsto_const_nhds).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact (circleConjugateTruncated_eq_hilbertTruncated_add_sub hf hx hε.1 hε.2).symm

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
  have hg : MemLp g p volume := hf.indicator_Ioo_comp_coe (-1) 1
  have hH : ∀ᵐ x : ℝ ∂volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2)),
      HasHilbertTransformAt g (hilbertTransform g x) x :=
    ae_restrict_of_ae (ae_hasHilbertTransformAt_of_randomBound hp hA hB hg)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hH] with x hx hHx
  exact hHx.hasCircleConjugateAt hf1 hx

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
  have hK_aem : AEStronglyMeasurable K (volume.restrict (Icc (-ε) ε)) :=
    (by fun_prop : Measurable K).aestronglyMeasurable
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) AddCircle.haarAddCircle := by
    have h := AddCircle.measurePreserving_mk_Ioo (T := 1) (-(1 / 2))
    rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, UnitAddCircle.volume_eq_haarAddCircle] at h
  have hK_meas := hK_aem.integral_smul_comp_sub_comp
    AddCircle.measurable_mk'.aemeasurable hf.aestronglyMeasurable
  calc eLpNorm (fun x ↦ circleConjugateTruncated f ε x - circleConjugate f x)
          p AddCircle.haarAddCircle
      = eLpNorm (fun x : ℝ ↦ circleConjugateTruncated f ε (x : AddCircle (1 : ℝ)) -
          circleConjugate f (x : AddCircle (1 : ℝ)))
          p (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) :=
        (eLpNorm_comp_measurePreserving
          ((aestronglyMeasurable_circleConjugateTruncated f ε).sub hmeas) hmp).symm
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
                (Real.abs_cot_pi_mul_sub_inv_le ((abs_le.2 ht).trans hε₂.le)))).trans_eq
              (setLIntegral_const _ _)
          refine (eLpNorm_comp_measurePreserving hK_meas hmp).trans_le
            ((hK_aem.eLpNorm_integral_smul_comp_sub_comp_le
              AddCircle.measurable_mk'.aemeasurable hp).trans ?_)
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
  have hg : MemLp g p volume := hf.indicator_Ioo_comp_coe (-1) 1
  have hmp_inv : MeasurePreserving
      (fun θ : AddCircle (1 : ℝ) ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) θ : ℝ))
      AddCircle.haarAddCircle (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2))) := by
    have h := AddCircle.measurePreserving_coe_equivIco_Ioo (T := 1) (-(1 / 2))
    rw [UnitAddCircle.volume_eq_haarAddCircle] at h
    exact ⟨h.measurable, h.map_eq.trans (by norm_num)⟩
  have hae : ∀ᵐ x ∂AddCircle.haarAddCircle, HasCircleConjugateAt f (circleConjugate f x) x :=
    (hmp_inv.quasiMeasurePreserving.ae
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
      (eventually_nhdsWithin_of_forall fun _ hε ↦
        (hf.integrable hp).memLp_circleConjugateTruncated hε)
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
      (eventually_nhdsWithin_of_forall fun _ hε ↦ hf1.memLp_circleConjugateTruncated hε)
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
    exact (hf1.fourierCoeff_circleConjugateTruncated hε m).symm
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
    TauCeti.fourierCoeff_sub (integrable_const _) hf1, AddCircle.fourierCoeff_const,
    ← Int.periodicHilbertSymbol_eq_neg_I_mul_sign]
  rcases eq_or_ne m 0 with rfl | hm
  · simp [TauCeti.fourierCoeff_zero_eq_integral]
  · simp [Int.periodicHilbertSymbol_mul_self hm, hm]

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

private theorem exists_randomBound_memLp_hilbert {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 F]
    {p : ℝ≥0∞} {f : AddCircle (1 : ℝ) → F} (hp : 1 < p)
    (hf : MemLp f p AddCircle.haarAddCircle) :
    ∃ (q : ℝ≥0∞) (A B : ℝ≥0), 1 ≤ q ∧ MemLp f q AddCircle.haarAddCircle ∧
      UMD.RandomBound F false q A ∧ UMD.RandomBound F true q B := by
  set q : ℝ≥0∞ := min p 2
  have hq : 1 < q := lt_min hp ENNReal.one_lt_two
  have hq_top : q ≠ ∞ := ((min_le_right p 2).trans_lt ENNReal.ofNat_lt_top).ne
  obtain ⟨C, hC⟩ := UMD.exists_cubeBound_hilbert (𝕜 := 𝕜) (E := F) hq hq_top
  exact ⟨q, _, _, hq.le, hf.mono_exponent (min_le_left p 2),
    hC.real.randomBound hq.le hq_top false, hC.real.randomBound hq.le hq_top true⟩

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
  obtain ⟨q, A, B, hq, hfq, hA, hB⟩ := exists_randomBound_memLp_hilbert 𝕜 hp hf
  exact ae_hasCircleConjugateAt_of_randomBound hq hA hB hfq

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
  obtain ⟨q, A, B, hq, hfq, hA, hB⟩ := exists_randomBound_memLp_hilbert 𝕜 hp hf
  exact circleConjugate_circleConjugate_ae_eq_of_randomBound hq hA hB hfq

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
  obtain ⟨q, A, B, hq, hfq, hA, hB⟩ := exists_randomBound_memLp_hilbert ℂ hp hf
  exact fourierCoeff_circleConjugate_of_randomBound hq hA hB hfq m

end ComplexHilbert

end TauCeti
