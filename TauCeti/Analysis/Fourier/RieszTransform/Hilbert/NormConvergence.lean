/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.AnnularIntegral
public import TauCeti.Analysis.Fourier.Multiplier.Extension
public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Normed.Module.UMD.ChangeExponent.Basic
import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.InterpolationConvergence
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# Norm convergence of annular Hilbert integrals

On a complex UMD space, the annular Hilbert integrals converge in Bochner `Lᵖ`, for
`1 < p < ∞`, as the inner and outer cutoffs tend independently to zero and infinity.
Their limit is the bounded realization of the symbol `-i sign ξ`.

On inverse Fourier tests, uniform convergence and a bound at a smaller exponent give
norm convergence by interpolation. Uniform bounds for the truncations then extend this
convergence from Schwartz functions to every input in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.1–5.2.
-/

public noncomputable section

open Filter FourierTransform MeasureTheory Set Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap Convolution

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private theorem eventually_eLpNorm_hilbertKernel_fourierInv_sub_le
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (hC : UMD.CubeBound ℝ X (.ofReal q) C)
    {a : ℝ → X} (ha : Integrable a) (haq : MemLp (𝓕⁻ a) (.ofReal q) volume) :
    ∀ᶠ u : ℝ × ℝ in 𝓝[>] 0 ×ˢ atTop, eLpNorm
      ((fun x ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
        (Real.pi * t)⁻¹ • 𝓕⁻ a (x - t)) -
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) (.ofReal q) volume ≤
      (ENNReal.ofReal (8 / Real.pi * (Real.log 2 * (C * C : ℝ≥0) + 3)) + 2 * (C * C)) *
        eLpNorm (𝓕⁻ a) (.ofReal q) volume := by
  have hq1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hq1⟩
  have hA := hC.randomBound hq1 ENNReal.ofReal_ne_top false
  have hB := hC.randomBound hq1 ENNReal.ofReal_ne_top true
  have hH := fourierMultiplierBound_hilbert_two_mul_of_randomBound hA hB ENNReal.ofReal_ne_top
  have hHa := hH.memLp_and_eLpNorm_le ha haq
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at hHa
  let T (u : ℝ × ℝ) (x : ℝ) := ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
    (Real.pi * t)⁻¹ • 𝓕⁻ a (x - t)
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
    (eventually_ge_atTop (1 : ℝ))] with u hu
  have ht := memLp_and_eLpNorm_integral_hilbertKernel_le_of_randomBound hA hB
    ENNReal.ofReal_ne_top hu.1.1 (hu.1.2.le.trans hu.2) (haq.toLp (𝓕⁻ a))
  have heq : T u =ᵐ[volume] fun x ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
      (Real.pi * t)⁻¹ • (haq.toLp (𝓕⁻ a)) (x - t) := by
    apply Eventually.of_forall
    intro x
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
        haq.coeFn_toLp.symm)] with t ht
    simpa only [Function.comp_apply] using congrArg (fun z : X ↦ (Real.pi * t)⁻¹ • z) ht
  rw [← eLpNorm_congr_ae heq, eLpNorm_congr_ae haq.coeFn_toLp] at ht
  exact (eLpNorm_sub_le hq1).trans ((add_le_add ht.2 hHa.2).trans_eq (add_mul _ _ _).symm)

/-- On inverse Fourier tests belonging to `L^q`, a real-sign UMD bound at `q` gives
norm convergence of the independently truncated Hilbert integrals at every finite `p > q`.
No separate `Lᵖ` hypothesis on the inverse Fourier transform is required. -/
theorem tendsto_eLpNorm_integral_hilbertKernel_fourierInv_sub
    {q p : ℝ} (hq : 1 ≤ q) (hqp : q < p) {C : ℝ≥0}
    (hC : UMD.CubeBound ℝ X (.ofReal q) C) {a : ℝ → X} (ha : Integrable a)
    (haq : MemLp (𝓕⁻ a) (.ofReal q) volume) :
    Tendsto (fun u : ℝ × ℝ ↦ eLpNorm
      ((fun x ↦ ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
        (Real.pi * t)⁻¹ • 𝓕⁻ a (x - t)) -
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) (.ofReal p) volume)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  let H := 𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)
  let T (u : ℝ × ℝ) (x : ℝ) := ∫ t in {t : ℝ | u.1 ≤ |t| ∧ |t| ≤ u.2},
    (Real.pi * t)⁻¹ • 𝓕⁻ a (x - t)
  have hb := eventually_eLpNorm_hilbertKernel_fourierInv_sub_le hq hC ha haq
  have hH : Integrable (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ) :=
    ha.smul_of_top_right (memLp_rieszSymbol (1 : ℝ) volume)
  have htop : Tendsto (fun u ↦ eLpNorm (T u - H) ∞ volume)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have hm : ∀ᶠ u in 𝓝[>] 0 ×ˢ atTop, AEStronglyMeasurable (T u) volume := by
      filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
      have hka : Integrable (fun ξ ↦ 𝓕 (truncatedHilbertKernel u.1 u.2) ξ • a ξ) :=
        ha.bdd_smul 2 (integrable_truncatedHilbertKernel hu).continuous_fourier.aestronglyMeasurable
          (.of_forall (norm_fourier_truncatedHilbertKernel_le (R := u.2) hu))
      simpa only [T, integral_hilbertKernel_fourierInv_eq hu ha] using
        hka.continuous_fourierInv.aestronglyMeasurable
    simpa only [Measure.restrict_univ] using
      tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn (μ := volume) (K := univ) MeasurableSet.univ
        (by simpa only [Measure.restrict_univ] using hm)
        (by simpa only [Measure.restrict_univ] using hH.continuous_fourierInv.aestronglyMeasurable)
        (tendstoUniformly_integral_hilbertKernel_fourierInv ha).tendstoUniformlyOn
  have hθ : 1 - q / p ∈ Icc (0 : ℝ) 1 :=
    ⟨by have := (div_lt_one (by linarith : 0 < p)).2 hqp; linarith,
      by have := div_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ p); linarith⟩
  have hexp : (ENNReal.ofReal p)⁻¹ = ENNReal.ofReal (1 - (1 - q / p)) *
      (ENNReal.ofReal q)⁻¹ + ENNReal.ofReal (1 - q / p) * (∞ : ℝ≥0∞)⁻¹ := by
    simp only [ENNReal.inv_top, mul_zero, add_zero, sub_sub_cancel]
    rw [← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p),
      ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < q),
      ← ENNReal.ofReal_mul (div_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ p))]
    congr 1
    field_simp
  exact tendsto_eLpNorm_of_eventually_le_of_tendsto_eLpNorm
    ⟨by have := (div_lt_one (by linarith : 0 < p)).2 hqp; linarith, hθ.2⟩
    hexp (by finiteness) hb htop

private theorem tendsto_hilbertAnnularIntegralLp_schwartz
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ} (hq : 1 ≤ q) (hqp : q < p.toReal)
    (hp_top : p ≠ ∞) {C : ℝ≥0} (hC : UMD.CubeBound ℝ X (.ofReal q) C)
    (H : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ))
    (hH : ∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (H (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) (f : 𝓢(ℝ, X)) :
    Tendsto (fun u : ℝ × ℝ ↦ hilbertAnnularIntegralLp p u.1 u.2 (f.toLp p volume))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (H (f.toLp p volume))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hF : 𝓕⁻ (𝓕 (f : ℝ → X)) = f := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
  have hfp : MemLp (𝓕⁻ (𝓕 (f : ℝ → X))) p volume := by
    rw [hF]; exact f.memLp p hp0 volume
  have hinput : hfp.toLp (𝓕⁻ (𝓕 (f : ℝ → X))) = f.toLp p volume := by
    apply Lp.ext
    exact (hfp.coeFn_toLp.trans (.of_forall fun x ↦ congrFun hF x)).trans
      (f.coeFn_toLp hp0 volume).symm
  have hHa := hH _ (by simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable) hfp
  rw [hinput] at hHa
  have ht := tendsto_eLpNorm_integral_hilbertKernel_fourierInv_sub hq hqp hC
    (a := 𝓕 (f : ℝ → X)) (by simpa only [← SchwartzMap.fourier_coe] using (𝓕 f).integrable)
    (by rw [hF]; exact f.memLp _ (ENNReal.ofReal_pos.mpr (by linarith)).ne' volume)
  rw [ENNReal.ofReal_toReal hp_top] at ht
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  apply ht.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
  have hTu := hilbertAnnularIntegralLp_ae_eq p (R := u.2) hu hfp
  rw [hinput] at hTu
  exact (eLpNorm_congr_ae (hTu.sub hHa)).symm

end TauCeti

namespace ContinuousLinearMap

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a complex UMD space, every bounded realization of the Hilbert symbol is the strong
limit of the annular Hilbert integrals as the cutoffs tend independently to zero and infinity. -/
theorem tendsto_hilbertAnnularIntegralLp_of_fourier
    (H : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ))
    (hp : 1 < p) (hp_top : p ≠ ∞) {C : ℝ≥0} (hC : TauCeti.UMD.CubeBound ℝ X p C)
    (hH : ∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      (H (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
        𝓕⁻ (fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ • a ξ))
    (f : Lp X p (volume : Measure ℝ)) :
    Tendsto (fun u : ℝ × ℝ ↦ TauCeti.hilbertAnnularIntegralLp p u.1 u.2 f)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (H f)) := by
  have hpr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hCr : TauCeti.UMD.CubeBound ℝ X (.ofReal p.toReal) C := by
    simpa only [ENNReal.ofReal_toReal hp_top] using hC
  have hCq := hCr.change_exponent hpr.le (by linarith : 1 < (p.toReal + 1) / 2)
  refine tendsto_apply_of_dense
    (D := Set.range (SchwartzMap.toLpCLM ℝ X p volume)) (SchwartzMap.denseRange_toLpCLM hp_top)
    (f := fun u : ℝ × ℝ ↦ TauCeti.hilbertAnnularIntegralLp p u.1 u.2) (g := H)
    (C := 8 / Real.pi * (Real.log 2 * (C * C : ℝ≥0) + 3)) ?_ ?_ f
  · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      (eventually_ge_atTop (1 : ℝ))] with u hu
    exact TauCeti.norm_hilbertAnnularIntegralLp_le_of_randomBound p
      (hC.randomBound hp.le hp_top false) (hC.randomBound hp.le hp_top true)
      hp_top hu.1.1 (hu.1.2.le.trans hu.2)
  · rintro _ ⟨g, rfl⟩
    exact TauCeti.tendsto_hilbertAnnularIntegralLp_schwartz
      (by linarith : 1 ≤ (p.toReal + 1) / 2) (by linarith : (p.toReal + 1) / 2 < p.toReal)
      hp_top hCq H hH g

end ContinuousLinearMap

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Finite upper and lower real-sign randomized martingale bounds yield a Hilbert operator
with norm at most twice their product. Its annular integrals converge in `Lᵖ` for every
input, with the two cutoffs varying independently. Its full inverse Fourier core formula
fixes both the sign and the normalization. -/
theorem exists_hilbertTransform_tendsto_annularIntegralLp
    (hp : 1 < p) (hp_top : p ≠ ∞) {A B : ℝ≥0}
    (hA : UMD.RandomBound X false p A) (hB : UMD.RandomBound X true p B) :
    ∃ H : Lp X p (volume : Measure ℝ) →L[ℂ] Lp X p (volume : Measure ℝ),
      ‖H‖ ≤ (2 * (A * B) : ℝ≥0) ∧
      (∀ (a : ℝ → X) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
        (H (hap.toLp (𝓕⁻ a)) : ℝ → X) =ᵐ[volume]
          𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • a ξ)) ∧
      ∀ f : Lp X p (volume : Measure ℝ), Tendsto (fun u : ℝ × ℝ ↦ eLpNorm
        ((fun x ↦ ∫ t in {t : ℝ | u.1 < |t| ∧ |t| < u.2},
          (Real.pi * t)⁻¹ • f (x - t)) - (H f : ℝ → X)) p volume)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  have h := fourierMultiplierBound_hilbert_two_mul_of_randomBound hA hB hp_top
  obtain ⟨H, hnorm, hH, _⟩ := exists_fourierMultiplier_extension hp_top
    (fun _ ha _ ↦ h.isFourierSymbol.integrable_apply ha)
    (fun _ ha hap ↦ (h.memLp_and_eLpNorm_le ha hap).2)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at hH
  refine ⟨H, hnorm, hH, fun f ↦ ?_⟩
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (H.tendsto_hilbertAnnularIntegralLp_of_fourier hp hp_top (hB.cubeBound hA) hH f)
  apply ht.congr'
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with u hu
  have heq := hilbertAnnularIntegralLp_ae_eq_strict p (R := u.2) hu (Lp.memLp f)
  simp only [Lp.toLp_coeFn] at heq
  exact eLpNorm_congr_ae (heq.sub Filter.EventuallyEq.rfl)

end TauCeti
