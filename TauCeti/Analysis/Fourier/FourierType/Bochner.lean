/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Interpolating Fourier operators on a Bochner couple

For finite source exponents, Fourier extensions on two fibres of a Banach couple agree
on the intersection of the two source spaces, even though a common function need not be
integrable in either fibre. In the Banach sum of the fibres, each extension is the limit
in measure of the Fourier integrals of the same finite-measure cutoffs. This also identifies
the transform of an integrable sum whose two summands need not be integrable.

Applying `ComplexMethodSpace.map` to these compatible operators and precomposing with
`lpToBochnerComplexMethod` gives an operator from `Lᵖ([X₀, X₁]θ)` to
`[L^{q₀}(X₀), L^{q₁}(X₁)]θ` with the geometric mean bound
(`TauCeti.CompatibleCouple.exists_fourier_bochnerComplexMethod`). To deduce a Fourier
bound on the interpolated fibre one still needs the isometric identification of this
target with `L^q([X₀, X₁]θ)` at the interpolated exponent `q`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4, interpolation of Fourier type.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 5.1.2, complex interpolation of Bochner spaces.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

section Cutoff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Given a bounded Fourier extension on `Lᵖ` with finite `p`, the Fourier integrals of
finite-measure cutoffs converge in measure to the extension, also after mapping the fibre
into a common Banach space by `J`. The sets need only eventually contain almost every point. -/
theorem ContinuousLinearMap.tendstoInMeasure_fourier_indicator_compLp
    (U : Lp X p (volume : Measure V) →L[ℂ] Lp X q (volume : Measure V))
    (hU : ∀ f : Lp X p (volume : Measure V), Integrable (f : V → X) →
      (U f : V → X) =ᵐ[volume] 𝓕 (f : V → X))
    (hp : p ≠ ∞) (J : X →L[ℂ] Y) (f : Lp X p (volume : Measure V))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {s : ι → Set V}
    (hs : ∀ i, MeasurableSet (s i)) (hfin : ∀ i, volume (s i) ≠ ∞)
    (hex : ∀ᵐ x, ∀ᶠ i in l, x ∈ s i) :
    TendstoInMeasure volume (fun i ↦ 𝓕 ((s i).indicator (J.compLp f : V → Y))) l
      (J.compLp (U f)) := by
  have hm (i : ι) := (Lp.memLp f).indicator (hs i).nullMeasurableSet
  have ht := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le (v := f) (l := l) hp hm
    EventuallyEq.rfl (fun i ↦ .of_forall fun x ↦ norm_indicator_le_norm_self _ _)
    (hex.mono fun x hx ↦ tendsto_const_nhds.congr' (hx.mono fun i hi ↦
      (indicator_of_mem hi _).symm))
  have h := tendstoInMeasure_of_tendsto_Lp ((U.continuous.tendsto f).comp ht)
  refine (h.uniformContinuous_comp J.uniformContinuous).congr (fun i ↦ ?_)
    (J.coeFn_compLp' (U f)).symm
  have hi := (integrableOn_Lp_of_measure_ne_top f Fact.out (hfin i)).integrable_indicator (hs i)
  have he := (hm i).coeFn_toLp
  have hJ : (fun x ↦ J (((hm i).toLp _ : V → X) x)) =ᵐ[volume]
      (s i).indicator (J.compLp f : V → Y) := by
    filter_upwards [he, J.coeFn_compLp f] with x hx hJx
    rw [hx]
    by_cases hxi : x ∈ s i <;> simp [hxi, hJx]
  have hint := hi.congr he.symm
  filter_upwards [hU _ hint] with ξ hξ
  exact (congrArg J hξ).trans ((J.fourier_comp hint ξ).symm.trans (Real.fourier_congr_ae hJ ξ))

end Cutoff

namespace TauCeti

variable {X₀ X₁ : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  {p₀ p₁ q₀ q₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
  {U₀ : Lp X₀ p₀ (volume : Measure V) →L[ℂ] Lp X₀ q₀ (volume : Measure V)}
  {U₁ : Lp X₁ p₁ (volume : Measure V) →L[ℂ] Lp X₁ q₁ (volume : Measure V)}
  (hU₀ : ∀ f : Lp X₀ p₀ (volume : Measure V), Integrable (f : V → X₀) →
    (U₀ f : V → X₀) =ᵐ[volume] 𝓕 (f : V → X₀))
  (hU₁ : ∀ f : Lp X₁ p₁ (volume : Measure V), Integrable (f : V → X₁) →
    (U₁ f : V → X₁) =ᵐ[volume] 𝓕 (f : V → X₁))
  (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞)

section Compatibility

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (J₀ : X₀ →L[ℂ] Y) (J₁ : X₁ →L[ℂ] Y)
  {f₀ : Lp X₀ p₀ (volume : Measure V)} {f₁ : Lp X₁ p₁ (volume : Measure V)}

include hU₀ hU₁ hp₀ hp₁

/-- **Compatibility of Fourier extensions.** When two functions agree in a common Banach
space, their Fourier extensions agree there too. Neither function has to be integrable. -/
theorem compLp_fourier_ae_eq_of_compLp_ae_eq
    (he : ⇑(J₀.compLp f₀) =ᵐ[volume] ⇑(J₁.compLp f₁)) :
    ⇑(J₀.compLp (U₀ f₀)) =ᵐ[volume] ⇑(J₁.compLp (U₁ f₁)) := by
  have hex : ∀ᵐ x : V, ∀ᶠ n in atTop, x ∈ spanningSets volume n :=
    .of_forall (eventually_mem_spanningSets volume)
  have hfin (n : ℕ) := (measure_spanningSets_lt_top (volume : Measure V) n).ne
  refine tendstoInMeasure_ae_unique
    (U₀.tendstoInMeasure_fourier_indicator_compLp hU₀ hp₀ J₀ f₀
      (measurableSet_spanningSets _) hfin hex)
    ((U₁.tendstoInMeasure_fourier_indicator_compLp hU₁ hp₁ J₁ f₁
      (measurableSet_spanningSets _) hfin hex).congr_left fun n ↦ ?_)
  exact .of_forall (Real.fourier_congr_ae
    ((ae_eq_restrict_iff_indicator_ae_eq (measurableSet_spanningSets _ n)).1
      (ae_restrict_of_ae he.symm)))

/-- If the sum in a common Banach space is integrable, the sum of the two Fourier
extensions represents its Fourier integral, even for nonintegrable summands. -/
theorem compLp_fourier_add_ae_eq_fourier {g : V → Y} (hg : Integrable g)
    (he : ⇑(J₀.compLp f₀) + ⇑(J₁.compLp f₁) =ᵐ[volume] g) :
    ⇑(J₀.compLp (U₀ f₀)) + ⇑(J₁.compLp (U₁ f₁)) =ᵐ[volume] 𝓕 g := by
  have hex : ∀ᵐ x : V, ∀ᶠ n in atTop, x ∈ spanningSets volume n :=
    .of_forall (eventually_mem_spanningSets volume)
  have hs := measurableSet_spanningSets (volume : Measure V)
  have hfin (n : ℕ) := (measure_spanningSets_lt_top (volume : Measure V) n).ne
  have ht := (U₀.tendstoInMeasure_fourier_indicator_compLp hU₀ hp₀ J₀ f₀ hs hfin hex).add
    (U₁.tendstoInMeasure_fourier_indicator_compLp hU₁ hp₁ J₁ f₁ hs hfin hex)
  have heq (n : ℕ) : 𝓕 ((spanningSets volume n).indicator g) =
      𝓕 ((spanningSets volume n).indicator ⇑(J₀.compLp f₀)) +
      𝓕 ((spanningSets volume n).indicator ⇑(J₁.compLp f₁)) := by
    rw [funext (Real.fourier_congr_ae
      ((ae_eq_restrict_iff_indicator_ae_eq (hs n)).1 (ae_restrict_of_ae he.symm))),
      Set.indicator_add']
    exact Integrable.fourier_add
      ((integrableOn_Lp_of_measure_ne_top _ Fact.out (hfin n)).integrable_indicator (hs n))
      ((integrableOn_Lp_of_measure_ne_top _ Fact.out (hfin n)).integrable_indicator (hs n))
  obtain ⟨k, hk, hlim⟩ := ht.exists_seq_tendsto_ae
  have hu := hg.tendstoUniformly_fourier_indicator hs hex
  filter_upwards [hlim] with ξ hξ
  exact tendsto_nhds_unique hξ (((hu.tendsto_at ξ).comp hk.tendsto_atTop).congr
    fun n ↦ congrFun (heq (k n)) ξ)

end Compatibility

namespace CompatibleCouple

open ComplexMethodSpace

variable {W : Type*}
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple ℂ X₀ X₁ W)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A₀ A₁ : ℝ≥0} {θ : ℝ}

-- Evaluate the sum map on a decomposition of an integrable input. The decomposition
-- lives in the Bochner couple, so integrability is only available after embedding.
include hU₀ hU₁ hp₀ hp₁ in
private theorem fourier_sumLift_ae_eq
    {T₁ : bochnerUpperEndpoint ℂ X₁ p₁ (volume : Measure V) →L[ℂ]
      bochnerUpperEndpoint ℂ X₁ q₁ (volume : Measure V)}
    (hT₁ : ∀ x, (T₁ x : Lp X₁ q₁ volume) = U₁ x)
    (hc : ∀ x : (C.bochnerCouple p₀ p₁ (volume : Measure V)).inter,
      ((C.bochnerCouple q₀ q₁ volume).fstToSum.comp U₀)
        ((C.bochnerCouple p₀ p₁ volume).interFst x) =
      ((C.bochnerCouple q₀ q₁ volume).sndToSum.comp T₁)
        ((C.bochnerCouple p₀ p₁ volume).interSnd x))
    {f : Lp (C.ComplexMethodSpace θ) p (volume : Measure V)}
    (hf : Integrable (f : V → C.ComplexMethodSpace θ))
    (u : (C.bochnerCouple p₀ p₁ (volume : Measure V)).SumSpace)
    (hu : (C.bochnerCouple p₀ p₁ volume).sumSpaceEmbed u =
      L1AddLinfty.ofLp (ComplexMethodSpace.toSum.compLp f)) :
    let D := C.bochnerCouple q₀ q₁ (volume : Measure V)
    ⇑(L1AddLinfty.toAEEqFun ℂ (D.sumSpaceEmbed ((C.bochnerCouple p₀ p₁ volume).sumLift
      (D.fstToSum.comp U₀) (D.sndToSum.comp T₁) hc u))) =ᵐ[volume]
      fun ξ ↦ ComplexMethodSpace.toSum (𝓕 (f : V → C.ComplexMethodSpace θ) ξ) := by
  intro D
  obtain ⟨f₀, f₁, rfl⟩ := (C.bochnerCouple p₀ p₁ volume).exists_fstToSum_add_sndToSum_eq u
  have he := congrArg (L1AddLinfty.toAEEqFun ℂ) hu
  simp only [map_add, sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum,
    bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply, L1AddLinfty.toAEEqFun_ofLp] at he
  have hsum := (AEEqFun.coeFn_add _ _).symm.trans (AEEqFun.ext_iff.mp he)
  rw [map_add, sumLift_fstToSum, sumLift_sndToSum]
  simp only [D, ContinuousLinearMap.comp_apply, map_add, sumSpaceEmbed_fstToSum,
    sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply,
    hT₁, L1AddLinfty.toAEEqFun_ofLp]
  let J : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace := ComplexMethodSpace.toSum
  have hadd := compLp_fourier_add_ae_eq_fourier hU₀ hU₁ hp₀ hp₁ C.fstToSum C.sndToSum
    (f₀ := f₀) (f₁ := f₁.val) (J.integrable_comp hf) (hsum.trans (J.coeFn_compLp' f))
  exact (AEEqFun.coeFn_add _ _).trans (hadd.trans (.of_forall (J.fourier_comp hf)))

/-- **Interpolation of Fourier extensions on a Bochner couple.** For finite source
exponents the Fourier transform maps `Lᵖ([X₀, X₁]θ)` boundedly into the complex interpolation
space of the target couple, with the geometric mean of the endpoint bounds. The image of
each integrable input agrees with its Fourier integral in `X₀ + X₁`. Either target exponent
may be infinite. -/
theorem exists_fourier_bochnerComplexMethod
    (h₀ : FourierBound X₀ V p₀ q₀ A₀) (h₁ : FourierBound X₁ V p₁ q₁ A₁)
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    let D := C.bochnerCouple q₀ q₁ (volume : Measure V)
    ∃ T : Lp (C.ComplexMethodSpace θ) p (volume : Measure V) →L[ℂ] D.ComplexMethodSpace θ,
      ‖T‖ ≤ (A₀ : ℝ) ^ (1 - θ) * (A₁ : ℝ) ^ θ ∧
      ∀ f : Lp (C.ComplexMethodSpace θ) p (volume : Measure V),
        Integrable (f : V → C.ComplexMethodSpace θ) →
        ⇑(L1AddLinfty.toAEEqFun ℂ (D.sumSpaceEmbed (ComplexMethodSpace.toSum (T f)))) =ᵐ[volume]
          fun ξ ↦ ComplexMethodSpace.toSum (𝓕 (f : V → C.ComplexMethodSpace θ) ξ) := by
  intro D
  let B := C.bochnerCouple p₀ p₁ (volume : Measure V)
  obtain ⟨U₀, hA₀, hU₀⟩ := fourierBound_iff.mp h₀
  obtain ⟨U₁, hA₁, hU₁⟩ := fourierBound_iff.mp h₁
  let T₁ := (U₁.comp (bochnerUpperEndpoint ℂ X₁ p₁ volume).subtypeL).codRestrict
    (bochnerUpperEndpoint ℂ X₁ q₁ volume) (fun _ ↦ by
      rw [bochnerUpperEndpoint_eq_top_of_sigmaFinite]
      exact Submodule.mem_top)
  have hT₁ (x : bochnerUpperEndpoint ℂ X₁ p₁ (volume : Measure V)) :
      (T₁ x : Lp X₁ q₁ volume) = U₁ x :=
    ContinuousLinearMap.coe_codRestrict_apply _ _ _ _
  have hc (x : B.inter) : D.fstToSum (U₀ (B.interFst x)) = D.sndToSum (T₁ (B.interSnd x)) := by
    have he := B.embed₀_interFst x
    rw [bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply, L1AddLinfty.ofLp_eq_ofLp_iff] at he
    apply D.sumSpace_ext
    rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_apply,
      bochnerCouple_embed₁_apply, hT₁, L1AddLinfty.ofLp_eq_ofLp_iff]
    exact compLp_fourier_ae_eq_of_compLp_ae_eq hU₀ hU₁ hp₀ hp₁ _ _ he
  have hp' : p ≠ ∞ := ((mem_uIcc_of_inv_eq hθ hp).2.trans_lt
    (sup_lt_iff.mpr ⟨hp₀.lt_top, hp₁.lt_top⟩)).ne
  refine ⟨(ComplexMethodSpace.map θ U₀ T₁ hc).comp (C.lpToBochnerComplexMethod hθ hp hp'),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f ↦ ?_), fun f hf ↦ ?_⟩
  · have hbound (x : bochnerUpperEndpoint ℂ X₁ p₁ (volume : Measure V)) :
        ‖T₁ x‖ ≤ (A₁ : ℝ) * ‖x‖ := by
      rw [← Submodule.norm_coe, hT₁]
      exact U₁.le_of_opNorm_le hA₁ x
    exact (norm_map_le U₀ T₁ hc hθ A₀.coe_nonneg A₁.coe_nonneg
      (U₀.le_of_opNorm_le hA₀) hbound _).trans
      (mul_le_mul_of_nonneg_left (C.norm_lpToBochnerComplexMethod_le hθ hp hp' f) (by positivity))
  · rw [ContinuousLinearMap.comp_apply, toSum_map]
    exact fourier_sumLift_ae_eq hU₀ hU₁ hp₀ hp₁ C hT₁ hc hf _
      (C.sumSpaceEmbed_toSum_lpToBochnerComplexMethod hθ hp hp' f)

end CompatibleCouple

end TauCeti
