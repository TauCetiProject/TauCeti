/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Basic
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierType.Extension
import TauCeti.Analysis.Fourier.FourierType.SecondMean
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Fourier type of the complex interpolation space

Let `(X₀, X₁)` be a compatible couple of complex Banach spaces and `0 < θ < 1`. If `Xⱼ` has the
Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` with `pⱼ < ∞` (`TauCeti.FourierBound`), then
Calderón's complex interpolation space `[X₀, X₁]_θ` has the Fourier bound `A₀ ^ (1 - θ) A₁ ^ θ`
at `1 / p = (1 - θ) / p₀ + θ / p₁`, `1 / q = (1 - θ) / q₀ + θ / q₁`
(`TauCeti.CompatibleCouple.fourierBound_complexMethodSpace`). For conjugate exponents
`qⱼ = pⱼ'` with `pⱼ ≤ 2`, the space `[X₀, X₁]_θ` thus has Fourier type `p`. The corresponding
statement for the Lions–Peetre mean space is `TauCeti.CompatibleCouple.fourierBound_meanSpace`.

## The argument

The Fourier transforms on two fibres of a Banach couple agree on the intersection of the two
source spaces, even though a common function need not be integrable in either fibre: in the Banach
sum of the fibres both are its Fourier transform as a tempered distribution
(`TauCeti.FourierBound.compLp_fourierCLM_ae_eq_compLp_fourierCLM_iff`). For finite source exponents
each transform is also the limit in measure of the Fourier integrals of the same finite-measure
cutoffs. This identifies the transform of an integrable sum whose two summands need not be
integrable.

Applying `ComplexMethodSpace.map` to these compatible operators and precomposing with
`lpToBochnerComplexMethod` gives an operator from `Lᵖ([X₀, X₁]θ)` to
`[L^{q₀}(X₀), L^{q₁}(X₁)]θ` with the geometric mean bound
(`TauCeti.CompatibleCouple.exists_fourier_bochnerComplexMethod`). For `q < ∞` the target is
isometric to `L^q([X₀, X₁]θ)` by a map that keeps the underlying function
(`TauCeti.CompatibleCouple.bochnerComplexMethodEquiv`), and this gives the Fourier bound.

For `q = ∞`, that is `q₀ = q₁ = ∞`, a Fourier bound only depends on the scalar transform:
`‖𝓕 f ξ‖ ≤ ∫ ‖f‖ = 𝓕 ‖f‖ 0`, so a bound for `ℂ` is a bound for every fibre
(`TauCeti.FourierBound.of_complex_top`). The bounds of `X₀` and `X₁` restrict to `ℂ`, where they
are interpolated by the mean space of the couple `(ℂ, ℂ)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.4, interpolation of Fourier type.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 5.1.2, complex interpolation of Bochner spaces.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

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
  let U₀ := h₀.fourierCLM
  let U₁ := h₁.fourierCLM
  let T₁ := (U₁.comp (bochnerUpperEndpoint ℂ X₁ p₁ volume).subtypeL).codRestrict
    (bochnerUpperEndpoint ℂ X₁ q₁ volume) (fun _ ↦ by
      rw [bochnerUpperEndpoint_eq_top_of_sigmaFinite]
      exact Submodule.mem_top)
  have hT₁ (x : bochnerUpperEndpoint ℂ X₁ p₁ (volume : Measure V)) :
      (T₁ x : Lp X₁ q₁ volume) = U₁ x := by
    rw [ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
  have hc (x : B.inter) : D.fstToSum (U₀ (B.interFst x)) = D.sndToSum (T₁ (B.interSnd x)) := by
    have he := B.embed₀_interFst x
    rw [bochnerCouple_embed₀_apply, bochnerCouple_embed₁_apply, L1AddLinfty.ofLp_eq_ofLp_iff] at he
    apply D.sumSpace_ext
    rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, bochnerCouple_embed₀_apply,
      bochnerCouple_embed₁_apply, hT₁, L1AddLinfty.ofLp_eq_ofLp_iff]
    exact (h₀.compLp_fourierCLM_ae_eq_compLp_fourierCLM_iff h₁).2 he
  have hp' : p ≠ ∞ := ((mem_uIcc_of_inv_eq hθ hp).2.trans_lt
    (sup_lt_iff.mpr ⟨hp₀.lt_top, hp₁.lt_top⟩)).ne
  refine ⟨(ComplexMethodSpace.map θ U₀ T₁ hc).comp (C.lpToBochnerComplexMethod hθ hp hp'),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f ↦ ?_), fun f hf ↦ ?_⟩
  · have hbound (x : bochnerUpperEndpoint ℂ X₁ p₁ (volume : Measure V)) :
        ‖T₁ x‖ ≤ (A₁ : ℝ) * ‖x‖ := by
      rw [← Submodule.norm_coe, hT₁]
      exact U₁.le_of_opNorm_le h₁.norm_fourierCLM_le x
    exact (norm_map_le U₀ T₁ hc
      (U₀.le_of_opNorm_le h₀.norm_fourierCLM_le) hbound _).trans
      (mul_le_mul_of_nonneg_left (C.norm_lpToBochnerComplexMethod_le hθ hp hp' f) (by positivity))
  · rw [ContinuousLinearMap.comp_apply, toSum_map]
    exact fourier_sumLift_ae_eq (fun _ ↦ h₀.coeFn_fourierCLM) (fun _ ↦ h₁.coeFn_fourierCLM)
      hp₀ hp₁ C hT₁ hc hf _ (C.sumSpaceEmbed_toSum_lpToBochnerComplexMethod hθ hp hp' f)

/-- At `q₀ = q₁ = ∞` the estimate reduces to the scalar one: the mean space of `(ℂ, ℂ)` has the
interpolated bound, and at an infinite target exponent scalar bounds pass to every fibre. -/
private theorem fourierBound_complexMethodSpace_top
    (h₀ : FourierBound X₀ V p₀ ∞ A₀) (h₁ : FourierBound X₁ V p₁ ∞ A₁)
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) :
    FourierBound (C.ComplexMethodSpace θ) V p ∞ (A₀ ^ (1 - θ) * A₁ ^ θ) := by
  have hp' : p ≠ ∞ := ne_top_of_inv_eq hθ hp₀ hp
  rcases subsingleton_or_nontrivial (C.ComplexMethodSpace θ) with _ | _
  · refine fourierBound_of_forall_eLpNorm_fourier_le hp' fun f _ _ ↦ ?_
    rw [Subsingleton.elim (𝓕 f) 0, eLpNorm_zero]
    exact zero_le
  -- If an endpoint vanished, so would the interpolation space.
  obtain ⟨u, hu⟩ := exists_ne (0 : C.ComplexMethodSpace θ)
  obtain ⟨_, _⟩ := ComplexMethodSpace.nontrivial_of_ne_zero hu
  have : Fact (θ ∈ Ioo (0 : ℝ) 1) := ⟨hθ⟩
  have h := fourierBound_meanSpace (C := refl ℂ ℂ) (q := ∞) hp₀ hp₁ le_top le_top hp (by simp)
    (h₀.complex hp₀) (h₁.complex hp₁)
  have : Nontrivial ((refl ℂ ℂ).MeanSpace θ p₀ p₁) := by
    refine ⟨MeanSpace.ofInter θ p₀ p₁ ⟨(1, 1), by simp [mem_inter_iff]⟩, 0, fun h ↦ ?_⟩
    exact one_ne_zero ((refl ℂ ℂ).fstToSum_injective (by simpa using congrArg MeanSpace.toSumₗ h))
  exact (h.complex hp').of_complex_top hp'

/-- **Fourier type of the complex interpolation space.** Let `0 < θ < 1`, let `Xⱼ` have the
Fourier bound `Aⱼ` at the exponents `(pⱼ, qⱼ)` with `pⱼ < ∞`, and let
`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`. Then `[X₀, X₁]_θ` has the
Fourier bound `A₀ ^ (1 - θ) A₁ ^ θ` at `(p, q)`. In particular, taking `qⱼ` conjugate to
`pⱼ ≤ 2` shows that `[X₀, X₁]_θ` has Fourier type `p`. -/
theorem fourierBound_complexMethodSpace {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (h₀ : FourierBound X₀ V p₀ q₀ A₀) (h₁ : FourierBound X₁ V p₁ q₁ A₁)
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) :
    FourierBound (C.ComplexMethodSpace θ) V p q (A₀ ^ (1 - θ) * A₁ ^ θ) := by
  rcases eq_or_ne q ∞ with rfl | hq'
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hq).1 rfl
    exact C.fourierBound_complexMethodSpace_top h₀ h₁ hp₀ hp₁ hθ hp
  obtain ⟨T, hT, hTF⟩ :=
    C.exists_fourier_bochnerComplexMethod h₀ h₁ hp₀ hp₁ (Ioo_subset_Icc_self hθ) hp
  let e := C.bochnerComplexMethodEquiv (μ := (volume : Measure V)) hθ hq hq'
  refine .intro ((e : _ →L[ℂ] _).comp T) ?_ fun f hf ↦ ?_
  · rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]
    exact_mod_cast hT
  -- The isometry keeps the underlying function, so `e (T f)` and `𝓕 f` agree in `X₀ + X₁`.
  have he := congrArg (L1AddLinfty.toAEEqFun ℂ)
    (C.ofLp_toSum_compLp_bochnerComplexMethodEquiv hθ hq hq' (T f))
  rw [L1AddLinfty.toAEEqFun_ofLp] at he
  filter_upwards [ComplexMethodSpace.toSum.coeFn_compLp (e (T f)), AEEqFun.ext_iff.mp he,
    hTF f hf] with ξ hJ hξ hF
  exact ComplexMethodSpace.toSum_injective (hJ.symm.trans (hξ.trans hF))

end CompatibleCouple

end TauCeti
