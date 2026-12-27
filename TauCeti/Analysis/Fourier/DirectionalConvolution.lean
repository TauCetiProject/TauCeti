/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Directional convolution on Euclidean space

A randomized bound for a finite sum of convolutions on the line carries over to convolution
in any unit direction, with the same constant. This allows one-dimensional Haar estimates
to control filters chosen separately for each shape of a Whitney decomposition.

On the inverse Fourier core the symbol is the Fourier transform of the kernel evaluated
at the component of the frequency in the chosen direction. We use Mathlib's
`VectorFourier.integral_fourierIntegral_smul_eq_flip` with the pairing
`(t, ξ) ↦ ⟪t • e, ξ⟫`, as in the Fourier–Stieltjes formula
`TauCeti.integral_smul_fourierInv_eq`.
-/

public section

open MeasureTheory
open scoped ENNReal Convolution FourierTransform RealInnerProductSpace

namespace TauCeti

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X]

/-- Convolution along the direction `e` with an integrable line kernel acts by the
symbol `ξ ↦ 𝓕 k ⟪e, ξ⟫` on inverse transforms of integrable frequency data. -/
theorem _root_.MeasureTheory.Integrable.fourierInv_smul_fourier_inner
    [NormedSpace ℂ X]
    {k : ℝ → ℂ} (hk : Integrable k) {g : V → X} (hg : Integrable g) (e x : V) :
    𝓕⁻ (fun ξ ↦ 𝓕 k ⟪e, ξ⟫ • g ξ) x = ∫ t : ℝ, k t • 𝓕⁻ g (x - t • e) := by
  by_cases hX : CompleteSpace X
  swap
  · simp [Real.fourierInv_eq, integral_of_not_completeSpace hX]
  let L := (innerₗ V).comp (LinearMap.toSpanSingleton ℝ V e)
  have hL (t : ℝ) (ξ : V) : L t ξ = t * ⟪e, ξ⟫ := by
    simp [L]
  have hc : Continuous (fun z : ℝ × V ↦ L z.1 z.2) := by
    simp_rw [hL]
    fun_prop
  let a := fun ξ ↦ 𝐞 ⟪ξ, x⟫ • g ξ
  have ha : Integrable a := hg.fourierChar_smul (by fun_prop)
  have he (t : ℝ) : VectorFourier.fourierIntegral 𝐞 volume L.flip a t =
      𝓕⁻ g (x - t • e) := by
    simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply, hL, a, Real.fourierInv_eq,
      inner_sub_right, real_inner_smul_right, real_inner_comm e, ← mul_smul,
      ← Real.fourierChar.map_add_eq_mul]
    simp only [sub_eq_neg_add]
  simp_rw [← he]
  refine Eq.trans ?_ (VectorFourier.integral_fourierIntegral_smul_eq_flip
    Real.continuous_fourierChar hc hk ha)
  simp only [Real.fourierInv_eq, Real.fourier_real_eq, VectorFourier.fourierIntegral, a, hL,
    Circle.smul_def]
  exact integral_congr_ae (.of_forall fun _ ↦ smul_comm _ _ _)

/-- A common line estimate for a sum of convolutions with random coefficients gives
the same estimate on Euclidean space along every unit direction. The coefficients
need only be a.e. strongly measurable and may be dependent. -/
theorem eLpNorm_sum_smul_integral_sub_smul_le_of_convolution_le
    [NormedSpace ℝ X] {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 X] [ContinuousSMul 𝕜 X]
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {p C : ℝ≥0∞} {e : V} (he : ‖e‖ = 1)
    {k : ι → ℝ → ℝ} (hk : ∀ i, AEStronglyMeasurable (k i) volume)
    {c : ι → Ω → 𝕜} (hc : ∀ i, AEStronglyMeasurable (c i) μ)
    (h : ∀ u : ℝ → X, MemLp u p volume →
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i, c i z.2 • (k i ⋆ u) z.1) p (volume.prod μ) ≤
        C * eLpNorm u p volume)
    {f : V → X} (hf : MemLp f p volume) :
    eLpNorm (fun z : V × Ω ↦ ∑ i, c i z.2 •
      ∫ t : ℝ, k i t • f (z.1 - t • e)) p (volume.prod μ) ≤ C * eLpNorm f p volume := by
  have hsub : AEStronglyMeasurable (fun z : V × ℝ ↦ f (z.1 - z.2 • e))
      (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_prod_sub
      (c := fun t : ℝ ↦ t • e) (by fun_prop)).prod_swap
  have hm := aestronglyMeasurable_finsetSum_snd_smul_fst Finset.univ
    (v := fun i x ↦ ∫ t : ℝ, k i t • f (x - t • e)) (k := c)
    (fun i _ ↦ hc i) (fun i _ ↦ ((hk i).comp_snd.smul hsub).integral_prod_right')
  rcases eq_zero_or_pos p with rfl | hp
  · rw [eLpNorm_exponent_zero hm]
    exact zero_le
  have hL := measurePreserving_orthogonalLineEquiv e he
  -- Group the line and random variables together for the inner norm.
  have hprod : MeasurePreserving
      (fun z : (ℝ ∙ e)ᗮ × ℝ × Ω ↦ (orthogonalLineEquiv e he (z.1, z.2.1), z.2.2))
      (volume.prod (volume.prod μ)) (volume.prod μ) :=
    (hL.prod (MeasurePreserving.id μ)).comp ((measurePreserving_prodAssoc _ _ _).symm _)
  have hF := hm.comp_measurePreserving hprod
  have hf' := hf.comp_measurePreserving hL
  rw [← eLpNorm_comp_measurePreserving hm hprod,
    ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hL,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hF, eLpNorm_prod_eq_eLpNorm_eLpNorm hf'.aestronglyMeasurable,
    ← eLpNorm_const_mul_ennreal_of_pos hp]
  apply eLpNorm_mono_eNorm_ae hF.eLpNorm_prod_right
  filter_upwards [hf'.ae_memLp_prod_right] with y hy
  simpa only [eNorm_eq_self, Function.comp_apply, orthogonalLineEquiv_apply, convolution_lsmul,
    sub_smul, ← add_sub_assoc] using h _ hy

end TauCeti
