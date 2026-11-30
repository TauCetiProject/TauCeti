/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Convolution.Young
import TauCeti.Probability.Moments.ProductVariance
import TauCeti.Probability.Moments.Variance

/-!
# Averages of a product with a bounded factor

Let `γ` be a probability density on an abelian group with an invariant measure, so that
`f ↦ γ ⋆ f` averages `f` and preserves its integral. For `V ∈ L²` and `U` bounded by `M`, with
values in a real Hilbert space, the loss of mass of `V² ‖U‖²` when both factors are averaged is
nonnegative up to a multiple of the loss of mass of `V²` alone, and it controls the oscillation of
the *bounded* factor `U` at the scale of `γ`, weighted by `(γ ⋆ V)²`. If `ρ` is a second
probability density with `ρ ≤ C γ`, then

`∫ (γ ⋆ V)² ‖ρ ⋆ U - γ ⋆ U‖² ≤
  2 C (∫ V² ‖U‖² - ∫ (γ ⋆ V)² ‖γ ⋆ U‖² + 8 M² (∫ V² - ∫ (γ ⋆ V)²))`

(`MeasureTheory.integral_sq_convolution_mul_norm_convolution_sub_sq_le`). The point of this form is
that the right-hand side telescopes: along a family of averages `Vₖ = γₖ ⋆ Vₖ₊₁`,
`Uₖ = γₖ ⋆ Uₖ₊₁`, such as the heat flow at dyadic times, the weighted square sum of the
oscillations of `Uₖ` over all scales is at most a multiple of `M²` times the supremum of
`∫ Vₖ²`. This replaces the Carleson embedding theorem in the proof of `L²` bounds for paraproducts
with a bounded factor.

The inequality is that of `MeasureTheory.sq_integral_mul_integral_norm_sub_integral_sq_le` for the
probability measures `γ(y) dy`, seen from each point `x`, integrated in `x`.
-/

public section

open ContinuousLinearMap
open scoped Convolution

namespace MeasureTheory

variable {G H : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {γ ρ V : G → ℝ} {U : G → H} {C M : ℝ}

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant] in
/-- A probability density `κ` is the density of a probability measure. -/
private theorem isProbabilityMeasure_withDensity_ofReal {κ : G → ℝ} (hκ : 0 ≤ κ)
    (hκ1 : ∫ y, κ y ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun y ↦ ENNReal.ofReal (κ y)) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_of_integral_eq_one hκ1) (.of_forall hκ), hκ1, ENNReal.ofReal_one]⟩

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant] in
/-- The integral against the probability measure with density `κ` is the `κ`-weighted integral. -/
private theorem integral_withDensity_ofReal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {κ : G → ℝ} (hκ : 0 ≤ κ) (hκ1 : ∫ y, κ y ∂μ = 1) (f : G → X) :
    ∫ y, f y ∂(μ.withDensity fun y ↦ ENNReal.ofReal (κ y)) = ∫ y, κ y • f y ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (integrable_of_integral_eq_one hκ1).aemeasurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hκ _)]

/-- Jensen's inequality for the average of `U` against `ρ`, followed by `ρ ≤ C γ`: the squared
distance of this average to a point `a` is at most `C` times the average of `‖U - a‖²` against
`γ`. -/
private theorem norm_integral_smul_sub_sq_le (hγ1 : ∫ y, γ y ∂μ = 1) (hρ : 0 ≤ ρ)
    (hρ1 : ∫ y, ρ y ∂μ = 1) (hργ : ∀ y, ρ y ≤ C * γ y) (hU : AEStronglyMeasurable U μ)
    (hUM : ∀ᵐ y ∂μ, ‖U y‖ ≤ M) (x : G) (a : H) :
    ‖(∫ y, ρ y • U (x - y) ∂μ) - a‖ ^ 2 ≤ C * ∫ y, γ y • ‖U (x - y) - a‖ ^ 2 ∂μ := by
  have hsub := quasiMeasurePreserving_sub_left_of_right_invariant μ x
  have hUx : AEStronglyMeasurable (fun y ↦ U (x - y)) μ := hU.comp_quasiMeasurePreserving hsub
  have hUMx : ∀ᵐ y ∂μ, ‖U (x - y)‖ ≤ M := hsub.ae hUM
  set Q := μ.withDensity fun y ↦ ENNReal.ofReal (ρ y)
  have hac : Q ≪ μ := withDensity_absolutelyContinuous _ _
  have hQ : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_ofReal hρ hρ1
  have hUQ : MemLp (fun y ↦ U (x - y)) 2 Q := .of_bound (hUx.mono_ac hac) M (hac.ae_le hUMx)
  have hjensen : ‖∫ y, (U (x - y) - a) ∂Q‖ ^ 2 ≤ ∫ y, ‖U (x - y) - a‖ ^ 2 ∂Q := by
    have h := (hUQ.sub (memLp_const a)).integral_norm_sub_integral_sq
    simp only [Pi.sub_apply] at h
    linarith [integral_nonneg (μ := Q) fun y ↦
      sq_nonneg ‖U (x - y) - a - ∫ y, (U (x - y) - a) ∂Q‖]
  rw [integral_sub (hUQ.integrable one_le_two) (integrable_const a), integral_const,
    probReal_univ, one_smul, integral_withDensity_ofReal hρ hρ1,
    integral_withDensity_ofReal hρ hρ1] at hjensen
  have hbdd {κ : G → ℝ} (hκ : Integrable κ μ) :
      Integrable (fun y ↦ κ y • ‖U (x - y) - a‖ ^ 2) μ := by
    refine hκ.mul_bdd (c := (M + ‖a‖) ^ 2)
      ((hUx.sub aestronglyMeasurable_const).norm.pow 2) (hUMx.mono fun y hy ↦ ?_)
    rw [norm_pow, norm_norm]
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr)
  refine hjensen.trans ?_
  rw [← integral_const_mul]
  refine integral_mono (hbdd (integrable_of_integral_eq_one hρ1))
    ((hbdd (integrable_of_integral_eq_one hγ1)).const_mul C) fun y ↦ ?_
  simp only [smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hργ y) (sq_nonneg _)

/-- The pointwise inequality behind
`MeasureTheory.integral_sq_convolution_mul_norm_convolution_sub_sq_le`, at a point `x` at which
`V²` can be averaged against `γ`. -/
private theorem sq_convolution_mul_norm_convolution_sub_sq_le (hγ : 0 ≤ γ) (hγ1 : ∫ y, γ y ∂μ = 1)
    (hρ : 0 ≤ ρ) (hρ1 : ∫ y, ρ y ∂μ = 1) (hργ : ∀ y, ρ y ≤ C * γ y)
    (hU : AEStronglyMeasurable U μ) (hUM : ∀ᵐ y ∂μ, ‖U y‖ ≤ M)
    (hV : AEStronglyMeasurable V μ) {x : G}
    (hx : ConvolutionExistsAt γ (fun y ↦ V y ^ 2) x (lsmul ℝ ℝ) μ) :
    (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 *
        ‖(ρ ⋆[lsmul ℝ ℝ, μ] U) x - (γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2 ≤
      2 * C * ((γ ⋆[lsmul ℝ ℝ, μ] fun y ↦ V y ^ 2 * ‖U y‖ ^ 2) x -
        (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 * ‖(γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2 +
        8 * M ^ 2 * ((γ ⋆[lsmul ℝ ℝ, μ] fun y ↦ V y ^ 2) x - (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2)) := by
  have hsub := quasiMeasurePreserving_sub_left_of_right_invariant μ x
  have hγi := integrable_of_integral_eq_one hγ1
  have hρi := integrable_of_integral_eq_one hρ1
  -- Averages against the density `γ` are integrals for a probability measure `P`.
  set P := μ.withDensity fun y ↦ ENNReal.ofReal (γ y)
  have hac : P ≪ μ := withDensity_absolutelyContinuous _ _
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_withDensity_ofReal hγ hγ1
  have hUx : AEStronglyMeasurable (fun y ↦ U (x - y)) μ := hU.comp_quasiMeasurePreserving hsub
  have hUMx : ∀ᵐ y ∂μ, ‖U (x - y)‖ ≤ M := hsub.ae hUM
  have hVx : MemLp (fun y ↦ V (x - y)) 2 P := by
    have hVm : AEStronglyMeasurable (fun y ↦ V (x - y)) P :=
      (hV.comp_quasiMeasurePreserving hsub).mono_ac hac
    rw [memLp_two_iff_integrable_sq hVm,
      integrable_withDensity_iff_integrable_smul₀' hγi.aemeasurable.ennreal_ofReal (by simp)]
    simpa only [ENNReal.toReal_ofReal (hγ _), lsmul_apply] using hx.integrable
  have key := sq_integral_mul_integral_norm_sub_integral_sq_le (hUx.mono_ac hac)
    (hac.ae_le hUMx) hVx
  have hC : 0 ≤ C := by
    have h := integral_mono hρi (hγi.const_mul C) hργ
    rw [integral_const_mul, hρ1, hγ1] at h
    linarith
  simp only [convolution_def, lsmul_apply]
  simp only [P, integral_withDensity_ofReal hγ hγ1] at key
  set a := ∫ y, γ y • U (x - y) ∂μ
  have hdiff := norm_integral_smul_sub_sq_le hγ1 hρ hρ1 hργ hU hUM x a
  calc _ ≤ (∫ y, γ y • V (x - y) ∂μ) ^ 2 * (C * ∫ y, γ y • ‖U (x - y) - a‖ ^ 2 ∂μ) := by gcongr
    _ = C * ((∫ y, γ y • V (x - y) ∂μ) ^ 2 * ∫ y, γ y • ‖U (x - y) - a‖ ^ 2 ∂μ) := by ring
    _ ≤ C * _ := mul_le_mul_of_nonneg_left key hC
    _ = _ := by ring

/-- **Averaging a product with a bounded factor.** Let `γ` and `ρ` be probability densities with
`ρ ≤ C γ`, let `V ∈ L²(μ)` and let `‖U‖ ≤ M` almost everywhere. Then
`∫ (γ ⋆ V)² ‖ρ ⋆ U - γ ⋆ U‖²` is at most `2 C` times
`∫ V² ‖U‖² - ∫ (γ ⋆ V)² ‖γ ⋆ U‖² + 8 M² (∫ V² - ∫ (γ ⋆ V)²)`. -/
theorem integral_sq_convolution_mul_norm_convolution_sub_sq_le (hγ : 0 ≤ γ)
    (hγ1 : ∫ y, γ y ∂μ = 1) (hρ : 0 ≤ ρ) (hρ1 : ∫ y, ρ y ∂μ = 1) (hργ : ∀ y, ρ y ≤ C * γ y)
    (hU : AEStronglyMeasurable U μ) (hUM : ∀ᵐ y ∂μ, ‖U y‖ ≤ M) (hV : MemLp V 2 μ) :
    ∫ x, (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 *
        ‖(ρ ⋆[lsmul ℝ ℝ, μ] U) x - (γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2 ∂μ ≤
      2 * C * ((∫ x, V x ^ 2 * ‖U x‖ ^ 2 ∂μ) -
        (∫ x, (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 * ‖(γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2 ∂μ) +
        8 * M ^ 2 * ((∫ x, V x ^ 2 ∂μ) - ∫ x, (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 ∂μ)) := by
  have hγi := integrable_of_integral_eq_one hγ1
  have hρi := integrable_of_integral_eq_one hρ1
  -- The averages of `U` are bounded, and that of `V` is square-integrable.
  have hTU {κ : G → ℝ} (hκ : 0 ≤ κ) (hκ1 : ∫ y, κ y ∂μ = 1) (x : G) :
      ‖(κ ⋆[lsmul ℝ ℝ, μ] U) x‖ ≤ M := by
    rw [convolution_def, ← one_mul M, ← hκ1, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((integrable_of_integral_eq_one hκ1).mul_const M) ?_
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant μ x).ae hUM] with y hy
    rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (hκ y)]
    exact mul_le_mul_of_nonneg_left hy (hκ y)
  have hTUm {κ : G → ℝ} (hκ : Integrable κ μ) :
      AEStronglyMeasurable (κ ⋆[lsmul ℝ ℝ, μ] U) μ := hκ.aestronglyMeasurable.convolution _ hU
  have hTV : Integrable (fun x ↦ (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2) μ :=
    (hγi.memLp_convolution (lsmul ℝ ℝ) hV one_le_two).integrable_sq
  have hV2 : Integrable (fun x ↦ V x ^ 2) μ := hV.integrable_sq
  have hVU : Integrable (fun x ↦ V x ^ 2 * ‖U x‖ ^ 2) μ :=
    hV2.mul_bdd (c := M ^ 2) (hU.norm.pow 2) <| hUM.mono fun x hx ↦ by
      rw [norm_pow, norm_norm]
      gcongr
  have hTVU : Integrable (fun x ↦ (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 *
      ‖(γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2) μ :=
    hTV.mul_bdd (c := M ^ 2) ((hTUm hγi).norm.pow 2) <| .of_forall fun x ↦ by
      rw [norm_pow, norm_norm]
      gcongr
      exact hTU hγ hγ1 x
  have hL : Integrable (fun x ↦ (γ ⋆[lsmul ℝ ℝ, μ] V) x ^ 2 *
      ‖(ρ ⋆[lsmul ℝ ℝ, μ] U) x - (γ ⋆[lsmul ℝ ℝ, μ] U) x‖ ^ 2) μ :=
    hTV.mul_bdd (c := (M + M) ^ 2) (((hTUm hρi).sub (hTUm hγi)).norm.pow 2) <|
      .of_forall fun x ↦ by
        rw [norm_pow, norm_norm]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (hTU hρ hρ1 x) (hTU hγ hγ1 x))
  -- Averaging against `γ` preserves the integral.
  have hγV2 := hγi.integrable_convolution (lsmul ℝ ℝ) hV2
  have hγVU := hγi.integrable_convolution (lsmul ℝ ℝ) hVU
  have hiV2 := integral_convolution (μ := μ) (lsmul ℝ ℝ) hγi hV2
  have hiVU := integral_convolution (μ := μ) (lsmul ℝ ℝ) hγi hVU
  rw [hγ1, lsmul_apply, one_smul] at hiV2 hiVU
  have key := integral_mono_ae hL (((hγVU.sub hTVU).add
    ((hγV2.sub hTV).const_mul (8 * M ^ 2))).const_mul (2 * C))
    ((hγi.ae_convolution_exists (lsmul ℝ ℝ) hV2).mono fun x hx ↦
      sq_convolution_mul_norm_convolution_sub_sq_le hγ hγ1 hρ hρ1 hργ hU hUM
        hV.aestronglyMeasurable hx)
  rwa [integral_const_mul, integral_add' (hγVU.sub hTVU) ((hγV2.sub hTV).const_mul _),
    integral_sub' hγVU hTVU, integral_const_mul, integral_sub' hγV2 hTV, hiV2, hiVU] at key

end MeasureTheory
