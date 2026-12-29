/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Mass
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Split
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Support

/-!
# The first variation of a `C²` submanifold

Let `f : M → N` be a `C²` isometric immersion of Riemannian manifolds, with `k = dim M`, and let
`[Σ]` be the varifold of `m` sheets of `f`: the push-forward of `m · dvol_M` under the lift
`x ↦ (f x, df(T_x M))` to the Grassmann bundle of `N`. This file computes its first variation,

`δ[Σ](X) = ∫_{G_k(N)} div_S X d[Σ](y, S) = -m k ∫_M ⟪H, X ∘ f⟫ dvol_M`,

where `H` is the mean curvature vector normalized as the average of the second fundamental form
over an orthonormal basis, so that `k H` is its trace. It follows that a properly immersed minimal
submanifold is stationary, and that a closed embedded submanifold is stationary exactly when it is
minimal.

The tangential divergence of a field `X` of `N` along `Σ` splits as `div_Σ Xᵀ - k ⟪H, X⟫`, where
`Xᵀ = df^* X` is the tangential part. The first term integrates to zero by the divergence theorem on
`M`, which is where the compact support of `X ∘ f` and the absence of a boundary enter. The metrics
are only assumed `C¹` (for that of `M`, this follows from the metric of `N`) and the manifolds `C²`;
the mass bounds ask for a smooth structure on `N`, as the regularity of `H` does.

## Main results

* `TauCeti.grassmannBundle.tangentialDivergence_immersionLift_eq_divergence_sub_meanCurvature`:
  `div_Σ X = div_M (df^* X) - k ⟪H, X⟫`.
* `TauCeti.grassmannBundle.firstVariation_immersionMeasure_eq_integral_inner_meanCurvature`:
  **the first variation of a `C²` submanifold is `-k ∫ ⟪H, X⟫`**.
* `TauCeti.IsMinimalImmersion.isStationary_immersionMeasure`: a proper minimal immersion is
  stationary.
* `TauCeti.grassmannBundle.isStationary_immersionMeasure_iff_isMinimalImmersion`: a closed embedded
  submanifold is stationary if and only if it is minimal.
* `TauCeti.grassmannBundle.firstVariationMass_immersionMeasure_le` and
  `TauCeti.grassmannBundle.hasLocallyBoundedFirstVariation_immersionMeasure`: the total first
  variation of a set `U` is at most `k ∫_{f⁻¹ U} |H|`, so that the first variation of a proper
  immersion is locally bounded.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis 3, Australian National University, 1983, §9 and §16.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function MeasureTheory Module Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

namespace TauCeti.grassmannBundle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
  [IsManifold I 2 M] [IsManifold J 2 N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {X : (y : N) → TangentSpace J y}

local notation "∇N" => leviCivitaConnection J N
local notation "Hf" => immersionMeanCurvatureVector (I := I) ∇N f

/-- **Tangential divergence along a submanifold.** Along a `C²` isometric immersion `f : M → N`, the
divergence of a `C¹` field `X` of `N` over the tangent spaces of `M` is the divergence on `M` of its
tangential part `df^* X` minus `k ⟪H, X⟫`, where `H` is the mean curvature vector (the average, not
the trace, of the second fundamental form) and `k = dim M`. -/
theorem tangentialDivergence_immersionLift_eq_divergence_sub_meanCurvature
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N))) (x : M) :
    tangentialDivergence J X (immersionLift I J (hi x)) =
      divergence I (fun y ↦ (mfderiv I J f y).adjoint (X (f y))) x -
        (finrank ℝ E : ℝ) * ⟪Hf x, X (f x)⟫_ℝ := by
  obtain ⟨a, ha, hsum⟩ := exists_basis_tangentialDivergence_immersionLift_eq_sum I J (hi x)
    (hf.mdifferentiable two_ne_zero x) ((hX _).mdifferentiableAt one_ne_zero)
    (W := fun y ↦ X (f y)) (.of_forall fun _ ↦ rfl)
  have ho : Orthonormal ℝ a := orthonormal_iff_ite.2 fun i j ↦ by rw [← hg, ha]
  rw [hsum]
  simpa only [Basis.coe_toOrthonormalBasis] using
    sum_inner_alongMap_eq_divergence_sub_meanCurvature
      (isMetricCompatible_leviCivitaConnection J)
      ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero J))
      (hf x) ((hX.comp (hf.of_le one_le_two)) x) (.of_forall fun y v w ↦ (hg y v w).symm)
      (a.toOrthonormalBasis ho)

/-- The pairing of the mean curvature vector of a submanifold with a `C¹` field is continuous. -/
theorem continuous_inner_immersionMeanCurvatureVector (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N))) :
    Continuous fun x ↦ ⟪Hf x, X (f x)⟫_ℝ := by
  by_cases hE : finrank ℝ E = 0
  · simpa only [immersionMeanCurvatureVector_eq_zero_of_finrank_eq_zero hE, inner_zero_left] using
      continuous_const
  have hi (x : M) : Injective (mfderiv I J f x) :=
    injective_mfderiv_of_inner_mfderiv fun v ↦ hg x v v
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    ContMDiff.isContMDiffRiemannianBundle_of_inner_mfderiv (n := 1)
      (by simpa only [one_add_one_eq_two] using hf) hg
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hdiv := continuous_divergence (I := I) ((show ContMDiff I J (1 + 1) f from by
    simpa only [one_add_one_eq_two] using hf).mfderiv_adjoint_apply
      (hX.comp (hf.of_le one_le_two)))
  have htan := (continuous_tangentialDivergence (k := finrank ℝ E) J hX).comp
    (continuous_immersionLift I J hi (hf.of_le one_le_two))
  refine ((hdiv.sub htan).const_mul (finrank ℝ E : ℝ)⁻¹).congr fun x ↦ ?_
  rw [Pi.sub_apply, comp_apply,
    tangentialDivergence_immersionLift_eq_divergence_sub_meanCurvature hi hf hg hX, sub_sub_cancel,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hE)]

section Integral

variable [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **First variation of a `C²` submanifold.** For a `C²` isometric immersion `f : M → N` of a
manifold without boundary, the varifold `[Σ]` of `m` sheets of `f` satisfies
`δ[Σ](X) = -m k ∫_M ⟪H, X ∘ f⟫ dvol_M`, where `H` is the averaged mean curvature vector and
`k = dim M`, for every `C¹` field `X` of `N` for which `X ∘ f` has compact support. -/
theorem firstVariation_immersionMeasure_eq_integral_inner_meanCurvature
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)))
    (hXc : HasCompactSupport (β := F) fun x ↦ X (f x)) (m : ℕ) :
    firstVariation J (immersionMeasure I J hi (riemannianVolume I M) m) X =
      -((m * finrank ℝ E : ℝ) * ∫ x, ⟪Hf x, X (f x)⟫_ℝ ∂riemannianVolume I M) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    ContMDiff.isContMDiffRiemannianBundle_of_inner_mfderiv (n := 1)
      (by simpa only [one_add_one_eq_two] using hf) hg
  have hf₁ : ContMDiff I J 1 f := hf.of_le one_le_two
  have : IsManifold I (1 + 1) M := by norm_num; infer_instance
  have hXt := (show ContMDiff I J (1 + 1) f from
    by simpa only [one_add_one_eq_two] using hf).mfderiv_adjoint_apply (hX.comp hf₁)
  have hXtc := hXc.mfderiv_adjoint_apply (I := I) (J := J) (f := f)
  have hint : Integrable (fun x ↦ (finrank ℝ E : ℝ) * ⟪Hf x, X (f x)⟫_ℝ)
      (riemannianVolume I M) := by
    have := isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
    refine ((continuous_inner_immersionMeanCurvatureVector hf hg
      hX).integrable_of_hasCompactSupport (hXc.mono fun x hx h0 ↦ hx ?_)).const_mul _
    simp only at h0 ⊢
    rw [show X (f x) = 0 from h0, inner_zero_right]
  rw [firstVariation_immersionMeasure I J hi _ m X
    (continuous_immersionLift I J hi hf₁).aemeasurable
    (continuous_tangentialDivergence J hX).aestronglyMeasurable]
  simp_rw [tangentialDivergence_immersionLift_eq_divergence_sub_meanCurvature hi hf hg hX]
  rw [integral_sub (integrable_divergence hXt hXtc) hint, integral_divergence_eq_zero hXt hXtc,
    integral_const_mul]
  ring

/-- **A minimal submanifold is stationary.** The varifold of `m` sheets of a proper `C²` minimal
immersion of a manifold without boundary has first variation zero. -/
theorem _root_.TauCeti.IsMinimalImmersion.isStationary_immersionMeasure
    (hf : IsMinimalImmersion I ∇N f) (hp : IsProperMap f) (m : ℕ) :
    IsStationary J (immersionMeasure I J hf.mfderiv_injective (riemannianVolume I M) m) := by
  refine (isStationary_iff J _).2 fun X hX hXc ↦ ?_
  rw [firstVariation_immersionMeasure_eq_integral_inner_meanCurvature _ hf.contMDiff
    hf.inner_mfderiv hX (hXc.comp_isProperMap (M := F) hp)]
  simp [hf.meanCurvatureVector_eq_zero]

section Mass

variable [MeasurableSpace N] [BorelSpace N]

/-- `|δ[Σ](X)| ≤ ∫ |X| dμ`, where `μ` is the image under `f` of the measure `m k |H| dvol_M`. -/
private theorem eNorm_firstVariation_immersionMeasure_le
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hp : IsProperMap f) (m : ℕ) (hH : Measurable fun x ↦ ‖Hf x‖ₑ)
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)))
    (hXc : HasCompactSupport (β := F) X) :
    ‖firstVariation J (immersionMeasure I J hi (riemannianVolume I M) m) X‖ₑ ≤
      ∫⁻ y, ‖X y‖ₑ ∂((riemannianVolume I M).withDensity
        fun x ↦ (m * finrank ℝ E : ℕ) * ‖Hf x‖ₑ).map f := by
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := 1)
      (F := F) (V := (TangentSpace J : N → Type _))
  have hXm : Measurable fun y ↦ ‖X y‖ₑ := by
    simpa only [ofReal_norm] using
      hX.continuous.norm_bundle_of_continuousFiberNorm.measurable.ennreal_ofReal
  have hd : Measurable fun x ↦ ((m * finrank ℝ E : ℕ) : ℝ≥0∞) * ‖Hf x‖ₑ := hH.const_mul _
  have hXf : Measurable fun x ↦ ‖X (f x)‖ₑ := hXm.comp hf.continuous.measurable
  rw [firstVariation_immersionMeasure_eq_integral_inner_meanCurvature hi hf hg hX
      (hXc.comp_isProperMap (M := F) hp), eNorm_neg, eNorm_mul,
    lintegral_map hXm hf.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ hd hXf]
  simp only [Pi.mul_apply, mul_assoc]
  rw [lintegral_const_mul _ (show Measurable fun x ↦ ‖Hf x‖ₑ * ‖X (f x)‖ₑ from hH.mul hXf),
    ← Nat.cast_mul, Real.eNorm_natCast]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

variable [IsManifold J ∞ N] [T2Space N]

omit [I.Boundaryless] [T2Space M] [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace N] [BorelSpace N]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- `|H|` is continuous for a `C²` isometric immersion and the Levi-Civita connection of a `C¹`
metric. -/
private theorem continuous_norm_meanCurvature
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    Continuous fun x ↦ ‖Hf x‖ := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    ContMDiff.isContMDiffRiemannianBundle_of_inner_mfderiv (n := 1)
      (by simpa only [one_add_one_eq_two] using hf) hg
  have : IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y) := .of_le zero_le_one
  have : ContMDiffCovariantDerivative ∇N 0 :=
    ⟨contMDiffCovariantDerivativeOn_leviCivitaConnection (m := 2) (k := 1) isOpen_univ
      (by simp) (by simp)⟩
  exact continuous_norm_immersionMeanCurvatureVector hf hi

/-- The total first variation of `m` sheets of a proper `C²` isometric immersion satisfies
`‖δ[Σ]‖(U) ≤ m k ∫_{f⁻¹ U} |H| dvol_M` for every Borel set `U`, where `H` is the averaged mean
curvature vector and `k = dim M`. -/
theorem firstVariationMass_immersionMeasure_le
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hp : IsProperMap f) (m : ℕ) {U : Set N} (hU : MeasurableSet U) :
    firstVariationMass J (immersionMeasure I J hi (riemannianVolume I M) m) U ≤
      (m * finrank ℝ E : ℕ) * ∫⁻ x in f ⁻¹' U, ‖Hf x‖ₑ ∂riemannianVolume I M := by
  have hH : Measurable fun x ↦ ‖Hf x‖ₑ := by
    simpa only [ofReal_norm] using
      (continuous_norm_meanCurvature hi hf hg).measurable.ennreal_ofReal
  refine (firstVariationMass_le_measure fun X hX hXc _ ↦
    eNorm_firstVariation_immersionMeasure_le hi hf hg hp m hH hX hXc).trans_eq ?_
  rw [Measure.map_apply hf.continuous.measurable hU,
    withDensity_apply _ (hf.continuous.measurable hU), lintegral_const_mul _ hH]

/-- The varifold of `m` sheets of a proper `C²` isometric immersion has locally bounded first
variation. -/
theorem hasLocallyBoundedFirstVariation_immersionMeasure
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (hp : IsProperMap f) (m : ℕ) :
    HasLocallyBoundedFirstVariation J (immersionMeasure I J hi (riemannianVolume I M) m) := by
  refine hasLocallyBoundedFirstVariation_iff_forall_isCompact.2 fun K hK ↦ ?_
  refine ((firstVariationMass_immersionMeasure_le hi hf hg hp m hK.measurableSet).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_)).ne
  have := isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
  simpa only [HasFiniteIntegral, eNorm_norm] using
    ((continuous_norm_meanCurvature hi hf hg).continuousOn.integrableOn_compact
      (μ := riemannianVolume I M) (hp.isCompact_preimage hK)).hasFiniteIntegral

end Mass

section Converse

variable [T2Space N]

/-- If the varifold of `m ≠ 0` sheets of a `C²` isometric embedding is stationary, then the mean
curvature vector of the embedding vanishes. The embedding need not be closed. -/
theorem immersionMeanCurvatureVector_eq_zero_of_isStationary
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (he : IsEmbedding f) {m : ℕ} (hm : m ≠ 0)
    (hs : IsStationary J (immersionMeasure I J hi (riemannianVolume I M) m)) (x₀ : M) :
    Hf x₀ = 0 := by
  by_contra h0
  have hE : finrank ℝ E ≠ 0 := fun h ↦
    h0 (immersionMeanCurvatureVector_eq_zero_of_finrank_eq_zero h)
  obtain ⟨Y, hY, hY₀⟩ := FiberBundle.exists_contMDiff_section_eq J F 1
    (V := (TangentSpace J : N → Type _)) (Hf x₀)
  have hc := continuous_inner_immersionMeanCurvatureVector hf hg hY
  have hpos : 0 < ⟪Hf x₀, Y (f x₀)⟫_ℝ := by
    rw [hY₀]
    exact real_inner_self_pos.2 h0
  -- Cut `Y` off to a neighborhood of `f x₀` over which the pairing with the curvature is positive.
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds ((isOpen_lt continuous_const hc).mem_nhds hpos)
  obtain ⟨W, hW, hWK⟩ := (he.nhds_eq_comap x₀ ▸ hK : K ∈ comap f (𝓝 (f x₀)))
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := J) (f x₀)).mem_iff.1 hW
  have hχ₁ : ContMDiff J 𝓘(ℝ) 1 χ := χ.contMDiff_of_isManifold
  have hχK {x : M} (hx : f x ∈ tsupport χ) : x ∈ K := hWK (hχ hx)
  have hXc : HasCompactSupport (β := F) fun x ↦ χ (f x) • Y (f x) :=
    .intro (β := F) hKc fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχK h)]
      exact zero_smul ℝ (Y (f x))
  have hint := (isStationary_iff J _).1 hs (fun y ↦ χ y • Y y)
    (hχ₁.smul_section hY)
    (.intro (β := F) χ.hasCompactSupport fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport hy]
      exact zero_smul ℝ (Y y))
  rw [firstVariation_immersionMeasure_eq_integral_inner_meanCurvature
    (X := fun y ↦ χ y • Y y) hi hf hg (hχ₁.smul_section hY) hXc,
    neg_eq_zero, mul_eq_zero,
    or_iff_right (by positivity)] at hint
  simp_rw [real_inner_smul_right] at hint
  have := isLocallyFiniteMeasure_riemannianVolume (I := I) (M := M)
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x₀)
    ((hχ₁.continuous.comp hf.continuous).mul hc) (.intro hKc fun x hx ↦ ?_) (fun x ↦ ?_) ?_).ne'
    hint
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχK h)]
  · by_cases hx : f x ∈ tsupport χ
    · exact mul_nonneg χ.nonneg (hKU (hχK hx)).le
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · simpa using hpos.ne'

/-- **A closed embedded submanifold is stationary if and only if it is minimal.** Here `f` is a `C²`
isometric immersion which is a closed embedding, and `m ≠ 0` is the number of sheets. -/
theorem isStationary_immersionMeasure_iff_isMinimalImmersion
    (hi : ∀ x, Injective (mfderiv I J f x)) (hf : ContMDiff I J 2 f)
    (hg : ∀ x (v w : TangentSpace I x), ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ = ⟪v, w⟫_ℝ)
    (he : IsClosedEmbedding f) {m : ℕ} (hm : m ≠ 0) :
    IsStationary J (immersionMeasure I J hi (riemannianVolume I M) m) ↔
      IsMinimalImmersion I ∇N f :=
  ⟨fun h ↦ ⟨isLeviCivitaConnection_leviCivitaConnection J, hf, hg,
    immersionMeanCurvatureVector_eq_zero_of_isStationary hi hf hg he.isEmbedding hm h⟩,
    fun h ↦ h.isStationary_immersionMeasure he.isProperMap m⟩

end Converse

end Integral

end TauCeti.grassmannBundle
