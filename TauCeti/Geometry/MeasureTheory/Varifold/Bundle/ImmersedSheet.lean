/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection

/-!
# The tangent-plane measure of an immersed sheet

An immersion lifts each source point to the range of its differential in the ambient
Grassmann bundle. The pushforward of the sheet's volume by this lift counts each
source point with its prescribed multiplicity. Its weight is the ambient pushforward
of the same volume measure.
-/

public noncomputable section

open Bundle Function MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace TauCeti.grassmannBundle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : M → N}

local notation "P" => grassmannBundle F (TangentSpace J : N → Type _) (finrank ℝ E)

/-- The base point and tangent plane of an immersion at a source point. -/
def immersionLift (hf : ∀ x, Injective (mfderiv I J f x)) (x : M) : P :=
  ⟨TotalSpace.mk' _ (f x) (mfderiv I J f x).range.starProjection,
    mem_grassmannBundle.mpr (Euclidean.starProjection_mem_grassmannian_iff.mpr (by
      rw [LinearMap.finrank_range_of_inj (hf x)]
      rfl))⟩

/-- The lift projects to the immersion. -/
@[simp] theorem proj_immersionLift (hf : ∀ x, Injective (mfderiv I J f x)) (x : M) :
    proj (immersionLift I J hf x) = f x := by
  rw [proj_apply]
  rfl

/-- The projection in the lifted plane is the range projection of the differential. -/
@[simp] theorem immersionLift_projection (hf : ∀ x, Injective (mfderiv I J f x)) (x : M) :
    (immersionLift I J hf x).val.snd = (mfderiv I J f x).range.starProjection := by
  unfold immersionLift
  rfl

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The tangent-plane lift is continuous for a `C²` immersion. -/
theorem continuous_immersionLift (hf : ∀ x, Injective (mfderiv I J f x))
    (hC : ContMDiff I J 2 f) : Continuous (immersionLift I J hf) :=
  (hC.starProjection_range_mfderiv (n := 1) (by norm_num) hf).continuous.subtype_mk _

variable [MeasurableSpace M] [BorelSpace M]

/-- The varifold of an immersed sheet, with a source measure and a constant natural
multiplicity. For the Riemannian volume of the induced metric this counts each sheet
with the prescribed multiplicity. -/
def immersionMeasure (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ) :
    Measure P :=
  (m : ℝ≥0∞) • μ.map (immersionLift I J hf)

/-- The weight of an immersed-sheet measure is the corresponding pushforward on the base. -/
theorem weight_immersionMeasure [MeasurableSpace N] [BorelSpace N]
    (hf : ∀ x, Injective (mfderiv I J f x))
    (hC : ContMDiff I J 2 f) (μ : Measure M) (m : ℕ) :
    weight (immersionMeasure I J hf μ m) = (m : ℝ≥0∞) • μ.map f := by
  rw [immersionMeasure, weight_smul, weight_def, Measure.map_map measurable_proj
    (continuous_immersionLift I J hf hC).measurable]
  simp only [Function.comp_def, proj_immersionLift]

/-- A proper immersion sends a source measure finite on compact sets to a varifold finite
on compact sets. -/
theorem isFiniteMeasureOnCompacts_immersionMeasure [T2Space N]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 2 f) (hproper : IsProperMap f)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (m : ℕ) :
    IsFiniteMeasureOnCompacts (immersionMeasure I J hf μ m) := by
  have hlift := continuous_immersionLift I J hf hC
  have hp : IsProperMap (immersionLift I J hf) := by
    apply isProperMap_of_comp_of_t2 hlift continuous_proj
    simpa only [Function.comp_def, proj_immersionLift] using hproper
  refine ⟨fun K hK ↦ ?_⟩
  rw [immersionMeasure, smul_apply, Measure.map_apply hlift.measurable hK.measurableSet]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (hp.isCompact_preimage hK).measure_lt_top

/-- The first variation of an immersed-sheet measure is the multiplicity times the
integrated tangential divergence on the source. -/
theorem firstVariation_immersionMeasure [IsManifold J 2 N]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 2 f)
    (μ : Measure M) (m : ℕ) {X : (y : N) → TangentSpace J y}
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N))) :
    firstVariation J (immersionMeasure I J hf μ m) X =
      (m : ℝ) * ∫ x, tangentialDivergence J X (immersionLift I J hf x) ∂μ := by
  rw [immersionMeasure, firstVariation_def, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, integral_map_of_stronglyMeasurable
      (continuous_immersionLift I J hf hC).measurable
      (continuous_tangentialDivergence J hX).stronglyMeasurable]

omit [MeasurableSpace M] [BorelSpace M] in
/-- At the initial sheet of a family of immersions, the derivative of the relative
volume density is the ambient tangential divergence of the velocity field. -/
theorem hasDerivAt_relativeVolumeDensity_eq_tangentialDivergence
    [IsManifold I 2 M] [IsManifold J 2 N]
    (g : ContMDiffRiemannianMetric J 1 F (fun y : N ↦ TangentSpace J y))
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    {Φ : ℝ → M → N} {t₀ : ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) J (1 + 1) (uncurry Φ))
    (hi : ∀ t x, Injective (mfderiv I J (Φ t) x)) {X : (y : N) → TangentSpace J y}
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)))
    (hvel : familyVariationField J Φ t₀ = fun y ↦ X (Φ t₀ y))
    {x : M} (hx : I.IsInteriorPoint x) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolumeDensity
        (g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hi t₀))
        (g.pullback (Φ t) (hΦ.curry_right (x := t)) (hi t)) x)
      (tangentialDivergence J X (immersionLift I J (hi t₀) x)) t₀ := by
  let p := immersionLift I J (hi t₀) x
  let D := mfderiv I J (Φ t₀) x
  have hW : D.range = p.val.snd.range := by
    change D.range = (D.range.starProjection).range
    exact (Submodule.range_starProjection _).symm
  let e : TangentSpace I x ≃ₗ[ℝ] p.val.snd.range :=
    (LinearEquiv.ofInjective D.toLinearMap (hi t₀ x)).trans (LinearEquiv.ofEq _ _ hW)
  let b := stdOrthonormalBasis ℝ p.val.snd.range
  let a := b.toBasis.map e.symm
  let B (i : Fin (finrank ℝ p.val.snd.range)) : TangentSpace J (Φ t₀ x) :=
    (b i : TangentSpace J p.val.proj)
  have hab (i : Fin (finrank ℝ p.val.snd.range)) : D (a i) = B i := by
    change ((e (e.symm (b i)) : p.val.snd.range) : TangentSpace J p.val.proj) = B i
    rw [LinearEquiv.apply_symm_apply]
  have ha i j : ⟪D (a i), D (a j)⟫_ℝ = if i = j then 1 else 0 := by
    rw [hab, hab]
    exact b.inner_eq_ite i j
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection J (M := N)
  have ht := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero J (M := N))
  have hD := g.hasDerivAt_relativeVolumeDensity_pullback_family hg hcov ht le_rfl hΦ hi hx a ha
  have hf : MDifferentiableAt I J (Φ t₀) x :=
    hΦ.curry_right.mdifferentiableAt (by norm_num)
  have hA := (CovariantDerivative.leviCivitaConnection J N).alongMap_pullback
    (J := I) (f := Φ t₀) (X := X) hf ((hX (Φ t₀ x)).mdifferentiableAt one_ne_zero)
  rw [hvel, hA] at hD
  convert hD using 1
  rw [tangentialDivergence_eq_sum_inner J X p b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, show mfderiv I J (Φ t₀) x (a i) = B i from hab i,
    real_inner_comm]
  rfl

/-- The first variation of the lifted volume measure of a smooth sheet equals the derivative
of its relative volume, including the sheet's constant multiplicity. The family of immersions
may have noncompact source and is constant outside one compact set near the initial time. -/
theorem hasDerivAt_relativeVolume_eq_firstVariation_immersionMeasure
    [IsManifold I 2 M] [IsManifold J 2 N] [BoundarylessManifold I M]
    [LindelofSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric J 1 F (fun y : N ↦ TangentSpace J y))
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    {Φ : ℝ → M → N} {t₀ : ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) J (1 + 1) (uncurry Φ))
    (hi : ∀ t x, Injective (mfderiv I J (Φ t) x)) {X : (y : N) → TangentSpace J y}
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)))
    (hvel : familyVariationField J Φ t₀ = fun y ↦ X (Φ t₀ y))
    {K : Set M} (hK : IsCompact K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, Φ t x = Φ t₀ x)
    (m : ℕ) :
    let g₀ := g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hi t₀)
    let μ := (riemannianVolume I (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (m : ℝ) * ContMDiffRiemannianMetric.relativeVolume g₀
        (g.pullback (Φ t) (hΦ.curry_right (x := t)) (hi t)))
      (firstVariation J (immersionMeasure I J (hi t₀) μ m) X) t₀ := by
  intro g₀ μ
  have hC : ContMDiff I J 2 (Φ t₀) := hΦ.curry_right
  have hdiv := (continuous_tangentialDivergence J hX).comp
    (continuous_immersionLift I J (hi t₀) hC)
  have hmeasure :
      (∫ x, tangentialDivergence J X (immersionLift I J (hi t₀) x) ∂μ) =
        ∫ x : WithMetric g₀, tangentialDivergence J X
          (immersionLift I J (hi t₀) x.ofWithMetric) ∂riemannianVolume I (WithMetric g₀) :=
    integral_map_of_stronglyMeasurable WithMetric.continuous_ofWithMetric.measurable
      hdiv.stronglyMeasurable
  have hD := (g.hasDerivAt_relativeVolume_pullback_of_isCompact le_rfl hΦ hi hK hΦK).const_mul
    (m : ℝ)
  rw [firstVariation_immersionMeasure I J (hi t₀) hC μ m hX, hmeasure]
  convert hD using 2
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦
    (hasDerivAt_relativeVolumeDensity_eq_tangentialDivergence I J g hg hΦ hi hX hvel
      (x := x.ofWithMetric) BoundarylessManifold.isInteriorPoint).deriv.symm

end TauCeti.grassmannBundle
