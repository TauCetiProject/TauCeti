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
of the same volume measure. A proper immersion preserves finiteness on compact sets.

The pointwise relative-volume density derivative is the tangential divergence of the
ambient velocity field. For a jointly `C^(n+1)` family of immersions, `n ≥ 1`, of a
boundaryless source, fixed outside a compact set near the initial time, the derivative
of `m` times the relative volume is the weak first variation of the lifted volume
measure. The ambient field is `C¹` and agrees with the family velocity at the initial
time. This identifies the classical first variation of volume with the Grassmann-bundle
varifold first variation, including multiplicity.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §9 (first variation of area),
  §38 (varifolds), and §39 (first variation of varifolds).
* W. K. Allard, *On the first variation of a varifold*, Annals of Mathematics (2) 95
  (1972), 417–491, §4.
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
      -- TangentSpace I x is the model space E, so their finranks agree definitionally.
      exact (rfl : finrank ℝ (TangentSpace I x) = finrank ℝ E)))⟩

/-- The lift projects to the immersion. -/
@[simp] theorem proj_immersionLift (hf : ∀ x, Injective (mfderiv I J f x)) (x : M) :
    proj (immersionLift I J hf x) = f x := by
  simp [immersionLift, proj_apply]

/-- The projection in the lifted plane is the range projection of the differential. -/
@[simp] theorem immersionLift_projection (hf : ∀ x, Injective (mfderiv I J f x)) (x : M) :
    (immersionLift I J hf x).val.snd = (mfderiv I J f x).range.starProjection := by
  unfold immersionLift
  rfl

/-- A basis of the tangent plane of the lift pulls back to a source tangent basis
whose image under the differential is the prescribed basis. -/
theorem exists_basis_mfderiv_eq (hf : ∀ x, Injective (mfderiv I J f x)) (x : M)
    {ι : Type*} (b : Basis ι ℝ (immersionLift I J hf x).val.snd.range) :
    ∃ a : Basis ι ℝ (TangentSpace I x),
      ∀ i, mfderiv I J f x (a i) = (b i : TangentSpace J (immersionLift I J hf x).val.proj) := by
  let D := mfderiv I J f x
  have hW : D.range = (immersionLift I J hf x).val.snd.range := by
    rw [immersionLift_projection]
    exact (Submodule.range_starProjection _).symm
  let e : TangentSpace I x ≃ₗ[ℝ] (immersionLift I J hf x).val.snd.range :=
    (LinearEquiv.ofInjective D.toLinearMap (hf x)).trans (LinearEquiv.ofEq _ _ hW)
  refine ⟨b.map e.symm, fun i ↦ ?_⟩
  rw [Basis.map_apply]
  -- The underlying map of e is D: ofEq changes only the range-membership proof.
  -- The lift's base point is f x, so its tangent space is the target of D.
  exact congrArg Subtype.val (e.apply_symm_apply (b i))

variable [IsManifold I 1 M] [IsManifold J 1 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The tangent-plane lift is continuous for a `C¹` immersion. -/
theorem continuous_immersionLift (hf : ∀ x, Injective (mfderiv I J f x))
    (hC : ContMDiff I J 1 f) : Continuous (immersionLift I J hf) :=
  (hC.starProjection_range_mfderiv (n := 0) (by norm_num) hf).continuous.subtype_mk _

variable [MeasurableSpace M] [BorelSpace M]

/-- The varifold of an immersed sheet, with a source measure and a constant natural
multiplicity. For the Riemannian volume of the induced metric this counts each sheet
with the prescribed multiplicity (Simon, §38). -/
def immersionMeasure (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ) :
    Measure P :=
  (m : ℝ≥0∞) • μ.map (immersionLift I J hf)

omit [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] [BorelSpace M] in
/-- The immersed-sheet measure is the scaled pushforward by the tangent-plane lift. -/
theorem immersionMeasure_def (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ) :
    immersionMeasure I J hf μ m = (m : ℝ≥0∞) • μ.map (immersionLift I J hf) := (rfl)

/-- The weight of an immersed-sheet measure is the corresponding pushforward on the base. -/
theorem weight_immersionMeasure [MeasurableSpace N] [BorelSpace N]
    (hf : ∀ x, Injective (mfderiv I J f x))
    (hC : ContMDiff I J 1 f) (μ : Measure M) (m : ℕ) :
    weight (immersionMeasure I J hf μ m) = (m : ℝ≥0∞) • μ.map f := by
  rw [immersionMeasure_def, weight_smul, weight_def, Measure.map_map measurable_proj
    (continuous_immersionLift I J hf hC).measurable]
  simp only [Function.comp_def, proj_immersionLift]

/-- A proper immersion sends a source measure finite on compact sets to a varifold finite
on compact sets. -/
theorem isFiniteMeasureOnCompacts_immersionMeasure [T2Space N]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 1 f) (hproper : IsProperMap f)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (m : ℕ) :
    IsFiniteMeasureOnCompacts (immersionMeasure I J hf μ m) := by
  have hlift := continuous_immersionLift I J hf hC
  have hp : IsProperMap (immersionLift I J hf) := by
    apply isProperMap_of_comp_of_t2 hlift continuous_proj
    simpa only [Function.comp_def, proj_immersionLift] using hproper
  refine ⟨fun K hK ↦ ?_⟩
  rw [immersionMeasure_def, smul_apply, Measure.map_apply hlift.measurable hK.measurableSet]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (hp.isCompact_preimage hK).measure_lt_top

/-- The first variation of an immersed-sheet measure is the multiplicity times the
integrated tangential divergence on the source. -/
theorem firstVariation_immersionMeasure [IsManifold J 2 N]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 1 f)
    (μ : Measure M) (m : ℕ) {X : (y : N) → TangentSpace J y}
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N))) :
    firstVariation J (immersionMeasure I J hf μ m) X =
      (m : ℝ) * ∫ x, tangentialDivergence J X (immersionLift I J hf x) ∂μ := by
  rw [immersionMeasure_def, firstVariation_def, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, integral_map_of_stronglyMeasurable
      (continuous_immersionLift I J hf hC).measurable
      (continuous_tangentialDivergence J hX).stronglyMeasurable]

omit [MeasurableSpace M] [BorelSpace M] in
/-- At the initial sheet of a family of immersions, the derivative of the relative
volume density is the ambient tangential divergence of the velocity field. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_family_tangentialDivergence
    [IsManifold I 2 M] [IsManifold J 2 N]
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hn : 1 ≤ n)
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    {Φ : ℝ → M → N} {t₀ : ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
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
  let b := stdOrthonormalBasis ℝ p.val.snd.range
  obtain ⟨a, hab⟩ := exists_basis_mfderiv_eq I J (hi t₀) x b.toBasis
  have ha i j : ⟪D (a i), D (a j)⟫_ℝ = if i = j then 1 else 0 := by
    rw [hab, hab]
    exact b.inner_eq_ite i j
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection J (M := N)
  have ht := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero J (M := N))
  have hD := g.hasDerivAt_relativeVolumeDensity_pullback_family hg hcov ht hn hΦ hi hx a ha
  have hf : MDifferentiableAt I J (Φ t₀) x :=
    (hΦ.curry_right.of_le (show (1 : ℕ∞ω) ≤ n + 1 from hn.trans le_self_add)).mdifferentiableAt
      one_ne_zero
  have hA := (CovariantDerivative.leviCivitaConnection J N).alongMap_pullback
    (J := I) (f := Φ t₀) (X := X) hf ((hX (Φ t₀ x)).mdifferentiableAt one_ne_zero)
  rw [hvel, hA] at hD
  convert hD using 1
  rw [tangentialDivergence_eq_sum_inner J X p b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hab i, real_inner_comm]
  -- The remaining terms use b through toBasis versus its orthonormal-basis coercion;
  -- p has base point Φ t₀ x by the definition of the lift.
  rfl

/-- The first variation of the lifted volume measure of a smooth sheet equals the derivative
of its relative volume, including the sheet's constant multiplicity. The family of immersions
may have noncompact source and is constant outside one compact set near the initial time.
This is the classical first-variation comparison of Simon, §§9 and 39, and Allard, §4. -/
theorem hasDerivAt_relativeVolume_pullback_firstVariation_immersionMeasure
    [IsManifold I 2 M] [IsManifold J 2 N] [BoundarylessManifold I M]
    [LindelofSpace M] [T2Space M]
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))
    (hn : 1 ≤ n)
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    {Φ : ℝ → M → N} {t₀ : ℝ} (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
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
  have hC : ContMDiff I J 1 (Φ t₀) := hΦ.curry_right.of_le (hn.trans le_self_add)
  have hdiv := (continuous_tangentialDivergence J hX).comp
    (continuous_immersionLift I J (hi t₀) hC)
  have hmeasure :
      (∫ x, tangentialDivergence J X (immersionLift I J (hi t₀) x) ∂μ) =
        ∫ x : WithMetric g₀, tangentialDivergence J X
          (immersionLift I J (hi t₀) x.ofWithMetric) ∂riemannianVolume I (WithMetric g₀) :=
    integral_map_of_stronglyMeasurable WithMetric.continuous_ofWithMetric.measurable
      hdiv.stronglyMeasurable
  have hD := (g.hasDerivAt_relativeVolume_pullback_of_isCompact hn hΦ hi hK hΦK).const_mul
    (m : ℝ)
  rw [firstVariation_immersionMeasure I J (hi t₀) hC μ m hX, hmeasure]
  convert hD using 2
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦
    (hasDerivAt_relativeVolumeDensity_pullback_family_tangentialDivergence I J g hn hg hΦ hi hX hvel
      (x := x.ofWithMetric) BoundarylessManifold.isInteriorPoint).deriv.symm

end TauCeti.grassmannBundle
