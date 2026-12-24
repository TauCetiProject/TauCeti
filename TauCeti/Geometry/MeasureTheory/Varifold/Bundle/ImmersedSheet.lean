/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Projection

/-!
# The tangent-plane measure of an immersed sheet

At a source point where a map has injective differential, the map lifts to the ambient
Grassmann bundle by taking the range of its differential. For an immersion, the scaled
pushforward of a source measure by this lift is the measure of the immersed sheet with a
constant natural multiplicity `m`. Its weight is `m` times the ambient pushforward of the
source measure. For a proper `C¹` immersion and a source measure finite on compact sets, the
immersed-sheet measure is finite on compact sets.

At an interior source point, the derivative of the relative volume density of a family of
immersions is the tangential divergence of an ambient field agreeing with the velocity near
that point. For a jointly `C^(n+1)` family of immersions, `n ≥ 1`, fixed outside a compact set
of interior points near the initial time, the derivative of `m` times the relative volume is
the weak first variation of the lifted volume measure. The ambient field is `C¹` and agrees
with the family velocity at the initial time. This identifies the classical first variation
of volume with the Grassmann-bundle varifold first variation, including multiplicity.

## Main results

* `TauCeti.grassmannBundle.immersionLift`: the tangent plane of a map at a point where its
  differential is injective.
* `TauCeti.grassmannBundle.continuous_immersionLift`: the lift of a `C¹` immersion is continuous.
* `TauCeti.grassmannBundle.immersionMeasure`: the measure of an immersed sheet with
  multiplicity.
* `TauCeti.grassmannBundle.weight_immersionMeasure`: its weight is the multiplicity times the
  ambient pushforward of the source measure.
* `TauCeti.grassmannBundle.isFiniteMeasureOnCompacts_immersionMeasure`: for a proper `C¹`
  immersion and a source measure finite on compact sets, it is finite on compact sets.
* `TauCeti.grassmannBundle.firstVariation_immersionMeasure`: its first variation is the
  multiplicity times the integral over the source of the tangential divergence at the lift.
* `TauCeti.grassmannBundle.tangentialDivergence_immersionLift_eq_zero_of_eventuallyEq_zero`: the
  tangential divergence at the lift vanishes for a field vanishing along the map near the point.
* `TauCeti.grassmannBundle.tangentialDivergence_immersionLift_eq_zero_of_notMem`: it vanishes for
  the velocity of a family at a point outside a closed set off which the family is stationary.
* `hasDerivAt_relativeVolumeDensity_pullback_family_tangentialDivergence`, in
  `Bundle.ContMDiffRiemannianMetric`: the derivative of the relative volume density at an
  interior point equals the tangential divergence at the lift.
* `hasDerivAt_relativeVolume_pullback_firstVariation_immersionMeasure`, in
  `Bundle.ContMDiffRiemannianMetric`: the derivative of the multiplicity times the relative
  volume equals the first variation of the immersed-sheet measure.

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
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {f : M → N} {x : M}

local notation "P" => grassmannBundle F (TangentSpace J : N → Type _) (finrank ℝ E)

/-- The base point and tangent plane of a map at a source point where its differential is
injective. -/
def immersionLift (hx : Injective (mfderiv I J f x)) : P :=
  ⟨TotalSpace.mk' _ (f x) (mfderiv I J f x).range.starProjection,
    mem_grassmannBundle.mpr (Euclidean.starProjection_mem_grassmannian_iff.mpr (by
      rw [LinearMap.finrank_range_of_inj hx]
      -- TangentSpace I x is the model space E, so their finranks agree definitionally.
      exact (rfl : finrank ℝ (TangentSpace I x) = finrank ℝ E)))⟩

/-- The lift projects to the image point. -/
@[simp] theorem proj_immersionLift (hx : Injective (mfderiv I J f x)) :
    proj (immersionLift I J hx) = f x := by
  simp [immersionLift, proj_apply]

/-- The projection in the lifted plane is the range projection of the differential. -/
@[simp] theorem snd_immersionLift (hx : Injective (mfderiv I J f x)) :
    (immersionLift I J hx).val.snd = (mfderiv I J f x).range.starProjection := by
  unfold immersionLift
  rfl

/-- The lifted plane is the range of the differential. -/
theorem range_snd_immersionLift (hx : Injective (mfderiv I J f x)) :
    (immersionLift I J hx).val.snd.range = (mfderiv I J f x).range := by
  unfold immersionLift
  exact Submodule.range_starProjection _

/-- A basis of the tangent plane of the lift pulls back to a source tangent basis
whose image under the differential is the prescribed basis. -/
private theorem exists_basis_mfderiv_eq (hx : Injective (mfderiv I J f x))
    {ι : Type*} (b : Basis ι ℝ (immersionLift I J hx).val.snd.range) :
    ∃ a : Basis ι ℝ (TangentSpace I x),
      ∀ i, mfderiv I J f x (a i) = (b i : TangentSpace J (immersionLift I J hx).val.proj) := by
  let e : TangentSpace I x ≃ₗ[ℝ] (immersionLift I J hx).val.snd.range :=
    (LinearEquiv.ofInjective (mfderiv I J f x).toLinearMap hx).trans
      (LinearEquiv.ofEq _ _ (range_snd_immersionLift I J hx).symm)
  refine ⟨b.map e.symm, fun i ↦ ?_⟩
  rw [Basis.map_apply]
  -- The range lives in the tangent space at the base point of the lift, which is `f x`;
  -- `ofEq` does not change the underlying vector.
  exact (LinearEquiv.ofInjective_apply _ _).symm.trans
    ((LinearEquiv.coe_ofEq_apply (range_snd_immersionLift I J hx).symm _).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (b i))))

variable [IsManifold J 1 N]

/-- The lift is continuous for a `C¹` immersion. -/
theorem continuous_immersionLift [IsManifold I 1 M]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 1 f) :
    Continuous fun x ↦ immersionLift I J (hf x) :=
  (hC.starProjection_range_mfderiv (n := 0) (by norm_num) hf).continuous.subtype_mk _

/-- If a field `W` along `f` agrees near `x` with an ambient field `X`, the tangential divergence
of `X` at the lift is the sum of the diagonal covariant derivatives of `W` along a source basis
whose image under the differential is orthonormal. -/
private theorem exists_basis_tangentialDivergence_immersionLift_eq_sum [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hx : Injective (mfderiv I J f x)) (hf : MDifferentiableAt I J f x)
    {X : (y : N) → TangentSpace J y}
    (hX : MDifferentiableAt J J.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)) (f x))
    {W : (y : M) → TangentSpace J (f y)} (hW : ∀ᶠ y in 𝓝 x, W y = X (f y)) :
    ∃ a : Basis (Fin (finrank ℝ (immersionLift I J hx).val.snd.range)) ℝ (TangentSpace I x),
      (∀ i j, ⟪mfderiv I J f x (a i), mfderiv I J f x (a j)⟫_ℝ = if i = j then 1 else 0) ∧
      tangentialDivergence J X (immersionLift I J hx) =
        ∑ i, ⟪(CovariantDerivative.leviCivitaConnection J N).alongMap I f W x (a i),
          mfderiv I J f x (a i)⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ (immersionLift I J hx).val.snd.range
  obtain ⟨a, hab⟩ := exists_basis_mfderiv_eq I J hx b.toBasis
  simp only [OrthonormalBasis.coe_toBasis] at hab
  refine ⟨a, fun i j ↦ ?_, ?_⟩
  · rw [hab, hab]
    exact b.inner_eq_ite i j
  have hA := ((CovariantDerivative.leviCivitaConnection J N).alongMap_congr (J := I) (f := f) W
    (W := fun y ↦ X (f y)) hW).trans
      ((CovariantDerivative.leviCivitaConnection J N).alongMap_pullback (J := I) (f := f) (X := X)
        hf hX)
  rw [hA, tangentialDivergence_eq_sum_inner J X _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, hab i, real_inner_comm]
  -- The lift has base point f x by definition, so both sides use the same tangent space.
  rfl

variable [MeasurableSpace M]

omit [MeasurableSpace M] in
/-- If an ambient field vanishes along a map near a point where the differential of the map is
injective, its tangential divergence vanishes on the lifted tangent plane there. -/
theorem tangentialDivergence_immersionLift_eq_zero_of_eventuallyEq_zero [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hx : Injective (mfderiv I J f x)) {X : (y : N) → TangentSpace J y}
    (hX : MDifferentiableAt J J.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)) (f x))
    (hzero : ∀ᶠ y in 𝓝 x, X (f y) = 0) :
    tangentialDivergence J X (immersionLift I J hx) = 0 := by
  by_cases hf : MDifferentiableAt I J f x
  swap
  · -- The differential is zero by convention, so the tangent plane is zero.
    have h0 : (mfderiv I J f x).range.starProjection = 0 := by
      rw [mfderiv_zero_of_not_mdifferentiableAt hf]
      simp
    have hP : (immersionLift I J hx).val.snd = 0 := (snd_immersionLift I J hx).trans h0
    rw [tangentialDivergence_def, hP]
    simp
  obtain ⟨_, -, hsum⟩ := exists_basis_tangentialDivergence_immersionLift_eq_sum I J hx hf hX
    (W := (0 : (y : M) → TangentSpace J (f y))) (hzero.mono fun _ h ↦ h.symm)
  simpa only [CovariantDerivative.alongMap_zero, zero_apply, inner_zero_left,
    Finset.sum_const_zero] using hsum

omit [MeasurableSpace M] in
/-- If the maps of a family near `t₀` all agree outside a closed set `K`, and an ambient field
extends the velocity of the family at `t₀` near a point outside `K`, then the tangential divergence
of the field vanishes on the lifted tangent plane at that point. -/
theorem tangentialDivergence_immersionLift_eq_zero_of_notMem [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)] {Φ : ℝ → M → N} {t₀ : ℝ}
    (hx : Injective (mfderiv I J (Φ t₀) x)) {X : (y : N) → TangentSpace J y}
    (hX : MDifferentiableAt J J.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)) (Φ t₀ x))
    (hvel : ∀ᶠ y in 𝓝 x, familyVariationField J Φ t₀ y = X (Φ t₀ y)) {K : Set M}
    (hK : IsClosed K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ y ∉ K, Φ t y = Φ t₀ y) (hxK : x ∉ K) :
    tangentialDivergence J X (immersionLift I J hx) = 0 := by
  refine tangentialDivergence_immersionLift_eq_zero_of_eventuallyEq_zero I J hx hX ?_
  filter_upwards [hvel, hK.isOpen_compl.mem_nhds hxK] with y hy hyK
  rw [← hy, familyVariationField_eq_zero (hΦK.mono fun t ht ↦ ht y hyK)]

/-- The measure of an immersed sheet with a source measure and a constant natural
multiplicity `m`: the pushforward of the source measure by the lift, scaled by `m`.
When the lift is measurable, it gives the planes over a set `m` times the source measure of
their preimage (`immersionMeasure_apply`; Simon, §38). For a proper `C¹` immersion and a source
measure finite on compact sets, it is finite on compact sets
(`isFiniteMeasureOnCompacts_immersionMeasure`). -/
def immersionMeasure (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ) :
    Measure P :=
  (m : ℝ≥0∞) • μ.map fun x ↦ immersionLift I J (hf x)

/-- The immersed-sheet measure is the scaled pushforward by the lift. -/
theorem immersionMeasure_def (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ) :
    immersionMeasure I J hf μ m = (m : ℝ≥0∞) • μ.map fun x ↦ immersionLift I J (hf x) :=
  (rfl)

/-- The immersed-sheet measure of a measurable set of planes is the multiplicity times the
source measure of its preimage under the lift. -/
theorem immersionMeasure_apply (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ)
    (hlift : AEMeasurable (fun x ↦ immersionLift I J (hf x)) μ) {s : Set P}
    (hs : MeasurableSet s) :
    immersionMeasure I J hf μ m s = m * μ ((fun x ↦ immersionLift I J (hf x)) ⁻¹' s) := by
  rw [immersionMeasure_def, smul_apply, Measure.map_apply_of_aemeasurable hlift hs,
    smul_eq_mul]

/-- Restricting an immersed-sheet measure to a measurable set of planes restricts the source
measure to the preimage of that set under the lift. -/
theorem immersionMeasure_restrict (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M)
    (m : ℕ) (hlift : AEMeasurable (fun x ↦ immersionLift I J (hf x)) μ) {s : Set P}
    (hs : MeasurableSet s) :
    (immersionMeasure I J hf μ m).restrict s =
      immersionMeasure I J hf (μ.restrict ((fun x ↦ immersionLift I J (hf x)) ⁻¹' s)) m := by
  rw [immersionMeasure_def, immersionMeasure_def, Measure.restrict_smul,
    Measure.restrict_map_of_aemeasurable hlift hs]

/-- The weight of an immersed-sheet measure is the multiplicity times the corresponding
pushforward on the base. -/
@[simp] theorem weight_immersionMeasure [MeasurableSpace N] [BorelSpace N]
    (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ)
    (hlift : AEMeasurable (fun x ↦ immersionLift I J (hf x)) μ) :
    weight (immersionMeasure I J hf μ m) = (m : ℝ≥0∞) • μ.map f := by
  rw [immersionMeasure_def, weight_smul, weight_def,
    AEMeasurable.map_map_of_aemeasurable measurable_proj.aemeasurable hlift]
  simp only [Function.comp_def, proj_immersionLift]

/-- A proper `C¹` immersion sends a source measure finite on compact sets to an immersed-sheet
measure finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_immersionMeasure [OpensMeasurableSpace M] [T2Space N]
    [IsManifold I 1 M] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hf : ∀ x, Injective (mfderiv I J f x)) (hC : ContMDiff I J 1 f) (hproper : IsProperMap f)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] (m : ℕ) :
    IsFiniteMeasureOnCompacts (immersionMeasure I J hf μ m) := by
  have hlift := continuous_immersionLift I J hf hC
  have hp : IsProperMap fun x ↦ immersionLift I J (hf x) := by
    apply isProperMap_of_comp_of_t2 hlift continuous_proj
    simpa only [Function.comp_def, proj_immersionLift] using hproper
  refine ⟨fun K hK ↦ ?_⟩
  rw [immersionMeasure_apply I J hf μ m hlift.aemeasurable hK.measurableSet]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (hp.isCompact_preimage hK).measure_lt_top

/-- The first variation of an immersed-sheet measure is the multiplicity times the
integrated tangential divergence on the source. -/
theorem firstVariation_immersionMeasure [IsManifold J 2 N]
    [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
    (hf : ∀ x, Injective (mfderiv I J f x)) (μ : Measure M) (m : ℕ)
    (X : (y : N) → TangentSpace J y)
    (hlift : AEMeasurable (fun x ↦ immersionLift I J (hf x)) μ)
    (hX : AEStronglyMeasurable (tangentialDivergence J X)
      (μ.map fun x ↦ immersionLift I J (hf x))) :
    firstVariation J (immersionMeasure I J hf μ m) X =
      (m : ℝ) * ∫ x, tangentialDivergence J X (immersionLift I J (hf x)) ∂μ := by
  rw [immersionMeasure_def, firstVariation_def, integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, integral_map hlift hX]

end TauCeti.grassmannBundle

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.grassmannBundle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace G N]
  [IsManifold I 2 M] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {n : ℕ∞ω} {Φ : ℝ → M → N} {t₀ : ℝ} {X : (y : N) → TangentSpace J y}

/-- At an interior source point, the derivative of the relative volume density of a family of
immersions at the initial sheet is the ambient tangential divergence of a field which is
differentiable at the image point and agrees with the family velocity near the source point. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_family_tangentialDivergence
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (hn : 1 ≤ n)
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hi : ∀ t x, Injective (mfderiv I J (Φ t) x)) {x : M}
    (hX : MDifferentiableAt J J.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)) (Φ t₀ x))
    (hvel : ∀ᶠ y in 𝓝 x, familyVariationField J Φ t₀ y = X (Φ t₀ y))
    (hx : I.IsInteriorPoint x) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolumeDensity
        (g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hi t₀))
        (g.pullback (Φ t) (hΦ.curry_right (x := t)) (hi t)) x)
      (tangentialDivergence J X (immersionLift I J (hi t₀ x))) t₀ := by
  obtain ⟨a, ha, hdiv⟩ := exists_basis_tangentialDivergence_immersionLift_eq_sum I J (hi t₀ x)
    (hΦ.curry_right.mdifferentiableAt (by simp)) hX hvel
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection J (M := N)
  have ht := (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero J (M := N))
  rw [hdiv]
  exact g.hasDerivAt_relativeVolumeDensity_pullback_family hg hcov ht hn hΦ hi hx a ha

/-- **First variation of an immersed sheet.** The first variation of the lifted volume measure
of a smooth sheet with constant multiplicity `m` is the derivative of `m` times its relative
volume. The family of immersions may have noncompact source with boundary, provided it is
constant outside one compact set of interior points near the initial time. This is the
classical first-variation comparison of Simon, §§9 and 39, and Allard, §4. -/
theorem hasDerivAt_relativeVolume_pullback_firstVariation_immersionMeasure
    [LindelofSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (g : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y)) (hn : 1 ≤ n)
    (hg : ∀ y (v w : TangentSpace J y), g.inner y v w = ⟪v, w⟫_ℝ)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hi : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hX : ContMDiff J J.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle J N)))
    (hvel : familyVariationField J Φ t₀ = fun y ↦ X (Φ t₀ y))
    {K : Set M} (hK : IsCompact K) (hKint : ∀ x ∈ K, I.IsInteriorPoint x)
    (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ K, Φ t x = Φ t₀ x) (m : ℕ) :
    let g₀ := g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hi t₀)
    let μ := (riemannianVolume I (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (m : ℝ) * ContMDiffRiemannianMetric.relativeVolume g₀
        (g.pullback (Φ t) (hΦ.curry_right (x := t)) (hi t)))
      (firstVariation J (immersionMeasure I J (hi t₀) μ m) X) t₀ := by
  intro g₀ μ
  have hC : ContMDiff I J 1 (Φ t₀) := hΦ.curry_right.of_le (hn.trans le_self_add)
  have hlift := continuous_immersionLift I J (hi t₀) hC
  have hdiv := (continuous_tangentialDivergence J hX).comp hlift
  have hmeasure :
      (∫ x, tangentialDivergence J X (immersionLift I J (hi t₀ x)) ∂μ) =
        ∫ x : WithMetric g₀, tangentialDivergence J X
          (immersionLift I J (hi t₀ x.ofWithMetric)) ∂riemannianVolume I (WithMetric g₀) :=
    integral_map_of_stronglyMeasurable WithMetric.continuous_ofWithMetric.measurable
      hdiv.stronglyMeasurable
  have hD := (g.hasDerivAt_relativeVolume_pullback_of_isCompact hn hΦ hi hK hΦK).const_mul
    (m : ℝ)
  rw [firstVariation_immersionMeasure I J (hi t₀) μ m X hlift.aemeasurable
    (continuous_tangentialDivergence J hX).aestronglyMeasurable, hmeasure]
  convert hD using 2
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z.ofWithMetric ∈ K
  · exact (g.hasDerivAt_relativeVolumeDensity_pullback_family_tangentialDivergence hn hg hΦ hi
      ((hX _).mdifferentiableAt one_ne_zero) (.of_forall (congrFun hvel))
      (hKint _ hz)).deriv.symm
  -- Off `K` the sheet does not move near `z`: the density is constant and the field vanishes.
  have hconst : (fun s ↦ relativeVolumeDensity g₀
      (g.pullback (Φ s) (hΦ.curry_right (x := s)) (hi s)) z.ofWithMetric) =ᶠ[𝓝 t₀]
        fun _ ↦ 1 := by
    filter_upwards [g.eventually_forall_notMem_pullback_inner_eq hΦ hi hK.isClosed hΦK]
      with s hs
    rw [relativeVolumeDensity_congr _ _ rfl (hs _ hz), relativeVolumeDensity_self]
  exact (tangentialDivergence_immersionLift_eq_zero_of_notMem I J (hi t₀ z.ofWithMetric)
    ((hX _).mdifferentiableAt one_ne_zero) (.of_forall (congrFun hvel)) hK.isClosed hΦK hz).trans
    (hconst.deriv_eq.trans (deriv_const t₀ 1)).symm

end Bundle.ContMDiffRiemannianMetric
