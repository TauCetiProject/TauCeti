/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.Sobolev.Map.PreferredChart

/-!
# Sobolev maps do not depend on Riemannian metrics

The class `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) and the weak differential
(`TauCeti.HasWeakMFDerivMap`) are defined in charts and involve no metric. For metrics `g` on `M`
and `h` on `N`, this file states it for the copies `TauCeti.WithMetric g` and
`TauCeti.WithMetric h`, which carry the charts of `M` and `N`: the map `f` read between the copies
is a member exactly when `f` is (`TauCeti.isSobolevMap_toWithMetric_comp_ofWithMetric_iff`), with
the same weak differentials (`TauCeti.hasWeakMFDerivMap_toWithMetric_comp_ofWithMetric_iff`). The
statements for a metric on only one of the two manifolds are given separately. The target model may
be infinite-dimensional.

The differentials of `ofWithMetric` and `toWithMetric` are the identity of the model space, so the
weak differential between the copies has the values of `Df`; it is written as a composite with these
differentials because the tangent spaces of a copy and of the manifold are formally different types.
-/

public section

open Bundle Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

open WithMetric

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {p : ℝ≥0∞} {n m : ℕ∞ω}

/-! ### A metric on the source -/

section Source

variable [IsManifold I 1 M] (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))

/-- The preferred charts of the copy of `M` carrying `g` have the targets of those of `M`. -/
private theorem extChartAt_target_ofWithMetric (x : WithMetric g) :
    (extChartAt I x).target = (extChartAt I x.ofWithMetric).target := by
  simp only [extChartAt_target, chartAt_eq, Homeomorph.transOpenPartialHomeomorph_target]

variable [MeasureTheory.MeasureSpace E] [OpensMeasurableSpace E]

/-- A map out of the copy of `M` carrying `g` is in `W^{1,p}_loc` exactly when it is as a map out of
`M`. -/
@[simp]
theorem isSobolevMap_comp_ofWithMetric_iff :
    IsSobolevMap I J p (f ∘ (ofWithMetric : WithMetric g → M)) ↔ IsSobolevMap I J p f :=
  ⟨fun hf ↦ hf.comp_of_extChartAt_symm_eq (θ := toWithMetric g) continuous_toWithMetric
      (fun x ↦ (extChartAt_target_ofWithMetric g (toWithMetric g x)).ge)
      fun _ _ _ ↦ (extChartAt_symm_apply _ _).symm,
    fun hf ↦ hf.comp_of_extChartAt_symm_eq continuous_ofWithMetric
      (fun x ↦ (extChartAt_target_ofWithMetric g x).le)
      fun _ _ _ ↦ congrArg ofWithMetric (extChartAt_symm_apply _ _)⟩

/-- `Df` is a weak differential of `f` exactly when `Df`, preceded by the differential of
`ofWithMetric`, is a weak differential of `f` read on the copy of `M` carrying `g`. -/
theorem hasWeakMFDerivMap_comp_ofWithMetric_iff :
    HasWeakMFDerivMap I J (f ∘ (ofWithMetric : WithMetric g → M))
        (fun x ↦ (Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x)) ↔
      HasWeakMFDerivMap I J f Df := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_of_extChartAt_symm_eq continuous_ofWithMetric
    (fun x ↦ (extChartAt_target_ofWithMetric g x).le)
    fun _ _ _ ↦ congrArg ofWithMetric (extChartAt_symm_apply _ _)⟩
  have hf' := hf.comp_of_extChartAt_symm_eq (θ := toWithMetric g) continuous_toWithMetric
    (fun x ↦ (extChartAt_target_ofWithMetric g (toWithMetric g x)).ge)
    fun _ _ _ ↦ (extChartAt_symm_apply _ _).symm
  have hD : (fun x : M ↦ ((Df (toWithMetric g x).ofWithMetric).comp
      (mfderiv I I ofWithMetric (toWithMetric g x))).comp (mfderiv I I (toWithMetric g) x)) = Df :=
    funext fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        mfderiv_ofWithMetric_mfderiv_toWithMetric]
  rwa [hD] at hf'

end Source

/-! ### A metric on the target -/

section Target

variable [IsManifold J 1 N] (h : ContMDiffRiemannianMetric J m E' (fun y : N ↦ TangentSpace J y))

/-- The preferred charts of the copy of `N` carrying `h` have the sources of those of `N`. -/
private theorem preimage_toWithMetric_extChartAt_source (y : N) :
    toWithMetric h ⁻¹' (extChartAt J (toWithMetric h y)).source = (extChartAt J y).source := by
  ext z
  simp only [extChartAt_source, mem_preimage, mem_chartAt_source_iff]

variable [MeasureTheory.MeasureSpace E]

/-- A map into the copy of `N` carrying `h` is in `W^{1,p}_loc` exactly when it is as a map into
`N`. -/
@[simp]
theorem isSobolevMap_toWithMetric_comp_iff :
    IsSobolevMap I J p (toWithMetric h ∘ f) ↔ IsSobolevMap I J p f :=
  isSobolevMap_comp_iff_of_extChartAt_eq (coe_homeomorph_symm h ▸ (homeomorph h).symm.isInducing)
    (preimage_toWithMetric_extChartAt_source h) fun _ _ ↦ extChartAt_apply _ _

/-- `Df` is a weak differential of `f` exactly when `Df`, followed by the differential of
`toWithMetric h`, is a weak differential of `f` read in the copy of `N` carrying `h`. -/
theorem hasWeakMFDerivMap_toWithMetric_comp_iff [OpensMeasurableSpace E] :
    HasWeakMFDerivMap I J (toWithMetric h ∘ f)
        (fun x ↦ (mfderiv J J (toWithMetric h) (f x)).comp (Df x)) ↔
      HasWeakMFDerivMap I J f Df :=
  hasWeakMFDerivMap_comp_iff_of_extChartAt_eq continuous_toWithMetric
    (preimage_toWithMetric_extChartAt_source h) fun _ _ ↦ extChartAt_apply _ _

end Target

/-! ### Metrics on both sides -/

section Both

variable [MeasureTheory.MeasureSpace E] [OpensMeasurableSpace E] [IsManifold I 1 M]
  [IsManifold J 1 N] (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (h : ContMDiffRiemannianMetric J m E' (fun y : N ↦ TangentSpace J y))

/-- **Metric independence.** For metrics `g` on `M` and `h` on `N`, the map `f` read between the
copies of `M` and `N` carrying these metrics is in `W^{1,p}_loc` exactly when `f` is. -/
theorem isSobolevMap_toWithMetric_comp_ofWithMetric_iff :
    IsSobolevMap I J p (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M)) ↔
      IsSobolevMap I J p f :=
  (isSobolevMap_toWithMetric_comp_iff h).trans (isSobolevMap_comp_ofWithMetric_iff g)

/-- **Metric independence of the weak differential.** For metrics `g` on `M` and `h` on `N`, `Df`
is a weak differential of `f` exactly when it is one of `f` read between the copies of `M` and `N`
carrying these metrics, composed with the differentials of `ofWithMetric` and `toWithMetric h`,
which are the identities of the model spaces. -/
theorem hasWeakMFDerivMap_toWithMetric_comp_ofWithMetric_iff :
    HasWeakMFDerivMap I J (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
        (fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) ↔
      HasWeakMFDerivMap I J f Df :=
  (hasWeakMFDerivMap_toWithMetric_comp_iff (f := f ∘ (ofWithMetric : WithMetric g → M))
    (Df := fun x ↦ (Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x)) h).trans
      (hasWeakMFDerivMap_comp_ofWithMetric_iff g)

end Both

end TauCeti
