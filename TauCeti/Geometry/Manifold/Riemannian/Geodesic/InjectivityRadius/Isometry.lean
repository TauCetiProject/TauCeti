/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Rescale
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Behavior of the injectivity radius under isometries and metric rescaling

Smooth Riemannian isometries preserve `inj(p)` and `inj(M)`; consequently `inj` is constant and
strictly positive on boundaryless homogeneous Riemannian manifolds. Multiplying a smooth metric
`g` by `c > 0`
multiplies both `inj(p)` and `inj(M)` by `ENNReal.ofReal √c` (proved in both `TauCeti.WithMetric`
and `letI` forms). A local Riemannian isometry carries a normal ball
to a normal ball if it is injective on the exponential image. At a geodesically complete point
of a boundaryless Hausdorff source, the target injectivity radius is at most the source radius.

## Main results

* `TauCeti.RiemannianIsometry.injectivityRadiusAt_apply`,
  `TauCeti.RiemannianIsometry.injectivityRadius_eq`: invariance under Riemannian isometries.
* `TauCeti.IsLocalRiemannianIsometry.isNormalDomain_ball_iff`: for a ball in the source
  exponential domain, a normal ball in the target corresponds to a normal ball in the source on
  whose exponential image the local Riemannian isometry is injective.
* `TauCeti.IsLocalRiemannianIsometry.injectivityRadiusAt_le`: comparison of the target and
  source injectivity radii at a geodesically complete source point.
* `TauCeti.injectivityRadius_eq_injectivityRadiusAt_of_isPretransitive`,
  `TauCeti.injectivityRadius_pos_of_isPretransitive`: constancy and positivity on homogeneous
  Riemannian manifolds.
* `TauCeti.WithMetric.injectivityRadiusAt_toWithMetric`,
  `TauCeti.WithMetric.injectivityRadius_eq`,
  `TauCeti.WithMetric.injectivityRadiusAt_congr`,
  `TauCeti.WithMetric.injectivityRadius_congr`,
  `Bundle.ContMDiffRiemannianMetric.injectivityRadiusAt_eq_withMetric`,
  `Bundle.ContMDiffRiemannianMetric.injectivityRadius_eq_withMetric`: `WithMetric` transport and
  congruence.
* `TauCeti.WithMetric.injectivityRadiusAt_rescale_const`,
  `TauCeti.WithMetric.injectivityRadius_rescale_const`, and their `letI` counterparts in
  `Bundle.ContMDiffRiemannianMetric`: scaling by `√c` under `g ↦ c g`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 2nd ed., World Scientific (2007),
  Definition 4.1.23, p. 151.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapters 5,
  6, and 10.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Function Manifold Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

/-! ### Invariance under smooth Riemannian isometries -/

namespace TauCeti.RiemannianIsometry

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- **Isometry invariance of the pointwise injectivity radius.** -/
@[simp] theorem injectivityRadiusAt_apply (Φ : RiemannianIsometry I J M N) (p : M) :
    injectivityRadiusAt J N (Φ p) = injectivityRadiusAt I M p := by
  simp only [injectivityRadiusAt_def, Φ.isNormalDomain_ball_iff]

/-- **Isometry invariance of the global injectivity radius.** -/
theorem injectivityRadius_eq (Φ : RiemannianIsometry I J M N) :
    injectivityRadius J N = injectivityRadius I M := by
  rw [injectivityRadius_def, injectivityRadius_def, ← Φ.surjective.iInf_comp]
  exact iInf_congr fun p ↦ Φ.injectivityRadiusAt_apply p

end TauCeti.RiemannianIsometry

/-! ### Transfer along local Riemannian isometries -/

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  {f : M → N} {p : M} {r : ℝ}

private theorem mem_ball_zero_iff_linearIsometryEquiv
    (e : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace J (f p)) (v : TangentSpace I p) :
    e v ∈ Metric.ball 0 r ↔ v ∈ Metric.ball 0 r := by
  simp only [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

/-- A normal ball projects to a normal ball if the projection is injective on its image. -/
theorem isNormalDomain_ball_of_injOn
    (hf : IsLocalRiemannianIsometry I J f)
    (hM : IsNormalDomain I M p (Metric.ball 0 r))
    (hinj : InjOn f (riemannianExp I M p '' Metric.ball 0 r)) :
    IsNormalDomain J N (f p) (Metric.ball 0 r) := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv p
  have hcomm (v : TangentSpace I p) (hv : v ∈ Metric.ball 0 r) :
      riemannianExp J N (f p) (e v) = f (riemannianExp I M p v) := by
    rw [he v, hf.riemannianExp_mfderiv_of_mem (hM.subset_expDomain hv)]
  have hl : IsLocalDiffeomorphOn I J ∞ f (riemannianExp I M p '' Metric.ball 0 r) := by
    rintro ⟨_, v, hv, rfl⟩
    have hi := ((hM.isLocalDiffeomorphOn ⟨v, hv⟩).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
    obtain ⟨e', he'⟩ := hf.isInvertible_mfderiv (riemannianExp I M p v)
    exact isLocalDiffeomorphAt_of_mfderiv_eq hf.contMDiff.contMDiffOn isOpen_univ
      (mem_univ _) hi (by simp) he'
  simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.image_ball, map_zero] using
    hM.image_of_isLocalDiffeomorphOn f hl e.toContinuousLinearEquiv hcomm hinj

variable [I.Boundaryless] [T2Space M]

/-- A normal ball lifts if the corresponding ball lies in the source exponential domain.
The projection is injective on the exponential image of the lifted ball. -/
theorem isNormalDomain_ball_and_injOn_of_isNormalDomain_ball
    (hf : IsLocalRiemannianIsometry I J f) (hp : Metric.ball 0 r ⊆ expDomain I M p)
    (hN : IsNormalDomain J N (f p) (Metric.ball 0 r)) :
    IsNormalDomain I M p (Metric.ball 0 r) ∧
      InjOn f (riemannianExp I M p '' Metric.ball 0 r) := by
  have hr : 0 < r := by simpa using hN.zero_mem
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv p
  have heB := mem_ball_zero_iff_linearIsometryEquiv (r := r) e
  have hcomm : EqOn (riemannianExp J N (f p) ∘ e) (f ∘ riemannianExp I M p) (Metric.ball 0 r) := by
    intro v hv
    exact (congrArg (riemannianExp J N (f p)) (he v)).trans
      (hf.riemannianExp_mfderiv_of_mem (hp hv))
  have hinj : InjOn (f ∘ riemannianExp I M p) (Metric.ball 0 r) := by
    refine InjOn.congr ?_ hcomm
    exact fun u hu v hv huv ↦ e.injective (hN.injOn ((heB u).2 hu) ((heB v).2 hv) huv)
  refine ⟨⟨Metric.isOpen_ball, Metric.mem_ball_self hr,
    (convex_ball _ _).starConvex (Metric.mem_ball_self hr),
    fun u hu v hv huv ↦ hinj hu hv (congrArg f huv), ?_⟩, ?_⟩
  · rintro ⟨v, hv⟩
    have He : IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace J (f p)) ∞ e v := by
      simpa only [ContinuousLinearEquiv.coe_toDiffeomorph,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v
    have H := IsLocalDiffeomorphAt.comp (hf := He)
      (hg := hN.isLocalDiffeomorphOn ⟨e v, (heB v).2 hv⟩)
    have heq := hcomm.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hv)
    exact (H.congr_of_eventuallyEq heq.symm).of_comp_left
      (hf.isLocalDiffeomorph (n := ∞) (by simp) le_rfl (riemannianExp I M p v))
      (continuousAt_riemannianExp (hp hv))
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    exact congrArg (riemannianExp I M p) (hinj hu hv h)

/-- For a local Riemannian isometry and a ball in the source exponential domain, a normal ball
in the target corresponds to a normal ball in the source on whose exponential image the map
is injective. -/
theorem isNormalDomain_ball_iff (hf : IsLocalRiemannianIsometry I J f)
    (hp : Metric.ball 0 r ⊆ expDomain I M p) :
    IsNormalDomain J N (f p) (Metric.ball 0 r) ↔
      IsNormalDomain I M p (Metric.ball 0 r) ∧
        InjOn f (riemannianExp I M p '' Metric.ball 0 r) :=
  ⟨hf.isNormalDomain_ball_and_injOn_of_isNormalDomain_ball hp,
    fun h ↦ hf.isNormalDomain_ball_of_injOn h.1 h.2⟩

/-- At a geodesically complete source point, the projected point has no larger
injectivity radius. -/
theorem injectivityRadiusAt_le (hf : IsLocalRiemannianIsometry I J f)
    (hp : IsGeodesicallyCompleteAt I M p) :
    injectivityRadiusAt J N (f p) ≤ injectivityRadiusAt I M p := by
  rw [injectivityRadiusAt_def]
  refine iSup₂_le fun s hs ↦ ?_
  exact (hf.isNormalDomain_ball_and_injOn_of_isNormalDomain_ball
    (by rw [expDomain_eq_univ_iff.2 hp]; exact subset_univ _) hs).1
    |>.ofReal_le_injectivityRadiusAt

end TauCeti.IsLocalRiemannianIsometry

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An element of a group acting smoothly by Riemannian isometries preserves the pointwise
injectivity radius. -/
theorem injectivityRadiusAt_smul {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M]
    (a : G) (ha : ∀ (y : M) (v w : TangentSpace I y),
      inner ℝ (mfderiv I I (a • ·) y v) (mfderiv I I (a • ·) y w) = inner ℝ v w) (x : M) :
    injectivityRadiusAt I M (a • x) = injectivityRadiusAt I M x := by
  simpa only [RiemannianIsometry.coe_constSMul] using
    (RiemannianIsometry.constSMul a ha).injectivityRadiusAt_apply x

/-- On a homogeneous Riemannian manifold (`MulAction.IsPretransitive (Isom I M) M`), the pointwise
injectivity radius is independent of the basepoint. -/
theorem injectivityRadiusAt_eq_of_isPretransitive
    [MulAction.IsPretransitive (Isom I M) M] (p q : M) :
    injectivityRadiusAt I M p = injectivityRadiusAt I M q :=
  let ⟨Φ, hΦ⟩ := MulAction.exists_smul_eq (Isom I M) q p
  hΦ ▸ Φ.injectivityRadiusAt_apply q

/-- On a homogeneous Riemannian manifold, the global injectivity radius equals the pointwise
injectivity radius at any point. -/
theorem injectivityRadius_eq_injectivityRadiusAt_of_isPretransitive
    [MulAction.IsPretransitive (Isom I M) M] (p : M) :
    injectivityRadius I M = injectivityRadiusAt I M p :=
  le_antisymm (injectivityRadius_le p) (le_injectivityRadius_iff.2 fun q ↦
    (injectivityRadiusAt_eq_of_isPretransitive q p).ge)

/-- Every boundaryless homogeneous Riemannian manifold (even empty, with `inj(M) = ⊤`) has
strictly positive global injectivity radius. -/
theorem injectivityRadius_pos_of_isPretransitive [I.Boundaryless]
    [MulAction.IsPretransitive (Isom I M) M] : 0 < injectivityRadius I M := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨p⟩⟩
  · simp
  · exact injectivityRadius_eq_injectivityRadiusAt_of_isPretransitive (I := I) p ▸
      injectivityRadiusAt_pos p

end TauCeti

/-! ### `WithMetric` transport and constant rescaling -/

namespace TauCeti.WithMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section RiemannianIsometry

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (hg : ∀ x (v w : TangentSpace I x), inner ℝ v w = g.inner x v w)

include hg

/-- The pointwise injectivity radius on `WithMetric g` agrees with that on `M` when `M` carries the
inner product of `g`. -/
theorem injectivityRadiusAt_toWithMetric [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M) :
    injectivityRadiusAt I (WithMetric g) (toWithMetric g p) = injectivityRadiusAt I M p := by
  simpa only [riemannianIsometryOfInner_apply, ofWithMetric_toWithMetric] using
    ((riemannianIsometryOfInner g hg).injectivityRadiusAt_apply (toWithMetric g p)).symm

/-- The global injectivity radius on `WithMetric g` agrees with that on `M` when `M` carries the
inner product of `g`. -/
theorem injectivityRadius_eq [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    injectivityRadius I (WithMetric g) = injectivityRadius I M :=
  (riemannianIsometryOfInner g hg).injectivityRadius_eq.symm

end RiemannianIsometry

section InnerEq

variable (g₁ g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (h : ∀ x (v w : TangentSpace I x), g₁.inner x v w = g₂.inner x v w)

include h

/-- Pointwise equal smooth Riemannian metrics have equal pointwise injectivity radius on their
`WithMetric` copies. -/
theorem injectivityRadiusAt_congr [T2Space M] (p : M) :
    injectivityRadiusAt I (WithMetric g₁) (toWithMetric g₁ p) =
      injectivityRadiusAt I (WithMetric g₂) (toWithMetric g₂ p) := by
  simpa only [riemannianIsometryOfInnerEq_apply, ofWithMetric_toWithMetric] using
    ((riemannianIsometryOfInnerEq g₁ g₂ h).injectivityRadiusAt_apply (toWithMetric g₁ p)).symm

/-- Pointwise equal smooth Riemannian metrics have equal global injectivity radius on their
`WithMetric` copies. -/
theorem injectivityRadius_congr [T2Space M] :
    injectivityRadius I (WithMetric g₁) = injectivityRadius I (WithMetric g₂) :=
  (riemannianIsometryOfInnerEq g₁ g₂ h).injectivityRadius_eq.symm

end InnerEq

section Rescale

variable (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  [I.Boundaryless] [T2Space M]

/-- **Scaling of the pointwise injectivity radius (`WithMetric` form).** Multiplying a smooth
Riemannian metric `g` by a positive constant `c` multiplies `inj(p)` by `ENNReal.ofReal √c`. -/
@[simp] theorem injectivityRadiusAt_rescale_const {c : ℝ} (hc : 0 < c) (p : M) :
    injectivityRadiusAt I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc))
        (toWithMetric _ p) =
      ENNReal.ofReal √c * injectivityRadiusAt I (WithMetric g) (toWithMetric g p) := by
  have hsqrt : 0 < √c := Real.sqrt_pos.2 hc
  refine le_antisymm ?_ ?_
  · rw [injectivityRadiusAt_def]; refine iSup₂_le fun r hr ↦ ?_
    have hr_eq : ENNReal.ofReal r = ENNReal.ofReal √c * ENNReal.ofReal (r / √c) := by
      rw [← ENNReal.ofReal_mul hsqrt.le, mul_div_cancel₀ _ hsqrt.ne']
    exact hr_eq ▸ mul_le_mul_of_nonneg_left
      ((isNormalDomain_ball_rescale_const_iff g hc p r).1 hr).ofReal_le_injectivityRadiusAt zero_le
  · rw [injectivityRadiusAt_def, ENNReal.mul_iSup]; simp_rw [ENNReal.mul_iSup]
    refine iSup₂_le fun s hs ↦ ?_; rw [← ENNReal.ofReal_mul hsqrt.le]
    exact ((isNormalDomain_ball_rescale_const_iff g hc p (√c * s)).2
      (by rwa [mul_div_cancel_left₀ s hsqrt.ne'])).ofReal_le_injectivityRadiusAt

/-- **Scaling of the global injectivity radius (`WithMetric` form).** Multiplying a smooth
Riemannian metric `g` by a positive constant `c` multiplies `inj(M)` by `ENNReal.ofReal √c`. -/
@[simp] theorem injectivityRadius_rescale_const {c : ℝ} (hc : 0 < c) :
    injectivityRadius I (WithMetric (g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc)) =
      ENNReal.ofReal √c * injectivityRadius I (WithMetric g) := by
  set g_c := g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc
  rw [injectivityRadius_def, injectivityRadius_def, ← (equiv g_c).symm.surjective.iInf_comp,
    ← (equiv g).symm.surjective.iInf_comp,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hc)).ne' ENNReal.ofReal_ne_top]
  exact iInf_congr fun p ↦ by
    simpa only [equiv_symm_apply] using injectivityRadiusAt_rescale_const g hc p

end Rescale

end TauCeti.WithMetric

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Pointwise injectivity radius in the `letI`-installed metric `g` equals that of
`TauCeti.WithMetric g`. -/
theorem injectivityRadiusAt_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g;
      injectivityRadiusAt I M p) =
      injectivityRadiusAt I (TauCeti.WithMetric g) (TauCeti.WithMetric.toWithMetric g p) :=
  let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E _ := Bundle.instIsContMDiffRiemannianBundle g
  (TauCeti.WithMetric.injectivityRadiusAt_toWithMetric g g.inner_riemannianBundle p).symm

/-- Global injectivity radius in the `letI`-installed metric `g` equals that of
`TauCeti.WithMetric g`. -/
theorem injectivityRadius_eq_withMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g;
      injectivityRadius I M) =
      injectivityRadius I (TauCeti.WithMetric g) :=
  let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E _ := Bundle.instIsContMDiffRiemannianBundle g
  (TauCeti.WithMetric.injectivityRadius_eq g g.inner_riemannianBundle).symm

variable [I.Boundaryless]

/-- **Scaling of the pointwise injectivity radius under constant rescaling (`letI` form).** -/
theorem injectivityRadiusAt_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {c : ℝ} (hc : 0 < c) (p : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle _;
      injectivityRadiusAt I M p) =
    ENNReal.ofReal √c *
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
          Bundle.instIsContMDiffRiemannianBundle g;
        injectivityRadiusAt I M p) := by
  rw [injectivityRadiusAt_eq_withMetric _, injectivityRadiusAt_eq_withMetric g,
    TauCeti.WithMetric.injectivityRadiusAt_rescale_const g hc p]

/-- **Scaling of the global injectivity radius under constant rescaling (`letI` form).** -/
theorem injectivityRadius_rescale_const
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {c : ℝ} (hc : 0 < c) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
        ⟨(g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle _;
      injectivityRadius I M) =
    ENNReal.ofReal √c *
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
        letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
          Bundle.instIsContMDiffRiemannianBundle g;
        injectivityRadius I M) := by
  rw [injectivityRadius_eq_withMetric _, injectivityRadius_eq_withMetric g,
    TauCeti.WithMetric.injectivityRadius_rescale_const g hc]

end Bundle.ContMDiffRiemannianMetric

end
