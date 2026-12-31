/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Topology.MappingSpace.FreeLoop.Length
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Minimizer
public import TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement.Auxiliary

/-!
# Local replacement: a minimizing loop is locally a geodesic

Let `γ : C(Circle, M)` be a loop on a Riemannian manifold `M` which is length-minimizing in its
free homotopy class, as formalized by the hypothesis

`hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ`,

where `freeLoopLength` is the minimizer's length functional (`eVariationOn (γ ∘ unitToCircle)`),
which agrees with `eVariationOn (loopLift γ) (Icc 0 1)` for the periodic lift
`loopLift γ : ℝ → M`, `t ↦ γ (exp (2π i t))`.

The two main results are:

* `TauCeti.Manifold.eVariationOn_loopLift_Icc_eq_edist_of_mapsTo`: if the image of a subinterval
  `[a, b] ⊆ [0, 1]` of a finite-length minimizer lies in a strongly geodesically convex and
  uniformly normal set `U`, then the variation of the subarc is the Riemannian distance between
  its endpoints:
  `eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b)`.
  The proof replaces the subarc by a minimizing geodesic segment between its endpoints inside `U`;
  the two arcs are homotopic relative to the endpoints because both lie in the uniformly normal set
  `U` (`TauCeti.Manifold.homotopicRel_of_forall_mem_riemannianExp_image_ball`), so the
  replacement loop is freely homotopic to `γ`; minimality then bounds the length of the subarc by
  the distance, and the reverse inequality always holds.
* `TauCeti.Manifold.isGeodesicCurve_loopLift_of_minimizer`: a length-minimizing loop whose
  variation on every parameter subinterval is `L * (t - s)` (the constant-speed hypothesis) has a
  periodic lift that is an all-time geodesic.
* `TauCeti.Manifold.exists_smooth_closed_geodesic_of_noncontractible`: on a compact Riemannian
  manifold, a noncontractible free loop has a length-minimizing representative `γ` whose periodic
  lift is an all-time smooth closed geodesic with nowhere-zero constant speed.  These closed
  geodesics feed Synge's theorem (`TauCeti.Geometry.Manifold.Riemannian.Synge.MetricCore`).

The general free-loop API (periodic lifts, rotations, length and variation comparisons) lives in
`TauCeti` namespace in `TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement.Auxiliary`.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (the free-loop minimizer and
  closed-geodesic route to Synge's theorem).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 12, §2 (closed geodesics in free
  homotopy classes).
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti

section FreeLoopTopology

variable {M : Type*} [TopologicalSpace M]

/-- Integer translation invariance of the periodic lift. -/
lemma loopLift_sub_int (γ : C(Circle, M)) (n : ℤ) (u : ℝ) :
    loopLift γ (u - (n : ℝ)) = loopLift γ u := by
  have h : loopLift γ (u - n * 1) = loopLift γ u :=
    (loopLift_periodic γ).sub_int_mul_eq n
  simpa using h

/-- Rotating the base parameter of a loop gives a freely homotopic loop. -/
theorem joined_rotateLoop (θ : ℝ) (γ : C(Circle, M)) : Joined γ (rotateLoop θ γ) := by
  let Hfun : unitInterval × Circle → M := fun p ↦
    γ (Circle.exp (2 * Real.pi * (p.1 : ℝ) * θ) * p.2)
  have hHcont : Continuous Hfun := by
    have harg : Continuous fun p : unitInterval × Circle ↦ 2 * Real.pi * (p.1 : ℝ) * θ := by
      fun_prop
    have hexp : Continuous fun p : unitInterval × Circle ↦
        Circle.exp (2 * Real.pi * (p.1 : ℝ) * θ) := Circle.exp.continuous.comp harg
    exact γ.continuous.comp (hexp.mul continuous_snd)
  let H : ContinuousMap.Homotopy γ (rotateLoop θ γ) :=
    { toFun := Hfun
      continuous_toFun := hHcont
      map_zero_left := by
        intro z
        simp [Hfun]
      map_one_left := by
        intro z
        simp [Hfun, rotateLoop_apply] }
  exact ContinuousMap.homotopic_iff_joined.mp ⟨H⟩

/-- The loop obtained from the periodic lift using `loopOfClosedCurve` is the original loop. -/
@[simp]
theorem loopOfClosedCurve_loopLift_eq (γ : C(Circle, M)) :
    loopOfClosedCurve (loopLift γ) (continuous_loopLift γ).continuousOn
      (loopLift_zero_eq_one γ).symm = γ :=
  (eq_loopOfClosedCurve_of_eqOn_unitToCircle _ _
    fun t ↦ (loopLift_apply_unitInterval γ t).symm).symm

end FreeLoopTopology

section FreeLoopLength

variable {M : Type*} [PseudoEMetricSpace M]

/-- Rotating the base parameter of a loop preserves its free-loop length. -/
@[simp]
theorem freeLoopLength_rotateLoop (θ : ℝ) (γ : C(Circle, M)) :
    freeLoopLength (rotateLoop θ γ) = freeLoopLength γ := by
  rw [freeLoopLength_eq_eVariationOn_loopLift, freeLoopLength_eq_eVariationOn_loopLift,
    eVariationOn_loopLift_rotateLoop_Icc, zero_add, add_comm (1 : ℝ) θ]
  exact (loopLift_periodic γ).eVariationOn_Icc_add θ

/-- If the variation on every subinterval of `[0, 1]` is `L * (t - s)`, then the free-loop length
is `L`. -/
lemma freeLoopLength_eq_of_eVariationOn_Icc_eq {γ : C(Circle, M)} {L : ℝ}
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    freeLoopLength γ = ENNReal.ofReal L := by
  rw [freeLoopLength_eq_eVariationOn_loopLift]
  have h := hvar 0 1 (by simp)
  simpa using h

/-- If `γ` minimizes the free-loop length in its free homotopy class, then so does every
rotation of `γ`. -/
theorem freeLoopLength_rotateLoop_le_of_joined (θ : ℝ) {γ : C(Circle, M)}
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ) :
    ∀ δ : C(Circle, M), Joined (rotateLoop θ γ) δ →
      freeLoopLength (rotateLoop θ γ) ≤ freeLoopLength δ := by
  intro δ hδ
  have hjoin : Joined γ δ := (joined_rotateLoop θ γ).trans hδ
  have h := hmin δ hjoin
  rwa [freeLoopLength_rotateLoop θ γ]

/-- The constant-speed variation formula for the closed unit-interval path transfers to the
periodic lift. -/
private lemma variation_loopLift_of_unitInterval {γ : C(Circle, M)} {L : ℝ}
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) := by
  intro s t hst
  rw [eVariationOn_loopLift_Icc_of_mem γ s.property t.property]
  have hs : (⟨(s : ℝ), s.property⟩ : unitInterval) = s := rfl
  have ht : (⟨(t : ℝ), t.property⟩ : unitInterval) = t := rfl
  rw [hs, ht]
  exact hvar s t hst

end FreeLoopLength

section FreeLoopEMetric

variable {M : Type*} [EMetricSpace M]

/-- A free loop of zero length is constant. -/
theorem eq_const_of_freeLoopLength_eq_zero {γ : C(Circle, M)}
    (hzero : freeLoopLength γ = 0) :
    γ = ContinuousMap.const Circle (γ 1) := by
  rw [TauCeti.freeLoopLength_def] at hzero
  have hval : ∀ s t : unitInterval,
      γ (TauCeti.unitToCircle s) = γ (TauCeti.unitToCircle t) := by
    intro s t
    have h := (eVariationOn.eq_zero_iff (γ.comp TauCeti.unitToCircle)).1 hzero s (mem_univ s) t
      (mem_univ t)
    rw [edist_eq_zero] at h
    exact h
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [ContinuousMap.const_apply]
  simpa [TauCeti.unitToCircle_one] using hval t 1

/-- A noncontractible free loop has positive length. -/
theorem freeLoopLength_pos_of_notMem_contractibleLoops {γ : C(Circle, M)}
    (hnc : γ ∉ TauCeti.contractibleLoops M) : 0 < freeLoopLength γ := by
  by_contra hle
  have hzero : freeLoopLength γ = 0 := le_antisymm (not_lt.mp hle) zero_le
  have heq : γ = ContinuousMap.const Circle (γ 1) := eq_const_of_freeLoopLength_eq_zero hzero
  have hnc' : ContinuousMap.const Circle (γ 1) ∉ TauCeti.contractibleLoops M := by
    rwa [heq] at hnc
  exact hnc' (TauCeti.const_mem_contractibleLoops (γ 1))

end FreeLoopEMetric

namespace Manifold

section LocalReplacement

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Local replacement.** Let `γ` be a loop minimizing `freeLoopLength` in its free homotopy class
and assume it has finite length. If the image of a subinterval `[a,b] ⊆ [0,1]` lies in a set `U`
which is strongly geodesically convex and uniformly normal, then the variation of the subarc is
the distance between its endpoints. -/
theorem eVariationOn_loopLift_Icc_eq_edist_of_mapsTo
    {γ : C(Circle, M)}
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {U : Set M} (hUconv : IsStronglyGeodesicallyConvex I U) (hUn : IsUniformlyNormal I U)
    (hmaps : MapsTo (loopLift γ) (Icc a b) U) :
    eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b) := by
  classical
  have hxU : loopLift γ a ∈ U := hmaps (left_mem_Icc.2 hab.le)
  have hyU : loopLift γ b ∈ U := hmaps (right_mem_Icc.2 hab.le)
  obtain ⟨g, hg_a, hg_b, _hg_geo, hg_cont, hg_maps, hg_len⟩ :=
    exists_isGeodesicCurveOn_Icc_eVariationOn_eq_edist (I := I) (M := M) hab hUconv hxU hyU
  obtain ⟨δ, hjoin, hδR_eq⟩ :=
    exists_joined_replacementLoop (I := I) (M := M) ha hab hb hg_cont hg_a hg_b hUn hmaps hg_maps
  exact eVariationOn_Icc_eq_edist_of_joined ha hab hb hmin hfin hg_a hg_b hg_len hjoin hδR_eq

end LocalReplacement

section MinimizingClosedGeodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every loop has, around its value at an interior parameter, a uniformly normal, strongly convex
ball into which a neighbourhood of the parameter maps. -/
private lemma exists_mapsTo_loopLift_ball {γ : C(Circle, M)} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (0 : ℝ) 1 ∧
      ∃ p : M, ∃ r : ℝ, IsStronglyGeodesicallyConvex I (Metric.ball p r) ∧
        IsUniformlyNormal I (Metric.ball p r) ∧
        MapsTo (loopLift γ) (Icc (t₀ - ε) (t₀ + ε)) (Metric.ball p r) := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  let p : M := loopLift γ t₀
  obtain ⟨r, hr, -, hconv⟩ :=
    exists_pos_isStronglyGeodesicallyConvex_ball (I := I) (M := M) p
  have hUconv : IsStronglyGeodesicallyConvex I (Metric.ball p r) := (hconv r ⟨hr, le_rfl⟩).1
  have hUn : IsUniformlyNormal I (Metric.ball p r) := (hconv r ⟨hr, le_rfl⟩).2
  have hcont : ContinuousAt (loopLift γ) t₀ := (continuous_loopLift γ).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδball⟩ := hcont r hr
  let ε : ℝ := min (min (δ / 2) (t₀ / 2)) ((1 - t₀) / 2)
  have hε : 0 < ε :=
    lt_min (lt_min (half_pos hδ) (half_pos ht₀.1)) (half_pos (sub_pos.mpr ht₀.2))
  have hεδ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεt : ε ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε1 : ε ≤ (1 - t₀) / 2 := min_le_right _ _
  have hsub : Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (0 : ℝ) 1 := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2, hεt, hε1]
  refine ⟨ε, hε, hsub, p, r, hUconv, hUn, ?_⟩
  intro u hu
  rw [Metric.mem_ball]
  have hεδ' : ε < δ := by linarith [hεδ, hδ]
  have hdu : dist u t₀ < δ := by
    rw [Real.dist_eq]
    have hle : |u - t₀| ≤ ε := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    linarith [hεδ', hle]
  simpa [p] using hδball (x := u) hdu

/-- Near an interior parameter, the periodic lift of a length-minimizing constant-speed loop has
`dist (loopLift γ s) (loopLift γ t) = |s - t| * L`: there is a uniform `ε > 0` such that the
identity holds for all `s, t ∈ [t₀ - ε, t₀ + ε]`. -/
lemma exists_forall_dist_loopLift_eq_abs_sub_mul
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 ≤ L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (0 : ℝ) 1 ∧
      ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
        dist (loopLift γ s) (loopLift γ t) = |s - t| * L := by
  classical
  -- The strong convexity ball at `γ t₀` contains small subarcs; local replacement turns their
  -- variation into the endpoint distance, and the constant-speed formula identifies that with
  -- `L * (t - s)`.
  have hfree : freeLoopLength γ = ENNReal.ofReal L :=
    freeLoopLength_eq_of_eVariationOn_Icc_eq hvar
  have hfin : freeLoopLength γ < ⊤ := by
    rw [hfree]
    exact ENNReal.ofReal_lt_top
  obtain ⟨ε, hε, hsub, p, r, hUconv, hUn, hball⟩ :=
    exists_mapsTo_loopLift_ball (I := I) (M := M) (γ := γ) ht₀
  refine ⟨ε, hε, hsub, ?_⟩
  have key : ∀ u ∈ Icc (t₀ - ε) (t₀ + ε), ∀ v ∈ Icc (t₀ - ε) (t₀ + ε), u ≤ v →
      dist (loopLift γ u) (loopLift γ v) = |u - v| * L := by
    intro u hu v hv huv
    have hu0 := hsub hu
    have hv0 := hsub hv
    rcases eq_or_lt_of_le huv with rfl | huvlt
    · simp
    have hvar_uv : eVariationOn (loopLift γ) (Icc u v) = ENNReal.ofReal (L * (v - u)) :=
      eVariationOn_loopLift_Icc_eq_of_subinterval γ hL hvar huvlt.le (by linarith [hu0.1, hv0.2])
    have hloc : eVariationOn (loopLift γ) (Icc u v) = edist (loopLift γ u) (loopLift γ v) :=
      eVariationOn_loopLift_Icc_eq_edist_of_mapsTo (I := I) (M := M) (γ := γ) hmin hfin hu0.1
        huvlt hv0.2 hUconv hUn (fun x hx ↦ hball (Icc_subset_Icc hu.1 hv.2 hx))
    have hed : edist (loopLift γ u) (loopLift γ v) = ENNReal.ofReal (L * (v - u)) := by
      rw [← hloc, hvar_uv]
    have hdist : dist (loopLift γ u) (loopLift γ v) = L * (v - u) := by
      rw [edist_dist] at hed
      exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (mul_nonneg hL (by linarith [huv]))).1 hed
    rw [hdist, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
    ring
  intro s hs t ht
  rcases le_total s t with hst | hst
  · exact key s hs t ht hst
  · rw [dist_comm, abs_sub_comm]
    exact key t ht s hs hst

/-- A constant-speed minimizing loop is locally a geodesic on a neighbourhood of every interior
parameter. -/
private lemma exists_isGeodesicCurveOn_of_local_dist
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, IsGeodesicCurveOn I (loopLift γ) (Ioo (t - ε) (t + ε)) := by
  obtain ⟨ε, hε, -, hdist⟩ :=
    exists_forall_dist_loopLift_eq_abs_sub_mul (I := I) (M := M) (γ := γ) hL.le hmin hvar ht
  obtain ⟨U, hU, htU, hgeo⟩ :=
    exists_isOpen_isGeodesicCurveOn_of_dist_eq_mul_abs (I := I) (M := M) (γ := loopLift γ)
      hε hdist
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU t htU
  refine ⟨δ, hδ, hgeo.mono (uniqueDiffOn_Ioo (t - δ) (t + δ)) ?_⟩
  intro s hs
  exact hball (by simpa only [Real.ball_eq_Ioo] using hs)

/-- A constant-speed minimizing loop is geodesic on a neighbourhood of every parameter; the
neighbourhood is obtained by rotating the loop so that `t₀` moves to `1 / 2`, where the local
distance formula gives a geodesic neighbourhood. -/
private lemma exists_isGeodesicCurveOn_loopLift
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ t₀ : ℝ, ∃ ε > 0, IsGeodesicCurveOn I (loopLift γ) (Ioo (t₀ - ε) (t₀ + ε)) := by
  intro t₀
  let δ : C(Circle, M) := rotateLoop (t₀ - 1 / 2) γ
  have hminδ : ∀ η : C(Circle, M), Joined δ η → freeLoopLength δ ≤ freeLoopLength η :=
    freeLoopLength_rotateLoop_le_of_joined (t₀ - 1 / 2) hmin
  have hvarδ : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift δ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) :=
    eVariationOn_loopLift_rotateLoop γ (t₀ - 1 / 2) hL.le hvar
  obtain ⟨ε, hε, hgeo⟩ :=
    exists_isGeodesicCurveOn_of_local_dist (I := I) (M := M) hL hminδ hvarδ
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  refine ⟨ε, hε, ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ 1 * u + (-(t₀ - 1 / 2))) (Ioo (t₀ - ε) (t₀ + ε))
      (Ioo ((1 / 2 : ℝ) - ε) ((1 / 2 : ℝ) + ε)) := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have hcomp := hgeo.comp_affine 1 (-(t₀ - 1 / 2)) (uniqueDiffOn_Ioo (t₀ - ε) (t₀ + ε)) hmaps
  have hfun : (loopLift δ ∘ fun u : ℝ ↦ 1 * u + (-(t₀ - 1 / 2))) = loopLift γ := by
    funext u
    simp only [Function.comp_apply, one_mul]
    rw [show loopLift δ (u + -(t₀ - 1 / 2)) =
        loopLift γ (u + -(t₀ - 1 / 2) + (t₀ - 1 / 2)) from
      loopLift_rotateLoop (t₀ - 1 / 2) γ (u + -(t₀ - 1 / 2))]
    congr 1
    ring
  rwa [hfun] at hcomp

/-- A constant-speed minimizing loop has constant speed `L`. -/
lemma norm_curveVelocity_eq_of_minimizer {γ : C(Circle, M)} {L : ℝ}
    (hL : 0 < L) (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    (hGeoC : IsGeodesicCurve I (loopLift γ)) :
    ∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = L := by
  intro t
  have hhalf : ‖TauCeti.Manifold.curveVelocity I (loopLift γ) (1 / 2)‖ = L := by
    obtain ⟨ε, hε, -, hdist⟩ :=
      exists_forall_dist_loopLift_eq_abs_sub_mul (I := I) (M := M) (γ := γ) hL.le hmin hvar
        (t₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    exact TauCeti.Manifold.norm_curveVelocity_eq_of_dist_eq_mul_abs (I := I) hε hL.le hdist
  rw [← hGeoC.norm_curveVelocity_eq (1 / 2) t]
  exact hhalf

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The path length of the periodic lift is the free-loop length `L`. -/
lemma pathELength_loopLift_eq_of_freeLoopLength_eq {γ : C(Circle, M)} {L : ℝ}
    (hContMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ))
    (hlen : freeLoopLength γ = ENNReal.ofReal L) :
    Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal L := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have hΓC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (loopLift γ) (Icc (0 : ℝ) 1) :=
    (hContMDiff.of_le (by simp)).contMDiffOn
  rw [← TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (M := M) hΓC1,
    ← freeLoopLength_eq_eVariationOn_loopLift γ]
  exact hlen

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- The endpoint velocity lifts of the periodic lift of any loop agree. -/
lemma curveVelocityLift_loopLift_zero_eq_one {γ : C(Circle, M)} :
    TauCeti.Manifold.curveVelocityLift I (loopLift γ) 0 =
      TauCeti.Manifold.curveVelocityLift I (loopLift γ) 1 := by
  have hΓ10 : loopLift γ 1 = loopLift γ 0 := (loopLift_zero_eq_one γ).symm
  rw [TauCeti.Manifold.curveVelocityLift_apply, TauCeti.Manifold.curveVelocityLift_apply]
  have hc : TauCeti.Manifold.curveVelocity I (loopLift γ) 1 =
      TauCeti.Manifold.curveVelocity I (loopLift γ) 0 := by
    have h0 := (loopLift_periodic γ).curveVelocity_add (I := I) (t := 0)
    rw [zero_add] at h0
    exact h0
  apply TotalSpace.ext hΓ10.symm
  exact (heq_of_eq hc).symm

/-- **A smooth closed geodesic from a constant-speed minimizing loop.** If `γ` minimizes
`freeLoopLength` in its free homotopy class and the variation on every subinterval `[s, t] ⊆ [0,1]`
is `L * (t - s)` with `L > 0`, then the periodic lift `loopLift γ : ℝ → M` is an all-time
geodesic (hence smooth). -/
theorem isGeodesicCurve_loopLift_of_minimizer
    {γ : C(Circle, M)} {L : ℝ} (hLpos : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    IsGeodesicCurve I (loopLift γ) := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  let Γ : ℝ → M := loopLift γ
  have hvarLift := variation_loopLift_of_unitInterval hvar
  have hlocal_all :=
    exists_isGeodesicCurveOn_loopLift (I := I) (M := M) hLpos hmin hvarLift
  have hacc : ∀ t : ℝ, acceleration (leviCivitaConnection I M) Γ t = 0 := by
    intro t
    obtain ⟨ε, hε, hgeo⟩ := hlocal_all t
    exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1 hgeo).2 t ⟨by linarith, by linarith⟩
  have hContMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ Γ := by
    intro t
    obtain ⟨ε, hε, hgeo⟩ := hlocal_all t
    exact hgeo.contMDiffAt_infty (Ioo_mem_nhds (by linarith) (by linarith))
  exact (TauCeti.Manifold.isGeodesicCurve_iff).2 ⟨hContMDiff.of_le (by simp), hacc⟩

include E H I in
/-- A noncontractible free loop on a compact Riemannian manifold has a length-minimizing
representative in its free homotopy class whose variation on every subinterval is
`L * (t - s)` for a positive length `L`. -/
private lemma exists_length_minimizer_of_notMem_contractibleLoops [CompactSpace M]
    (γ₀ : C(Circle, M)) (hnc : γ₀ ∉ TauCeti.contractibleLoops M) :
    ∃ γ : C(Circle, M), γ ∈ pathComponent γ₀ ∧ ∃ L : ℝ, 0 < L ∧
      freeLoopLength γ = ENNReal.ofReal L ∧
      (∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ) ∧
      (∀ s t : unitInterval, s ≤ t →
        eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
          ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨γ, hγmem, L, hlen, hmin, _, hvar⟩ :=
    exists_length_minimizer_mem_pathComponent (IM := I) (M := M) γ₀
  have hγ_notMem : γ ∉ TauCeti.contractibleLoops M := by
    intro hγ
    have hγ0 : γ₀ ∈ pathComponent γ :=
      mem_pathComponent_iff.mpr (mem_pathComponent_iff.mp hγmem).symm
    exact hnc (TauCeti.pathComponent_subset_contractibleLoops hγ hγ0)
  set Lr : ℝ := (L : ℝ) with hLr
  have hLpos : 0 < Lr := by
    have hpos : 0 < freeLoopLength γ :=
      freeLoopLength_pos_of_notMem_contractibleLoops hγ_notMem
    rw [hlen] at hpos
    have hLne : L ≠ 0 := by
      intro hL0
      rw [hL0] at hpos
      simp at hpos
    rw [hLr]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hLne)
  have hlen' : freeLoopLength γ = ENNReal.ofReal Lr := by
    rw [hlen, hLr]
    simp
  have hvar' : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
        ENNReal.ofReal (Lr * ((t : ℝ) - (s : ℝ))) := by
    intro s t hst
    rw [hvar s t hst]
    rw [← ENNReal.ofReal_coe_nnreal (p := L), ← ENNReal.ofReal_mul (p := Lr) (by positivity)]
  have hminJ : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ := by
    intro δ hδ
    have hγ0δ : Joined γ₀ δ := (mem_pathComponent_iff.mp hγmem).trans hδ
    exact hmin δ (mem_pathComponent_iff.mpr hγ0δ)
  exact ⟨γ, hγmem, Lr, hLpos, hlen', hminJ, hvar'⟩

/-- **A shortest noncontractible loop is a smooth closed geodesic with periodic velocity.** On a
compact Riemannian manifold, a noncontractible free loop has a length-minimizing representative
`γ` in its free homotopy class whose periodic lift `loopLift γ` is an all-time smooth geodesic
with:

* `loopLift γ 1 = loopLift γ 0` and `loopLift γ` is `1`-periodic (`loopLift_periodic`, proved for
  every loop);
* matching endpoint velocity lifts (`curveVelocityLift_loopLift_zero_eq_one`, proved for every
  loop);
* nowhere-zero velocity and constant speed `L > 0`, which is the minimal length in the free
  homotopy class;
* global minimality for the minimizer itself: for every `ℓ` joined to `γ`,
  `pathELength I (loopLift γ) 0 1 ≤ eVariationOn (ℓ ∘ unitToCircle) univ`. -/
theorem exists_smooth_closed_geodesic_of_noncontractible
    [CompactSpace M] (γ₀ : C(Circle, M)) (hnc : γ₀ ∉ TauCeti.contractibleLoops M) :
    ∃ γ : C(Circle, M), γ ∈ pathComponent γ₀ ∧ ∃ L : ℝ, 0 < L ∧
      freeLoopLength γ = ENNReal.ofReal L ∧
      IsGeodesicCurve I (loopLift γ) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ) ∧
      TauCeti.Manifold.curveVelocity I (loopLift γ) 0 ≠ 0 ∧
      (∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = L) ∧
      (∀ ℓ : C(Circle, M), Joined γ ℓ →
        Manifold.pathELength I (loopLift γ) 0 1 ≤
          eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ) ∧
      Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal L := by
  classical
  obtain ⟨γ, hγmem, Lr, hLpos, hlen', hminJ, hvar'⟩ :=
    exists_length_minimizer_of_notMem_contractibleLoops (I := I) (M := M) γ₀ hnc
  have hgeo : IsGeodesicCurve I (loopLift γ) :=
    isGeodesicCurve_loopLift_of_minimizer (I := I) (M := M) hLpos hminJ hvar'
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ) := hgeo.contMDiff_infty
  have hvarLift := variation_loopLift_of_unitInterval hvar'
  have hnorm : ∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = Lr :=
    norm_curveVelocity_eq_of_minimizer (I := I) (M := M) hLpos hminJ hvarLift hgeo
  have hvelne : TauCeti.Manifold.curveVelocity I (loopLift γ) 0 ≠ 0 := by
    intro hzero
    have h := hnorm 0
    rw [hzero, norm_zero] at h
    linarith
  have hpath : Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal Lr :=
    pathELength_loopLift_eq_of_freeLoopLength_eq (I := I) (M := M) hsmooth hlen'
  have hminJ' : ∀ ℓ : C(Circle, M), Joined γ ℓ →
      Manifold.pathELength I (loopLift γ) 0 1 ≤
        eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ := by
    intro ℓ hℓ
    rw [hpath]
    have hle := hminJ ℓ hℓ
    rw [TauCeti.freeLoopLength_def ℓ] at hle
    rw [← hlen']
    exact hle
  exact ⟨γ, hγmem, Lr, hLpos, hlen', hgeo, hsmooth, hvelne, hnorm, hminJ', hpath⟩

end MinimizingClosedGeodesic

end Manifold

end TauCeti
