/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Homotopy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Closure
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.Homotopy.Homotopic.With
public import TauCeti.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.Piecewise
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Minimizer
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.ClosedGeodesic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FixedNormal
public import TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacementAux

/-!
# Local replacement: a minimizing loop is locally a geodesic

Let `γ : C(Circle, M)` be a loop on a Riemannian manifold `M` which is length-minimizing in its
free homotopy class, as formalized by the hypothesis

`hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ`,

where `freeLoopLength` is the minimizer's length functional (`eVariationOn (γ ∘ unitToCircle)`),
which agrees with `eVariationOn (loopLift γ) (Icc 0 1)` for the periodic lift
`loopLift γ : ℝ → M`, `t ↦ γ (exp (2π i t))`.

The main result, `local_replacement_length_eq_edist`, says that if the image of a subinterval
`[a, b] ⊆ [0, 1]` lies in a strongly geodesically convex and uniformly normal set `U`, then the
variation of the subarc is the Riemannian distance between its endpoints:

`eVariationOn (loopLift γ) (Icc a b) = edist (loopLift γ a) (loopLift γ b)`.

The proof replaces the subarc by the minimizing geodesic segment between its endpoints inside `U`.
The two arcs are homotopic relative to the endpoints because both lie in the uniformly normal set
`U` (`TauCeti.Manifold.homotopicRel_of_forall_mem_riemannianExp_image_ball`), so the
replacement loop is freely homotopic to `γ`; minimality then bounds the length of the subarc by the
distance, and the reverse inequality always holds. We also record that a length-minimizing loop
with bounded speed is locally a radial geodesic, hence smooth and geodesic (see the final
section).

The periodic-lift definitions and the reusable local replacement proof steps live in
`TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacementAux`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge

section LocalReplacement

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **Local replacement.** Let `γ` be a loop minimizing `freeLoopLength` in its free homotopy class
and assume it has finite length. If the image of a subinterval `[a,b] ⊆ [0,1]` lies in a set `U`
which is strongly geodesically convex and uniformly normal, then the variation of the subarc is
the distance between its endpoints. -/
theorem local_replacement_length_eq_edist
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
  obtain ⟨g, hg_a, hg_b, hg_cont, hg_maps, hg_len⟩ :=
    exists_geodesic_segment_piece (I := I) (M := M) hab hUconv hxU hyU
  obtain ⟨δ, hjoin, hδR_eq⟩ :=
    exists_joined_replacementLoop (I := I) (M := M) ha hab hb hg_cont hg_a hg_b hUn hmaps hg_maps
  exact eVariationOn_Icc_eq_edist_of_joined ha hab hb hmin hfin hg_a hg_b hg_len hjoin hδR_eq

end LocalReplacement

section SmoothClosedGeodesic

variable {M : Type*} [MetricSpace M]

/-- Integer translation invariance of the periodic lift. -/
lemma loopLift_sub_int (γ : C(Circle, M)) (n : ℤ) (u : ℝ) :
    loopLift γ (u - (n : ℝ)) = loopLift γ u := by
  have h : loopLift γ (u - n * 1) = loopLift γ u :=
    (loopLift_periodic γ).sub_int_mul_eq n
  simpa using h

theorem freeLoopLength_rotateLoop (θ : ℝ) (γ : C(Circle, M)) :
    freeLoopLength (rotateLoop θ γ) = freeLoopLength γ := by
  rw [freeLoopLength_eq_eVariationOn_loopLift, freeLoopLength_eq_eVariationOn_loopLift]
  have hfun : loopLift (rotateLoop θ γ) = fun t ↦ loopLift γ (t + θ) := by
    funext t
    exact loopLift_rotateLoop θ γ t
  rw [hfun]
  have htrans : eVariationOn (fun t : ℝ ↦ loopLift γ (t + θ)) (Icc (0 : ℝ) 1) =
      eVariationOn (loopLift γ) (Icc θ (θ + 1)) := by
    have h := eVariationOn.comp_eq_of_monotoneOn (f := loopLift γ) (t := Icc (0 : ℝ) 1)
      (φ := fun t : ℝ ↦ t + θ) (by intro a _ b _ hab; linarith)
    have himg : (fun t : ℝ ↦ t + θ) '' Icc (0 : ℝ) 1 = Icc θ (θ + 1) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · intro hx
        refine ⟨x - θ, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
    rw [himg] at h
    exact h
  rw [htrans]
  exact (loopLift_periodic γ).eVariationOn_Icc_add θ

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
        change γ (Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ) * θ) * z) = γ z
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
        rw [mul_zero, zero_mul, Circle.exp_zero, one_mul]
      map_one_left := by
        intro z
        change γ (Circle.exp (2 * Real.pi * ((1 : unitInterval) : ℝ) * θ) * z) =
          γ (Circle.exp (2 * Real.pi * θ) * z)
        rw [show 2 * Real.pi * ((1 : unitInterval) : ℝ) * θ = 2 * Real.pi * θ by
          rw [show ((1 : unitInterval) : ℝ) = 1 from rfl]; ring] }
  exact ContinuousMap.homotopic_iff_joined.mp ⟨H⟩

theorem minimizer_rotate (θ : ℝ) {γ : C(Circle, M)}
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ) :
    ∀ δ : C(Circle, M), Joined (rotateLoop θ γ) δ →
      freeLoopLength (rotateLoop θ γ) ≤ freeLoopLength δ := by
  intro δ hδ
  have hjoin : Joined γ δ := (joined_rotateLoop θ γ).trans hδ
  have h := hmin δ hjoin
  rwa [freeLoopLength_rotateLoop θ γ]

/-- The free loop represented by the periodic lift of a loop. -/
@[expose] noncomputable def loopOfLift (γ : C(Circle, M)) : C(Circle, M) :=
  loopOfClosedCurve (loopLift γ) (continuous_loopLift γ).continuousOn
    (loopLift_zero_eq_one γ).symm

/-- The loop of the periodic lift is the original loop. -/
theorem loopOfLift_eq (γ : C(Circle, M)) : loopOfLift γ = γ := by
  unfold loopOfLift
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [loopOfClosedCurve_unitToCircle]
  exact loopLift_apply_unitInterval γ t

theorem freeLoopLength_loopOfLift (γ : C(Circle, M)) :
    freeLoopLength (loopOfLift γ) = freeLoopLength γ := by
  rw [loopOfLift_eq]

/-- A minimizer in its free homotopy class remains a minimizer after passing to the loop of its
periodic lift. -/
theorem loopOfLift_minimal (γ : C(Circle, M))
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ) :
    ∀ δ : C(Circle, M), Joined (loopOfLift γ) δ →
      freeLoopLength (loopOfLift γ) ≤ freeLoopLength δ := by
  intro δ hδ
  rw [loopOfLift_eq] at hδ ⊢
  exact hmin δ hδ

/-- In particular the loop of the periodic lift is freely homotopic to any rotation of the loop. -/
theorem joined_loopOfLift_rotateLoop (θ : ℝ) (γ : C(Circle, M)) :
    Joined (loopOfLift γ) (rotateLoop θ γ) := by
  rw [loopOfLift_eq]
  exact joined_rotateLoop θ γ

/-- The loop of the periodic lift, written with `loopOfClosedCurve`, is the original loop. -/
theorem loopOfClosedCurve_loopLift_eq (γ : C(Circle, M)) :
  loopOfClosedCurve (loopLift γ) (continuous_loopLift γ).continuousOn
      (loopLift_zero_eq_one γ).symm = γ :=
  loopOfLift_eq γ

/-- The loop of the periodic lift is freely homotopic to any rotation of the original loop. -/
theorem joined_loopOfClosedCurve_rotateLoop (θ : ℝ) (γ : C(Circle, M)) :
  Joined (loopOfClosedCurve (loopLift γ) (continuous_loopLift γ).continuousOn
      (loopLift_zero_eq_one γ).symm) (rotateLoop θ γ) :=
  joined_loopOfLift_rotateLoop θ γ

end SmoothClosedGeodesic

section GeodesicHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] in
/-- A radial geodesic launched at time `t₀` is a geodesic on the open set of times whose offset
from `t₀` lies in the maximal geodesic interval. -/
lemma isGeodesicCurveOn_riemannianExp_sub_smul (p : M) (v : TangentSpace I p) (t₀ : ℝ) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M p ((t - t₀) • v))
      {t : ℝ | t - t₀ ∈ geodesicInterval I M p v} := by
  let ρ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hρ : IsGeodesicCurveOn I ρ (geodesicInterval I M p v) :=
    (isGeodesicCurveOnFrom_riemannianExp_smul (I := I) (M := M) p v).isGeodesicCurveOn
  have hopen : IsOpen {t : ℝ | t - t₀ ∈ geodesicInterval I M p v} :=
    isOpen_geodesicInterval.preimage (continuous_id.sub continuous_const)
  have hmaps : MapsTo (fun t : ℝ ↦ 1 * t + (-t₀))
      {t : ℝ | t - t₀ ∈ geodesicInterval I M p v} (geodesicInterval I M p v) := by
    intro t ht
    simpa [sub_eq_add_neg] using ht
  have h := hρ.comp_affine 1 (-t₀) hopen.uniqueDiffOn hmaps
  have hfun : (ρ ∘ fun t : ℝ ↦ 1 * t + (-t₀)) =
      fun t : ℝ ↦ riemannianExp I M p ((t - t₀) • v) := by
    funext t
    simp only [Function.comp_apply, ρ, one_mul, sub_eq_add_neg]
  rwa [hfun] at h

omit [T2Space M] in
/-- **A curve with constant speed realizing distances is locally a radial geodesic.** If
`dist (γ s) (γ t) = |s - t| * c` with `c > 0` near `t₀`, then near `t₀` the curve `γ` agrees with
the radial geodesic `t ↦ exp_{γ t₀} ((t - t₀) • v)` for a vector `v` of norm `c`. -/
lemma exists_eventuallyEq_riemannianExp_smul_of_dist_eq_mul_abs
    {γ : ℝ → M} {ε c t₀ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hdist : ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
      dist (γ s) (γ t) = |s - t| * c) :
    ∃ v : TangentSpace I (γ t₀), ‖v‖ = c ∧
      γ =ᶠ[𝓝 t₀] fun t ↦ riemannianExp I M (γ t₀) ((t - t₀) • v) := by
  let η : ℝ → M := fun u ↦ γ (u / c + t₀)
  have hηmem : ∀ u ∈ Icc (-(ε * c)) (ε * c), u / c + t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := by
    intro u hu
    constructor
    · have h1 : -ε ≤ u / c := by
        rw [le_div_iff₀ hc]
        nlinarith [hu.1]
      linarith
    · have h1 : u / c ≤ ε := by
        rw [div_le_iff₀ hc]
        nlinarith [hu.2]
      linarith
  have hηdist : ∀ s ∈ Icc (-(ε * c)) (ε * c), ∀ t ∈ Icc (-(ε * c)) (ε * c),
      dist (η s) (η t) = |s - t| := by
    intro s hs t ht
    have h := hdist (s / c + t₀) (hηmem s hs) (t / c + t₀) (hηmem t ht)
    have hsub : (s / c + t₀) - (t / c + t₀) = (s - t) / c := by
      field_simp
      ring
    rw [h, hsub, abs_div, abs_of_pos hc, div_mul_cancel₀ _ hc.ne']
  have hεc : 0 < ε * c := mul_pos hε hc
  obtain ⟨w, hw1, hev⟩ :=
    exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs (I := I) (M := M) (γ := η) hεc hηdist
  have h0 : η 0 = γ t₀ := by simp [η]
  let w' : TangentSpace I (γ t₀) := w
  have hw1' : ‖w'‖ = 1 := by
    rw [← h0]
    exact hw1
  refine ⟨c • w', ?_, ?_⟩
  · rw [norm_smul c w', hw1', mul_one, Real.norm_of_nonneg hc.le]
  · have htend : Tendsto (fun t : ℝ ↦ c * (t - t₀)) (𝓝 t₀) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
        simpa using ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 t₀) (𝓝 t₀)).sub_const t₀)
      simpa using h1.const_mul c
    have hev' := hev.comp_tendsto htend
    filter_upwards [hev'] with t ht
    have hγt : γ t = η (c * (t - t₀)) := by
      simp only [η]
      rw [mul_div_cancel_left₀ _ hc.ne', sub_add_cancel]
    have ht' : η (c * (t - t₀)) =
        riemannianExp I M (η 0) ((c * (t - t₀)) • w) := by
      simpa only [Function.comp_apply] using ht
    rw [hγt, ht']
    rw [riemannianExp_congr h0
      (show ((c * (t - t₀)) • w : E) = (c * (t - t₀)) • w' from rfl)]
    rw [show c * (t - t₀) = (t - t₀) * c by ring, smul_smul]

omit [IsRiemannianManifold I M] in
/-- A curve agreeing near `t₀` with a radial geodesic is a geodesic on a neighbourhood of `t₀`. -/
lemma exists_isGeodesicCurveOn_of_eventuallyEq_riemannianExp
    {γ : ℝ → M} {p : M} {v : TangentSpace I p} {t₀ : ℝ}
    (hev : γ =ᶠ[𝓝 t₀] fun t ↦ riemannianExp I M p ((t - t₀) • v)) :
    ∃ δ > 0, IsGeodesicCurveOn I γ (Ioo (t₀ - δ) (t₀ + δ)) := by
  have hmem : ∀ᶠ t in 𝓝 t₀, t - t₀ ∈ geodesicInterval I M p v := by
    have h0 : t₀ - t₀ ∈ geodesicInterval I M p v := by
      simp
    exact (isOpen_geodesicInterval.preimage (continuous_id.sub continuous_const)).mem_nhds h0
  have hall : ∀ᶠ t in 𝓝 t₀, γ t = riemannianExp I M p ((t - t₀) • v) ∧
      t - t₀ ∈ geodesicInterval I M p v := hev.and hmem
  rw [Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hball⟩ := hall
  refine ⟨δ, hδ, ?_⟩
  have hdist_lt : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := by
    intro t ht
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_sub : Ioo (t₀ - δ) (t₀ + δ) ⊆ {t : ℝ | t - t₀ ∈ geodesicInterval I M p v} :=
    fun t ht ↦ (hball (y := t) (hdist_lt t ht)).2
  have hrad : IsGeodesicCurveOn I (fun t ↦ riemannianExp I M p ((t - t₀) • v))
      (Ioo (t₀ - δ) (t₀ + δ)) :=
    (isGeodesicCurveOn_riemannianExp_sub_smul p v t₀).mono
      (uniqueDiffOn_Ioo (t₀ - δ) (t₀ + δ)) hIoo_sub
  refine hrad.congr ?_
  intro t ht
  exact (hball (y := t) (hdist_lt t ht)).1

end GeodesicHelpers

section LocalBall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [T2Space M] in
/-- A minimizing constant-speed loop has a uniformly normal, strongly convex ball around its value
at any interior parameter, and a neighbourhood of the parameter maps into that ball. -/
private lemma exists_local_ball_of_minimizer {γ : C(Circle, M)} {t₀ : ℝ}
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

end LocalBall

/-- Near an interior parameter, the periodic lift of a length-minimizing constant-speed loop has
`dist (γ s) (γ t) = |s - t| * L`. The proof uses the strong convexity ball at `γ t₀`: for small
`s, t` the subarc `[s, t]` lies in that ball, so local replacement identifies its variation with
the distance between its endpoints; the constant-speed formula identifies it with `L * (t - s)`. -/
lemma local_dist_eq_mul_of_minimizer
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 ≤ L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, Icc (t₀ - ε) (t₀ + ε) ⊆ Icc (0 : ℝ) 1 ∧
      ∀ s ∈ Icc (t₀ - ε) (t₀ + ε), ∀ t ∈ Icc (t₀ - ε) (t₀ + ε),
        dist (loopLift γ s) (loopLift γ t) = |s - t| * L := by
  classical
  obtain ⟨ε, hε, hsub, p, r, hUconv, hUn, hball⟩ :=
    exists_local_ball_of_minimizer (I := I) (M := M) (γ := γ) ht₀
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
      local_replacement_length_eq_edist (I := I) (M := M) (γ := γ) hmin hfin hu0.1 huvlt hv0.2
        hUconv hUn (fun x hx ↦ hball (Icc_subset_Icc hu.1 hv.2 hx))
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

section MinimizingClosedGeodesic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A constant-speed minimizing loop is locally a geodesic on a neighbourhood of every interior
parameter. -/
private lemma exists_isGeodesicCurveOn_of_local_dist
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, IsGeodesicCurveOn I (loopLift γ) (Ioo (t - ε) (t + ε)) := by
  obtain ⟨ε, hε, -, hdist⟩ :=
    local_dist_eq_mul_of_minimizer (I := I) (M := M) (γ := γ) hL.le hmin hfin hvar ht
  obtain ⟨v, -, hev⟩ :=
    exists_eventuallyEq_riemannianExp_smul_of_dist_eq_mul_abs (I := I) (M := M) hε hL hdist
  obtain ⟨ε', hε', hgeo⟩ :=
    exists_isGeodesicCurveOn_of_eventuallyEq_riemannianExp (I := I) (M := M) hev
  exact ⟨ε', hε', hgeo⟩

omit [I.Boundaryless] [T2Space M] [IsRiemannianManifold I M] in
/-- Shifting a geodesic neighbourhood by an integer preserves the periodic lift. -/
private lemma exists_isGeodesicCurveOn_loopLift_shift {γ : C(Circle, M)} {r : ℝ} {n : ℤ}
    {ε : ℝ} (hgeo : IsGeodesicCurveOn I (loopLift γ) (Ioo (r - ε) (r + ε))) :
    IsGeodesicCurveOn I (loopLift γ) (Ioo ((r + n) - ε) ((r + n) + ε)) := by
  have hshift : IsGeodesicCurveOn I (loopLift γ ∘ fun u : ℝ ↦ 1 * u + (-(n : ℝ)))
      (Ioo ((r + n) - ε) ((r + n) + ε)) := by
    refine hgeo.comp_affine 1 (-(n : ℝ))
      (uniqueDiffOn_Ioo ((r + n) - ε) ((r + n) + ε)) ?_
    intro u hu
    change 1 * u + (-(n : ℝ)) ∈ Ioo (r - ε) (r + ε)
    have h : 1 * u + (-(n : ℝ)) = r + (u - (r + n)) := by ring
    rw [h]
    constructor <;> linarith [hu.1, hu.2]
  have hper : (loopLift γ ∘ fun u : ℝ ↦ 1 * u + (-(n : ℝ))) = loopLift γ := by
    funext u
    simp only [Function.comp_apply, one_mul]
    simpa [sub_eq_add_neg] using loopLift_sub_int γ n u
  rwa [hper] at hshift

omit [I.Boundaryless] [T2Space M] [IsRiemannianManifold I M] in
/-- Shifting a geodesic neighbourhood of a half-rotated lift back to an integer parameter. -/
private lemma isGeodesicCurveOn_loopLift_at_int {γ : C(Circle, M)} {n : ℤ} {ε : ℝ}
    (hgeo_half : IsGeodesicCurveOn I (loopLift (rotateLoop (1 / 2) γ))
      (Ioo ((1 / 2 : ℝ) - ε) ((1 / 2 : ℝ) + ε))) :
    IsGeodesicCurveOn I (loopLift γ) (Ioo ((n : ℝ) - ε) ((n : ℝ) + ε)) := by
  let δ : C(Circle, M) := rotateLoop (1 / 2) γ
  have hgeo_half' : IsGeodesicCurveOn I (loopLift δ)
      (Ioo ((1 / 2 : ℝ) - ε) ((1 / 2 : ℝ) + ε)) := by
    simpa only [δ] using hgeo_half
  let m : ℤ := n - 1
  let z : ℝ := (1 / 2 : ℝ) + (m : ℝ)
  have hshift1 : IsGeodesicCurveOn I (loopLift δ ∘ fun u : ℝ ↦ 1 * u + (-(m : ℝ)))
      (Ioo (z - ε) (z + ε)) := by
    refine hgeo_half'.comp_affine 1 (-(m : ℝ)) (uniqueDiffOn_Ioo (z - ε) (z + ε)) ?_
    intro u hu
    change 1 * u + (-(m : ℝ)) ∈ Ioo ((1 / 2 : ℝ) - ε) ((1 / 2 : ℝ) + ε)
    have h : 1 * u + (-(m : ℝ)) = (1 / 2 : ℝ) + (u - z) := by
      dsimp [z]
      ring
    rw [h]
    constructor <;> linarith [hu.1, hu.2]
  have hperδ : (loopLift δ ∘ fun u : ℝ ↦ 1 * u + (-(m : ℝ))) = loopLift δ := by
    funext u
    simp only [Function.comp_apply, one_mul]
    exact loopLift_sub_int δ m u
  rw [hperδ] at hshift1
  have hshift2 : IsGeodesicCurveOn I (loopLift δ ∘ fun u : ℝ ↦ 1 * u + (-(1 / 2 : ℝ)))
      (Ioo ((n : ℝ) - ε) ((n : ℝ) + ε)) := by
    refine hshift1.comp_affine 1 (-(1 / 2 : ℝ))
      (uniqueDiffOn_Ioo ((n : ℝ) - ε) ((n : ℝ) + ε)) ?_
    intro u hu
    change 1 * u + (-(1 / 2 : ℝ)) ∈ Ioo (z - ε) (z + ε)
    have h : 1 * u + (-(1 / 2 : ℝ)) = z + (u - (n : ℝ)) := by
      dsimp [z, m]
      push_cast
      ring
    rw [h]
    constructor <;> linarith [hu.1, hu.2]
  have hid : (loopLift δ ∘ fun u : ℝ ↦ 1 * u + (-(1 / 2 : ℝ))) = loopLift γ := by
    funext u
    simp only [Function.comp_apply, one_mul]
    rw [show loopLift δ (u + -(1 / 2 : ℝ)) =
      loopLift γ (u + -(1 / 2 : ℝ) + 1 / 2) from loopLift_rotateLoop (1 / 2) γ (u + -(1 / 2 : ℝ))]
    congr 1
    ring
  rwa [hid] at hshift2

/-- At an integer parameter, a half-rotated copy of a constant-speed minimizing loop provides a
geodesic neighbourhood. -/
private lemma exists_isGeodesicCurveOn_loopLift_at_int
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    (n : ℤ) :
    ∃ ε > 0, IsGeodesicCurveOn I (loopLift γ) (Ioo ((n : ℝ) - ε) ((n : ℝ) + ε)) := by
  let δ : C(Circle, M) := rotateLoop (1 / 2) γ
  have hminδ : ∀ η : C(Circle, M), Joined δ η → freeLoopLength δ ≤ freeLoopLength η :=
    minimizer_rotate (1 / 2) hmin
  have hfinδ : freeLoopLength δ < ⊤ := by
    rw [freeLoopLength_rotateLoop]
    exact hfin
  have hvarδ : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift δ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) :=
    eVariationOn_loopLift_rotateLoop γ (1 / 2) hL.le hvar
  obtain ⟨ε, hε, hgeo_half⟩ :=
    exists_isGeodesicCurveOn_of_local_dist (I := I) (M := M) hL hminδ hfinδ hvarδ
      (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  exact ⟨ε, hε, isGeodesicCurveOn_loopLift_at_int hgeo_half⟩

/-- A constant-speed minimizing loop is geodesic on a neighbourhood of every parameter. -/
private lemma exists_isGeodesicCurveOn_loopLift
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ t₀ : ℝ, ∃ ε > 0, IsGeodesicCurveOn I (loopLift γ) (Ioo (t₀ - ε) (t₀ + ε)) := by
  intro t₀
  let n : ℤ := ⌊t₀⌋
  let r : ℝ := t₀ - n
  have hr0 : 0 ≤ r := by
    dsimp [r, n]
    exact sub_nonneg.2 (Int.floor_le t₀)
  have hr1 : r < 1 := by
    have h := Int.lt_floor_add_one t₀
    have hn : (n : ℝ) = (⌊t₀⌋ : ℝ) := rfl
    have hr : r = t₀ - (n : ℝ) := rfl
    rw [hr, hn]
    linarith
  by_cases hr : r = 0
  · have ht₀ : t₀ = (n : ℝ) := by
      have hr' : t₀ - (n : ℝ) = 0 := by simpa [r] using hr
      linarith [hr']
    obtain ⟨ε, hε, hgeo⟩ :=
      exists_isGeodesicCurveOn_loopLift_at_int (I := I) (M := M) hL hmin hfin hvar n
    exact ⟨ε, hε, by simpa [ht₀] using hgeo⟩
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    obtain ⟨ε, hε, hgeo_r⟩ :=
      exists_isGeodesicCurveOn_of_local_dist (I := I) (M := M) hL hmin hfin hvar
        (t := r) ⟨hrpos, hr1⟩
    have ht₀ : t₀ = r + (n : ℝ) := by
      dsimp [r]
      ring
    refine ⟨ε, hε, ?_⟩
    have hshift := exists_isGeodesicCurveOn_loopLift_shift (r := r) (n := n) hgeo_r
    simpa [ht₀] using hshift

/-- A constant-speed minimizing loop has a smooth periodic lift on the open unit interval. -/
private lemma contMDiffAt_loopLift_of_minimizer
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift γ) t := by
  intro t ht
  obtain ⟨ε, hε, -, hdist⟩ :=
    local_dist_eq_mul_of_minimizer (I := I) (M := M) (γ := γ) hL.le hmin hfin hvar ht
  exact TauCeti.Manifold.contMDiffAt_of_dist_eq_mul_abs (I := I) hε hL.le hdist

/-- A half-rotated constant-speed minimizing loop has a smooth periodic lift on `(0, 1)`. -/
private lemma contMDiffAt_loopLift_rotateLoop_of_minimizer
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift (rotateLoop (1 / 2) γ)) t := by
  let δ : C(Circle, M) := rotateLoop (1 / 2) γ
  have hminδ : ∀ η : C(Circle, M), Joined δ η → freeLoopLength δ ≤ freeLoopLength η :=
    minimizer_rotate (1 / 2) hmin
  have hfinδ : freeLoopLength δ < ⊤ := by
    rw [freeLoopLength_rotateLoop]
    exact hfin
  have hvarδ : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift δ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))) :=
    eVariationOn_loopLift_rotateLoop γ (1 / 2) hL.le hvar
  intro t ht
  obtain ⟨ε, hε, -, hdist⟩ :=
    local_dist_eq_mul_of_minimizer (I := I) (M := M) (γ := δ) hL.le hminδ hfinδ hvarδ ht
  exact TauCeti.Manifold.contMDiffAt_of_dist_eq_mul_abs (I := I) hε hL.le hdist

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- Smoothness at `1 / 2` of a half-rotated lift gives smoothness at every integer parameter. -/
private lemma contMDiffAt_loopLift_at_integer {γ : C(Circle, M)}
    (hδ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift (rotateLoop (1 / 2) γ)) (1 / 2)) (n : ℤ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift γ) (n : ℝ) := by
  let δ : C(Circle, M) := rotateLoop (1 / 2) γ
  have hsm_half : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift δ) (1 / 2) := by simpa [δ] using hδ
  let m : ℤ := n - 1
  have hz : (n : ℝ) - 1 / 2 = (1 / 2 : ℝ) + (m : ℝ) := by
    dsimp [m]
    push_cast
    ring
  have hsm_z : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift δ) ((n : ℝ) - 1 / 2) := by
    have hφ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ ↦ u - (m : ℝ))
        ((n : ℝ) - 1 / 2) := contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have hsm_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift δ) (((n : ℝ) - 1 / 2) - (m : ℝ)) := by
      rw [show ((n : ℝ) - 1 / 2) - (m : ℝ) = 1 / 2 by rw [hz]; ring]
      exact hsm_half
    have hcomp := hsm_at.comp ((n : ℝ) - 1 / 2) hφ
    have hper : (loopLift δ ∘ fun u : ℝ ↦ u - (m : ℝ)) = loopLift δ := by
      funext u
      simp only [Function.comp_apply]
      exact loopLift_sub_int δ m u
    rwa [hper] at hcomp
  have hφ2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ ↦ u - (1 / 2 : ℝ)) (n : ℝ) :=
    contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
  have hcomp := hsm_z.comp (n : ℝ) hφ2
  have hid : (loopLift δ ∘ fun u : ℝ ↦ u - (1 / 2 : ℝ)) = loopLift γ := by
    funext u
    simp only [Function.comp_apply]
    rw [show loopLift δ (u - (1 / 2 : ℝ)) =
      loopLift γ (u - (1 / 2 : ℝ) + 1 / 2) from loopLift_rotateLoop (1 / 2) γ (u - (1 / 2 : ℝ))]
    congr 1
    ring
  rwa [hid] at hcomp

/-- A constant-speed minimizing loop has a smooth periodic lift. -/
private lemma contMDiff_loopLift_of_minimizer
    {γ : C(Circle, M)} {L : ℝ} (hL : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ) := by
  have hsmIoo := contMDiffAt_loopLift_of_minimizer (I := I) (M := M) hL hmin hfin hvar
  have hsmIooδ :=
    contMDiffAt_loopLift_rotateLoop_of_minimizer (I := I) (M := M) hL hmin hfin hvar
  intro t₀
  let n : ℤ := ⌊t₀⌋
  let r : ℝ := t₀ - n
  have hr0 : 0 ≤ r := by
    dsimp [r, n]
    exact sub_nonneg.2 (Int.floor_le t₀)
  have hr1 : r < 1 := by
    have h := Int.lt_floor_add_one t₀
    have hn : (n : ℝ) = (⌊t₀⌋ : ℝ) := rfl
    have hr : r = t₀ - (n : ℝ) := rfl
    rw [hr, hn]
    linarith
  by_cases hr : r = 0
  · have ht₀ : t₀ = (n : ℝ) := by
      have hr' : t₀ - (n : ℝ) = 0 := by simpa [r] using hr
      linarith [hr']
    rw [ht₀]
    exact contMDiffAt_loopLift_at_integer (hsmIooδ (1 / 2) ⟨by norm_num, by norm_num⟩) n
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hsm_r : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift γ) r := hsmIoo r ⟨hrpos, hr1⟩
    have hsm_at : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopLift γ) (t₀ - (n : ℝ)) := by
      rwa [show t₀ - (n : ℝ) = r from rfl]
    have hφ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun u : ℝ ↦ u - (n : ℝ)) t₀ :=
      contMDiffAt_iff_contDiffAt.mpr (by fun_prop)
    have hcomp := hsm_at.comp t₀ hφ
    have hper : (loopLift γ ∘ fun u : ℝ ↦ u - (n : ℝ)) = loopLift γ := by
      funext u
      simp only [Function.comp_apply]
      simpa [sub_eq_add_neg] using loopLift_sub_int γ n u
    rwa [hper] at hcomp

omit [T2Space M] in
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

/-- A constant-speed minimizing loop has constant speed `L`. -/
private lemma norm_curveVelocity_eq_of_minimizer {γ : C(Circle, M)} {L : ℝ}
    (hL : 0 < L) (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (loopLift γ) (Icc (s : ℝ) (t : ℝ)) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ))))
    (hGeoC : IsGeodesicCurve I (loopLift γ)) :
    ∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = L := by
  intro t
  have hhalf : ‖TauCeti.Manifold.curveVelocity I (loopLift γ) (1 / 2)‖ = L := by
    obtain ⟨ε, hε, -, hdist⟩ :=
      local_dist_eq_mul_of_minimizer (I := I) (M := M) (γ := γ) hL.le hmin hfin hvar
        (t₀ := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
    exact TauCeti.Manifold.norm_curveVelocity_eq_of_dist_eq_mul_abs (I := I) hε hL.le hdist
  rw [← hGeoC.norm_curveVelocity_eq (1 / 2) t]
  exact hhalf

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The path length of the periodic lift is the free-loop length `L`. -/
private lemma pathELength_loopLift_eq_of_minimizer {γ : C(Circle, M)} {L : ℝ}
    (hContMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ))
    (hlen : freeLoopLength γ = ENNReal.ofReal L) :
    Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal L := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  have hΓC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (loopLift γ) (Icc (0 : ℝ) 1) :=
    (hContMDiff.of_le (by simp)).contMDiffOn
  rw [← TauCeti.Manifold.eVariationOn_eq_pathELength (I := I) (M := M) hΓC1]
  change eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) = ENNReal.ofReal L
  rw [← freeLoopLength_eq_eVariationOn_loopLift γ]
  exact hlen

/-- **A smooth closed geodesic from a constant-speed minimizing loop.**

Let `γ` be a loop minimizing `freeLoopLength` in its free homotopy class, with finite length
`L > 0`, and suppose the total variation on every subinterval `[s, t] ⊆ [0, 1]` is
`L * (t - s)`. Then the periodic lift `Γ = loopLift γ : ℝ → M` is an all-time smooth closed
geodesic: it is `1`-periodic, satisfies `Γ 1 = Γ 0`, has matching endpoint velocities, constant
speed `L` (hence nowhere-zero velocity), and its loop `loopOfLift γ` equals `γ` and is again
length-minimizing in the free homotopy class. -/
theorem isGeodesicCurve_loopLift_of_minimizer
    {γ : C(Circle, M)} {L : ℝ} (hLpos : 0 < L)
    (hmin : ∀ δ : C(Circle, M), Joined γ δ → freeLoopLength γ ≤ freeLoopLength δ)
    (hfin : freeLoopLength γ < ⊤)
    (hlen : freeLoopLength γ = ENNReal.ofReal L)
    (hvar : ∀ s t : unitInterval, s ≤ t →
      eVariationOn (γ.comp TauCeti.unitToCircle) (Icc s t) =
        ENNReal.ofReal (L * ((t : ℝ) - (s : ℝ)))) :
    IsGeodesicCurve I (loopLift γ) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ) ∧
      Function.Periodic (loopLift γ) 1 ∧
      loopLift γ 1 = loopLift γ 0 ∧
      TauCeti.Manifold.curveVelocityLift I (loopLift γ) 0 =
        TauCeti.Manifold.curveVelocityLift I (loopLift γ) 1 ∧
      TauCeti.Manifold.curveVelocity I (loopLift γ) 0 ≠ 0 ∧
      (∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = L) ∧
      loopOfLift γ = γ ∧
      (∀ δ : C(Circle, M), Joined (loopOfLift γ) δ →
        freeLoopLength (loopOfLift γ) ≤ freeLoopLength δ) ∧
      (∀ ℓ : C(Circle, M), Joined (loopOfLift γ) ℓ →
        Manifold.pathELength I (loopLift γ) 0 1 ≤
          eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ) ∧
      Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal L := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  let Γ : ℝ → M := loopLift γ
  have hvarLift := variation_loopLift_of_unitInterval hvar
  have hlocal_all :=
    exists_isGeodesicCurveOn_loopLift (I := I) (M := M) hLpos hmin hfin hvarLift
  have hacc : ∀ t : ℝ, acceleration (leviCivitaConnection I M) Γ t = 0 := by
    intro t
    obtain ⟨ε, hε, hgeo⟩ := hlocal_all t
    exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).1 hgeo).2 t ⟨by linarith, by linarith⟩
  have hContMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ Γ :=
    contMDiff_loopLift_of_minimizer hLpos hmin hfin hvarLift
  have hGeoC : IsGeodesicCurve I Γ :=
    (TauCeti.Manifold.isGeodesicCurve_iff).2
      ⟨hContMDiff.of_le (by simp), hacc⟩
  have hΓ10 : Γ 1 = Γ 0 := (loopLift_zero_eq_one γ).symm
  have hper : Function.Periodic Γ 1 := loopLift_periodic γ
  have hvelper : Function.Periodic (TauCeti.Manifold.curveVelocity I Γ) 1 :=
    fun t ↦ (loopLift_periodic γ).curveVelocity_add (I := I) (t := t)
  have hvelLift : TauCeti.Manifold.curveVelocityLift I Γ 0 =
      TauCeti.Manifold.curveVelocityLift I Γ 1 :=
    by
      rw [TauCeti.Manifold.curveVelocityLift_apply, TauCeti.Manifold.curveVelocityLift_apply]
      have hc : TauCeti.Manifold.curveVelocity I Γ 1 = TauCeti.Manifold.curveVelocity I Γ 0 := by
        have h0 := hvelper 0
        rw [zero_add] at h0
        exact h0
      apply TotalSpace.ext hΓ10.symm
      exact (heq_of_eq hc).symm
  have hnorm := norm_curveVelocity_eq_of_minimizer (I := I) (M := M) hLpos hmin hfin hvarLift hGeoC
  have hvelne : TauCeti.Manifold.curveVelocity I Γ 0 ≠ 0 := by
    intro hzero
    have h := hnorm 0
    rw [hzero, norm_zero] at h
    linarith
  have hloopEq : loopOfLift γ = γ := loopOfLift_eq γ
  have hminLoop : ∀ η : C(Circle, M), Joined (loopOfLift γ) η →
      freeLoopLength (loopOfLift γ) ≤ freeLoopLength η := loopOfLift_minimal γ hmin
  have hpath := pathELength_loopLift_eq_of_minimizer (I := I) (M := M) hContMDiff hlen
  have hminJ : ∀ ℓ : C(Circle, M), Joined (loopOfLift γ) ℓ →
      Manifold.pathELength I (loopLift γ) 0 1 ≤
        eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ := by
    intro ℓ hℓ
    rw [hpath]
    have hle := loopOfLift_minimal γ hmin ℓ hℓ
    rw [loopOfLift_eq] at hle
    rw [← hlen]
    rw [TauCeti.freeLoopLength_def ℓ] at hle
    exact hle
  exact ⟨hGeoC, hContMDiff, hper, hΓ10, hvelLift, hvelne, hnorm, hloopEq, hminLoop, hminJ, hpath⟩

omit [T2Space M] in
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
    rw [edist_dist, ENNReal.ofReal_eq_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  apply ContinuousMap.ext_unitToCircle
  intro t
  rw [ContinuousMap.const_apply]
  simpa [TauCeti.unitToCircle_one] using hval t 1

omit [T2Space M] in
/-- A noncontractible free loop cannot have a length-minimizing representative of zero length. -/
lemma freeLoopLength_pos_of_not_mem_contractibleLoops
    {γ₀ : C(Circle, M)} (hnc : γ₀ ∉ TauCeti.contractibleLoops M)
    {γ : C(Circle, M)} (hγmem : γ ∈ pathComponent γ₀)
    (hzero : freeLoopLength γ = 0) : False := by
  have heq : γ = ContinuousMap.const Circle (γ 1) := eq_const_of_freeLoopLength_eq_zero hzero
  have hjoin : Joined γ₀ (ContinuousMap.const Circle (γ 1)) := by
    have h1 : Joined γ₀ γ := mem_pathComponent_iff.mp hγmem
    rwa [heq] at h1
  exact hnc (TauCeti.pathComponent_const_subset_contractibleLoops (γ 1)
    (mem_pathComponent_iff.mpr hjoin.symm))

/-- **A shortest noncontractible loop is a smooth closed geodesic with periodic velocity.**

On a compact Riemannian manifold, a noncontractible free loop has a length-minimizing
representative `γ` in its free homotopy class whose periodic lift `loopLift γ` is an all-time
smooth closed geodesic with:

* `loopLift γ 1 = loopLift γ 0` and `loopLift γ` is `1`-periodic;
* matching endpoint velocity lifts and nowhere-zero velocity;
* constant speed `L > 0`, which is the minimal length in the free homotopy class;
* `loopOfLift γ = γ`, so the geodesic loop is the minimizer itself;
* global minimality: for every `ℓ` joined to `loopOfLift γ`,
  `pathELength I (loopLift γ) 0 1 ≤ eVariationOn (ℓ ∘ unitToCircle) univ`. -/
theorem exists_smooth_closed_geodesic_of_noncontractible
    [CompactSpace M] (γ₀ : C(Circle, M)) (hnc : γ₀ ∉ TauCeti.contractibleLoops M) :
    ∃ γ : C(Circle, M), γ ∈ pathComponent γ₀ ∧ ∃ L : ℝ, 0 < L ∧
      freeLoopLength γ = ENNReal.ofReal L ∧
      IsGeodesicCurve I (loopLift γ) ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ) ∧
      Function.Periodic (loopLift γ) 1 ∧
      loopLift γ 1 = loopLift γ 0 ∧
      TauCeti.Manifold.curveVelocityLift I (loopLift γ) 0 =
        TauCeti.Manifold.curveVelocityLift I (loopLift γ) 1 ∧
      TauCeti.Manifold.curveVelocity I (loopLift γ) 0 ≠ 0 ∧
      (∀ t : ℝ, ‖TauCeti.Manifold.curveVelocity I (loopLift γ) t‖ = L) ∧
      loopOfLift γ = γ ∧
      (∀ ℓ : C(Circle, M), Joined (loopOfLift γ) ℓ →
        Manifold.pathELength I (loopLift γ) 0 1 ≤
          eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ) ∧
      Manifold.pathELength I (loopLift γ) 0 1 = ENNReal.ofReal L := by
  classical
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨γ, hγmem, L, hlen, hmin, _, hvar⟩ :=
    exists_length_minimizer_mem_pathComponent (IM := I) (M := M) γ₀
  have hLne : L ≠ 0 := by
    intro hL0
    exact freeLoopLength_pos_of_not_mem_contractibleLoops hnc hγmem
      (by rw [hlen, hL0]; simp)
  set Lr : ℝ := (L : ℝ) with hLr
  have hLpos : 0 < Lr := by
    rw [hLr]
    exact_mod_cast (pos_iff_ne_zero.mpr hLne)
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
  have hfin : freeLoopLength γ < ⊤ := by
    rw [hlen']
    exact ENNReal.ofReal_lt_top
  obtain ⟨hgeo, hsmooth, hper, hγ10, hvelLift, hvelne, hnorm, hloopEq, -, hminJ', hpath⟩ :=
    isGeodesicCurve_loopLift_of_minimizer (I := I) (M := M) hLpos hminJ hfin hlen' hvar'
  exact ⟨γ, hγmem, Lr, hLpos, hlen', hgeo, hsmooth, hper, hγ10, hvelLift, hvelne, hnorm, hloopEq,
    hminJ', hpath⟩

end MinimizingClosedGeodesic

end TauCeti.Manifold.Synge
