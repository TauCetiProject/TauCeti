/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FirstVariation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.EndpointVariation
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed

/-!
# Shortest geodesics to a set leave it orthogonally

Let `N` be a subset of a boundaryless Riemannian manifold `M` and `p` a point of `M`. Suppose a
geodesic `γ` on `[a, b]` from a point `γ a` of `N` to `γ b = p` has length at most the distance
`infEDist p N` from `p` to `N`, so that it realizes this distance. This file proves that `γ`
leaves `N` orthogonally: its initial velocity is orthogonal to the velocity at `0` of every `C²`
curve `σ` with `σ 0 = γ a` and `σ s ∈ N` for `s` near `0`. When `N`
contains, near `γ a`, the image of a `C²` map `f`, for instance a parametrization of an embedded
submanifold, the initial velocity therefore lies in the normal space of `f`, the orthogonal
complement of the range of its differential (`TauCeti.orthogonalNormalSpace`).

The proof is the first variation of length with a moving endpoint. The endpoint variation of
`TauCeti.Manifold.exists_contMDiffAt_endpointVariation` moves the initial point of `γ` along `σ`
and fixes the endpoint `p`. Its curves near `γ` join a point of `N` to `p`, so they are at least
as long as `infEDist p N`, hence at least as long as `γ`. The length therefore has a local
minimum at `γ`, and by `TauCeti.Manifold.inner_variationField_curveVelocity_eq_of_isLocalExtr`
the boundary terms of its first variation agree. The term at `p` vanishes because `p` is fixed,
and the term at `γ a` is the inner product of the two velocities.

In a complete Riemannian manifold, a closed nonempty set `N` has a point nearest to any `p`, by
properness, and a minimizing geodesic joins them (`exists_isGeodesicCurve_pathELength_eq_infEDist`).
Hence the distance from `p` to `N` is attained by a geodesic which leaves `N` orthogonally.

## Main results

In the namespace `TauCeti.Manifold`:

* `inner_curveVelocity_eq_zero_of_pathELength_le_infEDist`: a geodesic on `[a, b]` whose length is
  at most the distance from `γ b` to `N` is orthogonal at `γ a` to every `C²` curve in `N` through
  `γ a`.
* `IsGeodesicCurve.inner_curveVelocity_eq_zero_of_pathELength_le_infEDist`: the same for a
  geodesic defined for all time.
* `curveVelocity_mem_orthogonalNormalSpace_of_pathELength_le_infEDist`: the initial velocity of
  such a geodesic lies in the normal space `TauCeti.orthogonalNormalSpace` at an interior point of
  any `C²` map whose values near that point lie in `N`.
* `exists_isGeodesicCurve_pathELength_eq_infEDist`: in a complete Riemannian manifold, the
  distance from a point to a closed nonempty set is realized by a geodesic segment from a point of
  the set.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 9, §2, Proposition 2.4 and its
  application to geodesics minimizing the distance to a submanifold.
* J. M. Lee, *Introduction to Riemannian Manifolds*, GTM 176, 2nd ed., 2018, Ch. 6, the first
  variation formula and its consequence for curves minimizing the distance to a submanifold.
-/

public section

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {N : Set M} {γ σ : ℝ → M} {a b : ℝ}

open scoped InnerProductSpace

/-- **A shortest geodesic to a set leaves it orthogonally.** Let `γ` be `C²` at every point of
`[a, b]` (`a < b`) and a geodesic on `(a, b)`, whose length on `[a, b]` is at most the distance
`infEDist (γ b) N` from its endpoint to a set `N`. Then its initial velocity is orthogonal to the
velocity at `0` of every curve `σ` which is `C²` at `0`, with `σ 0 = γ a` and `σ s ∈ N` for `s`
near `0`. -/
theorem inner_curveVelocity_eq_zero_of_pathELength_le_infEDist (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hgeo : IsGeodesicCurveOn I γ (Ioo a b))
    (hmin : Manifold.pathELength I γ a b ≤ infEDist (γ b) N)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 σ 0) (hσ0 : σ 0 = γ a) (hσN : ∀ᶠ s in 𝓝 0, σ s ∈ N) :
    ⟪curveVelocity I γ a, curveVelocity I σ 0⟫_ℝ = 0 := by
  have : IsManifold I 1 M := .of_le one_le_two
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  -- The geodesic has constant speed `C`, that of its midpoint; for `C = 0` there is nothing to do.
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hspeed : ∀ t ∈ Icc a b, ‖curveVelocity I γ t‖ = ‖curveVelocity I γ ((a + b) / 2)‖ :=
    norm_curveVelocity_eq_Icc_of_Ioo hab (fun t ht ↦ (hγ t ht).of_le one_le_two) fun t ht ↦ by
      simpa only [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht),
        curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm)] using
        hgeo.norm_curveVelocityWithin_eq isPreconnected_Ioo ht hm
  rcases (norm_nonneg (curveVelocity I γ ((a + b) / 2))).eq_or_lt with h0 | hC
  · rw [norm_eq_zero.1 ((hspeed a (left_mem_Icc.2 hab.le)).trans h0.symm)]
    exact inner_zero_left _
  -- Move the initial point of `γ` along `σ`, keeping its endpoint `γ b` fixed.
  obtain ⟨F, rfl, hF, hFa, hFb⟩ := exists_contMDiffAt_endpointVariation (n := 2) hab.ne
    (hγ a (left_mem_Icc.2 hab.le)).continuousAt hσ hσ0.symm
  have hFγ (t : ℝ) (ht : t ∈ Icc a b) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    hF t (hγ t ht)
  -- Nearby curves of the variation join a point of `N` to `γ b`, so they are at least as long as
  -- `infEDist (γ b) N`, hence as long as `γ`.
  have hlocal : IsLocalMin (fun s ↦ (Manifold.pathELength I (F s) a b).toReal) 0 := by
    filter_upwards [eventually_contMDiffAt_slice isCompact_Icc (by decide) hFγ,
      eventually_pathELength_ne_top_of_contMDiffAt fun t ht ↦ (hFγ t ht).of_le one_le_two,
      hFa, hσN] with s hs hfin hsa hsN
    refine ENNReal.toReal_mono hfin (hmin.trans ?_)
    calc infEDist (F 0 b) N ≤ edist (F 0 b) (F s a) := infEDist_le_edist_of_mem (hsa ▸ hsN)
      _ = Manifold.riemannianEDist I (F s a) (F s b) := by
        rw [edist_comm, IsRiemannianManifold.out (I := I), hFb s]
      _ ≤ Manifold.pathELength I (F s) a b :=
        Manifold.riemannianEDist_le_pathELength
          (fun t ht ↦ ((hs t ht).of_le one_le_two).contMDiffWithinAt) rfl rfl hab.le
  -- The first variation of length at this local minimum has equal boundary terms; the one at the
  -- fixed endpoint `γ b` vanishes.
  have heq := inner_variationField_curveVelocity_eq_of_isLocalExtr hab.le hFγ hC hspeed hgeo
    (IsMinFilter.isExtrFilter hlocal)
  rwa [real_inner_comm,
    variationField_eq_zero (Eventually.of_forall fun s ↦ (hFb s).trans (hFb 0).symm),
    inner_zero_left, variationField_apply, EventuallyEq.curveVelocity_eq hFa] at heq

/-- **A shortest all-time geodesic to a set leaves it orthogonally.** Let `γ` be a geodesic
defined for all time and `a < b`. If the length of `γ` on `[a, b]` is at most the distance
`infEDist (γ b) N` from its endpoint to a set `N`, then `γ'(a)` is orthogonal to the velocity at
`0` of every curve `σ` which is `C²` at `0`, with `σ 0 = γ a` and `σ s ∈ N` for `s` near `0`. -/
theorem IsGeodesicCurve.inner_curveVelocity_eq_zero_of_pathELength_le_infEDist
    (hγ : IsGeodesicCurve I γ) (hab : a < b)
    (hmin : Manifold.pathELength I γ a b ≤ infEDist (γ b) N)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 σ 0) (hσ0 : σ 0 = γ a) (hσN : ∀ᶠ s in 𝓝 0, σ s ∈ N) :
    ⟪curveVelocity I γ a, curveVelocity I σ 0⟫_ℝ = 0 :=
  have hγ' : IsGeodesicCurveOn I γ univ := isGeodesicCurveOn_univ.mpr hγ
  TauCeti.Manifold.inner_curveVelocity_eq_zero_of_pathELength_le_infEDist hab
    (fun _ _ ↦ hγ'.contMDiffOn.contMDiffAt univ_mem)
    (hγ'.mono isOpen_Ioo.uniqueDiffOn (subset_univ _)) hmin hσ hσ0 hσN

section Submanifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- **A shortest geodesic to a submanifold is normal to it.** Let `γ` be `C²` at every point of
`[a, b]` (`a < b`) and a geodesic on `(a, b)`, whose length on `[a, b]` is at most the distance
`infEDist (γ b) N` from its endpoint to a set `N`. If `f` is `C²` at an interior point `x` with
`f x = γ a` and `f y ∈ N` for `y` near `x`, then the initial velocity of `γ` lies in the normal
space `TauCeti.orthogonalNormalSpace I' I f x`, the orthogonal complement of the range of
`mfderiv I' I f x`. -/
theorem curveVelocity_mem_orthogonalNormalSpace_of_pathELength_le_infEDist (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hgeo : IsGeodesicCurveOn I γ (Ioo a b))
    (hmin : Manifold.pathELength I γ a b ≤ infEDist (γ b) N) {f : P → M} {x : P}
    (hx : I'.IsInteriorPoint x) (hf : ContMDiffAt I' I 2 f x) (hfx : f x = γ a)
    (hfN : ∀ᶠ y in 𝓝 x, f y ∈ N) :
    curveVelocity I γ a ∈ orthogonalNormalSpace I' I f x := by
  -- Realize each `v` as the velocity of a curve `c` through `x`; then `f ∘ c` is a curve in `N`.
  have key (v : TangentSpace I' x) : ⟪curveVelocity I γ a, mfderiv I' I f x v⟫_ℝ = 0 := by
    obtain ⟨c, rfl, hc, hcv⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hx v (0 : ℝ)
    rw [← hcv, ← curveVelocity_map (hf.mdifferentiableAt two_ne_zero)
      (hc.mdifferentiableAt two_ne_zero)]
    exact inner_curveVelocity_eq_zero_of_pathELength_le_infEDist hab hγ hgeo hmin (hf.comp 0 hc)
      hfx (hc.continuousAt.tendsto.eventually hfN)
  -- The normal space uses the metric at `f x`, which is the metric at `γ a`.
  refine mem_orthogonalNormalSpace_iff.2 fun v ↦ ?_
  have hv := key v
  generalize mfderiv I' I f x v = w at hv ⊢
  rw [hfx]
  exact (real_inner_comm (curveVelocity I γ a) w).trans hv

end Submanifold

end TauCeti.Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

/-- **The distance to a closed set is realized by a geodesic.** In a complete Riemannian manifold,
for a closed nonempty set `N` and a point `p`, there is a geodesic `γ` defined for all time, with
`γ 0 ∈ N` and `γ 1 = p`, whose length on `[0, 1]` is the distance from `p` to `N`. By
`IsGeodesicCurve.inner_curveVelocity_eq_zero_of_pathELength_le_infEDist`, it leaves `N`
orthogonally. -/
theorem exists_isGeodesicCurve_pathELength_eq_infEDist {N : Set M} (hN : IsClosed N)
    (hne : N.Nonempty) (p : M) :
    ∃ γ : ℝ → M, IsGeodesicCurve I γ ∧ γ 0 ∈ N ∧ γ 1 = p ∧
      Manifold.pathELength I γ 0 1 = infEDist p N := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have := properSpace_of_completeSpace I (M := M)
  obtain ⟨q, hqN, hq⟩ := hN.exists_infDist_eq_dist hne p
  obtain ⟨γ, hγ, _, hγ0, hγ1, hspeed⟩ :=
    exists_isGeodesicCurve_norm_curveVelocity_eq_dist_div (I := I) zero_lt_one q p
  refine ⟨γ, hγ, hγ0 ▸ hqN, hγ1, ?_⟩
  rw [pathELength_eq_of_norm_curveVelocity_eq (C := dist q p) fun t _ ↦ by
      rw [hspeed, sub_zero, div_one], sub_zero, ENNReal.ofReal_one, mul_one,
    dist_comm, ← hq, infDist, ENNReal.ofReal_toReal (infEDist_ne_top hne)]

end TauCeti.Manifold
