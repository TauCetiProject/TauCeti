/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Hessian.SquaredDistance
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Sublevel
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

/-!
# Small closed geodesic balls are regular domains with strictly convex boundary

Let `(M, g)` be a boundaryless Riemannian manifold whose metric space structure is its Riemannian
distance, and let `p ∈ M`. On a normal ball `B(p, r)` the squared distance `d(p, ·)²` is smooth,
and its differential vanishes only at `p`. So for every open `W ⊆ B(p, r)` and every `c ≠ 0`, the
value `c` is a regular value of `d(p, ·)²` on the open submanifold `W`
(`TauCeti.Manifold.IsNormalDomain.isRegularValue_dist_sq_comp_subtypeVal`). For `R ≠ 0` the
sublevel `{z ∈ W | d(p, z)² ≤ R²}` is therefore a Riemannian manifold with boundary
(`TauCeti.geodesicBallSublevelChartedSpace`, `TauCeti.geodesicBallSublevelRiemannianBundle`):
a regular domain of `W`, with the metric restricted from `M` and the defining function
`R² - d(p, ·)²`. Its manifold boundary is the geodesic sphere `{z ∈ W | d(p, z) = |R|}`
(`TauCeti.boundary_geodesicBallSublevel`). When `closedBall p R ⊆ W`, the sublevel is the closed
geodesic ball `closedBall p R` (`TauCeti.image_subtypeVal_geodesicBallSublevel`), and it is
compact as soon as the closed tangent ball of radius `R ≥ 0` lies in the normal domain, for
instance for `R < r` (`TauCeti.compactSpace_geodesicBallSublevel`).

Its boundary is strictly convex wherever the level sets of `d(p, ·)²` are strictly concave from
the superlevel sets (`TauCeti.isStrictlyConvexBoundary_geodesicBallSublevel`). Being a normal ball
is not enough for this: on the unit sphere the normal radius at `p` is `π`, but the geodesic sphere
of radius `R` is strictly concave from the superlevel sets only for `R < π/2`. What is needed is
that the Hessian of `d(p, ·)²`, which is `2 g` at `p`, stays positive definite. This holds on every
small enough normal ball
(`TauCeti.Manifold.exists_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq`),
so every point is the centre of a normal ball `B(p, r)` on which the level sets of `d(p, ·)²` are
strictly concave from the superlevel sets away from `p`
(`TauCeti.exists_isNormalDomain_ball_isStrictlyConcaveLevelSetOn_dist_sq`). For such `r` and
`0 < R < r`, the closed geodesic ball `closedBall p R`, as a regular domain of `B(p, r)`, is
compact with strictly convex boundary
(`TauCeti.exists_isNormalDomain_ball_compactSpace_isStrictlyConvexBoundary_geodesicBallSublevel`).
For centers in a compact set, the theorem
`exists_pos_isNormalDomain_ball_compactSpace_isStrictlyConvexBoundary_geodesicBallSublevel`
in the `IsCompact` namespace supplies a single radius.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 6, Problem 6-5 and Theorem 6.17.
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Example 3.1.4.
* Related formalizations: <https://github.com/frenzymath/lean-eval-submissions> and
  <https://github.com/frenzymath/PoincareConjecture>.
-/

public section

open Bundle Module Set TopologicalSpace
open scoped ContDiff Manifold TauCeti

noncomputable section

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p : M} {U : Set (TangentSpace I p)} {r R : ℝ} {W : Opens M}

namespace TauCeti

namespace Manifold.IsNormalDomain

/-- On an open set `W` inside a metric normal ball about `p`, the squared distance from `p` is
smooth. -/
theorem contMDiff_dist_sq_comp_subtypeVal (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hW : (W : Set M) ⊆ Metric.ball p r) :
    ContMDiff I 𝓘(ℝ) ∞ (fun z : W ↦ dist p (z : M) ^ 2) :=
  (h.contMDiffOn_dist_sq hU).comp_contMDiff contMDiff_subtypeVal fun z ↦ hW z.property

/-- On an open set `W` inside a metric normal ball about `p`, every nonzero value of the squared
distance from `p` is a regular value: its differential vanishes only at `p`, where it takes the
value `0`. -/
theorem isRegularValue_dist_sq_comp_subtypeVal (h : IsNormalDomain I M p U)
    (hU : Metric.ball 0 r ⊆ U) (hW : (W : Set M) ⊆ Metric.ball p r) {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue I 𝓘(ℝ) (fun z : W ↦ dist p (z : M) ^ 2) c := by
  refine isRegularValue_iff.2 fun z hz ↦ ?_
  have hne : (z : M) ≠ p := by
    rintro hzp
    rw [hzp, dist_self, zero_pow two_ne_zero] at hz
    exact hc hz.symm
  exact (isRegularPoint_iff_mvfderiv_ne_zero.2
    (h.mvfderiv_dist_sq_ne_zero hU (hW z.property) hne)).comp (isRegularPoint_subtype_val z)

end Manifold.IsNormalDomain

/-- The Hessian lower bound on a normal ball gives strict concavity of the nonzero level sets
of squared distance from the center. -/
private theorem isStrictlyConcaveLevelSetOn_dist_sq_of_hessian_bound
    (h : IsNormalDomain I M p (Metric.ball 0 r))
    (hH : ∀ q ∈ Metric.ball p r, ∀ v : TangentSpace I q,
      ‖v‖ ^ 2 ≤ hessian I (fun x ↦ dist p x ^ 2) q v v) :
    IsStrictlyConcaveLevelSetOn I (fun x ↦ dist p x ^ 2) (Metric.ball p r \ {p}) :=
  isStrictlyConcaveLevelSetOn_iff.2 fun q hq ↦ isStrictlyConcaveLevelSetAt_iff.2
    ⟨h.mvfderiv_dist_sq_ne_zero subset_rfl hq.1 hq.2, fun v hv _ ↦
      (pow_pos (norm_pos_iff.2 hv) 2).trans_le (hH q hq.1 v)⟩

/-- **Small geodesic spheres are concave from the superlevel sets.** Every point `p` is the centre
of a normal ball `B(p, r)`, `r > 0`, on which the level set of the squared distance from `p`
through every point other than `p` is strictly concave from the superlevel sets. -/
theorem exists_isNormalDomain_ball_isStrictlyConcaveLevelSetOn_dist_sq (p : M) :
    ∃ r > 0, IsNormalDomain I M p (Metric.ball 0 r) ∧
      IsStrictlyConcaveLevelSetOn I (fun x ↦ dist p x ^ 2) (Metric.ball p r \ {p}) := by
  obtain ⟨r, hr, h, hH⟩ :=
    exists_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (I := I) p one_lt_two
  exact ⟨r, hr, h, isStrictlyConcaveLevelSetOn_dist_sq_of_hessian_bound h
    fun q hq v ↦ by simpa using hH q (Metric.mem_ball'.1 hq) v⟩

section Sublevel

variable (h : IsNormalDomain I M p U) (hU : Metric.ball 0 r ⊆ U)
  (hW : (W : Set M) ⊆ Metric.ball p r) (hR : R ≠ 0) {n : ℕ} (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the sublevel `{z ∈ W | d(p, z)² ≤ R²}` of an open set `W` inside a
metric normal ball about `p`: `TauCeti.scalarRegularSublevelChartedSpace` for the squared distance
from `p` at its regular value `R²`. -/
abbrev geodesicBallSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} :=
  scalarRegularSublevelChartedSpace ((h.contMDiff_dist_sq_comp_subtypeVal hU hW).of_le
    ENat.LEInfty.out) (h.isRegularValue_dist_sq_comp_subtypeVal hU hW (pow_ne_zero 2 hR)) hn

/-- The sublevel `{z ∈ W | d(p, z)² ≤ R²}` is a smooth manifold with boundary. -/
theorem isManifold_geodesicBallSublevel :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    IsManifold (𝓡∂ (n + 1)) ∞ {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} :=
  isManifold_scalarRegularSublevel (h.isRegularValue_dist_sq_comp_subtypeVal hU hW
    (pow_ne_zero 2 hR)) hn ENat.LEInfty.out (h.contMDiff_dist_sq_comp_subtypeVal hU hW)

/-- The metric of `M`, restricted to `W`, pulled back to the sublevel `{z ∈ W | d(p, z)² ≤ R²}`
along its inclusion: `TauCeti.scalarRegularSublevelMetric` for the squared distance at `R²`. -/
abbrev geodesicBallSublevelRiemannianBundle :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    RiemannianBundle (fun z : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦
      TangentSpace (𝓡∂ (n + 1)) z) :=
  letI := geodesicBallSublevelChartedSpace h hU hW hR hn
  haveI := isManifold_geodesicBallSublevel h hU hW hR hn
  ⟨(scalarRegularSublevelMetric (h.contMDiff_dist_sq_comp_subtypeVal hU hW)
    (h.isRegularValue_dist_sq_comp_subtypeVal hU hW (pow_ne_zero 2 hR)) hn).toRiemannianMetric⟩

/-- The metric `TauCeti.geodesicBallSublevelRiemannianBundle` is smooth. -/
theorem isContMDiffRiemannianBundle_geodesicBallSublevel :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    haveI := isManifold_geodesicBallSublevel h hU hW hR hn
    letI := geodesicBallSublevelRiemannianBundle h hU hW hR hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun z : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ TangentSpace (𝓡∂ (n + 1)) z) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel (h.contMDiff_dist_sq_comp_subtypeVal hU hW)
    (h.isRegularValue_dist_sq_comp_subtypeVal hU hW (pow_ne_zero 2 hR)) hn

/-- **The boundary of the geodesic-ball sublevel is the geodesic sphere.** For its half-space
atlas, the manifold boundary of the sublevel `{z ∈ W | d(p, z)² ≤ R²}` consists of its points at
distance `|R|` from `p`. -/
theorem boundary_geodesicBallSublevel :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    (𝓡∂ (n + 1)).boundary {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} =
      {z : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} | dist p ((z : W) : M) = |R|} := by
  rw [boundary_scalarRegularSublevel (h.isRegularValue_dist_sq_comp_subtypeVal hU hW
    (pow_ne_zero 2 hR)) hn ENat.LEInfty.out (h.contMDiff_dist_sq_comp_subtypeVal hU hW)]
  ext z
  rw [mem_ofPred_eq, mem_ofPred_eq, sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg dist_nonneg]

/-- A point of the sublevel `{z ∈ W | d(p, z)² ≤ R²}` lies on its manifold boundary exactly when
it is at distance `|R|` from `p`. -/
theorem mem_boundary_geodesicBallSublevel_iff
    (z : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    z ∈ (𝓡∂ (n + 1)).boundary {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↔
      dist p ((z : W) : M) = |R| := by
  rw [boundary_geodesicBallSublevel h hU hW hR hn, mem_ofPred_eq]

/-- **Small closed geodesic balls have strictly convex boundary.** Let `W` be an open set inside
a metric normal ball `B(p, r)`. If the level sets of the squared distance from `p` are strictly
concave from the superlevel sets on `W ∖ {p}`, then for every `R ≠ 0` the regular domain
`{z ∈ W | d(p, z)² ≤ R²}` of `W`, with its half-space atlas and the metric restricted from `M`, has
strictly convex boundary. -/
theorem isStrictlyConvexBoundary_geodesicBallSublevel
    (hconc : IsStrictlyConcaveLevelSetOn I (fun x ↦ dist p x ^ 2) ((W : Set M) \ {p})) :
    letI := geodesicBallSublevelChartedSpace h hU hW hR hn
    haveI := isManifold_geodesicBallSublevel h hU hW hR hn
    letI := geodesicBallSublevelRiemannianBundle h hU hW hR hn
    haveI := isContMDiffRiemannianBundle_geodesicBallSublevel h hU hW hR hn
    IsStrictlyConvexBoundary n {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} := by
  have hf := h.contMDiff_dist_sq_comp_subtypeVal hU hW
  have hreg := h.isRegularValue_dist_sq_comp_subtypeVal hU hW (pow_ne_zero 2 hR)
  let := geodesicBallSublevelChartedSpace h hU hW hR hn
  have := isManifold_geodesicBallSublevel h hU hW hR hn
  let := geodesicBallSublevelRiemannianBundle h hU hW hR hn
  have := isContMDiffRiemannianBundle_geodesicBallSublevel h hU hW hR hn
  refine isStrictlyConvexBoundary_iff.2 fun q ↦ ?_
  have hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) I
      (fun z : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ↦ ((z : W) : M)) :=
    (IsLocalRiemannianIsometry.subtype_val W).comp
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn)
  -- The point `j q` of `M` lies in the normal ball, at distance `|R| ≠ 0` from `p`.
  set y : M := (((q : {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) : W) : M)
  have hyW : y ∈ (W : Set M) := Subtype.property _
  have hy : dist p y = |R| := (mem_boundary_geodesicBallSublevel_iff h hU hW hR hn _).1 q.property
  have hyp : y ≠ p := fun hyp ↦ hR <| abs_eq_zero.1 <| by rw [← hy, hyp, dist_self]
  have hρ : ContMDiffAt I 𝓘(ℝ) 2 (fun x : M ↦ R ^ 2 - dist p x ^ 2) y :=
    contMDiffAt_const.sub (((h.contMDiffOn_dist_sq hU).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hW hyW))).of_le (by simp))
  rw [IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt
    (ρ := fun x : M ↦ R ^ 2 - dist p x ^ 2)
    (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn) hj (mem_univ _) hρ]
  have hfun : (fun x : M ↦ -(R ^ 2 - dist p x ^ 2)) = fun x : M ↦ dist p x ^ 2 - R ^ 2 :=
    funext fun x ↦ by ring
  rw [hfun, isStrictlyConcaveLevelSetAt_sub_const_iff]
  exact hconc.isStrictlyConcaveLevelSetAt ⟨hyW, hyp⟩

end Sublevel

/-- **The sublevel is the closed geodesic ball.** If the closed ball `closedBall p R`, `R ≥ 0`,
lies in the open set `W`, then as a subset of `M` the sublevel `{z ∈ W | d(p, z)² ≤ R²}` is
`closedBall p R`. -/
theorem image_subtypeVal_geodesicBallSublevel (hR : 0 ≤ R) (hRW : Metric.closedBall p R ⊆ W) :
    (Subtype.val : W → M) '' {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} =
      Metric.closedBall p R := by
  ext x
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
    Metric.mem_closedBall, dist_comm x p]
  rw [pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hRW (Metric.mem_closedBall'.2 hx), hx⟩⟩

/-- **Small closed geodesic balls are compact.** If the closed tangent ball of radius `R ≥ 0` lies
in a normal domain at `p` and the closed ball `closedBall p R` lies in the open set `W`, then the
sublevel `{z ∈ W | d(p, z)² ≤ R²}` is compact. -/
theorem isCompact_geodesicBallSublevel (h : IsNormalDomain I M p U)
    (hRU : Metric.closedBall 0 R ⊆ U) (hR : 0 ≤ R) (hRW : Metric.closedBall p R ⊆ W) :
    IsCompact {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_subtypeVal_geodesicBallSublevel hR hRW]
  exact h.isCompact_closedBall hRU

/-- **Small closed geodesic balls are compact manifolds.** Under the hypotheses of
`TauCeti.isCompact_geodesicBallSublevel`, the sublevel `{z ∈ W | d(p, z)² ≤ R²}` is a compact
space. -/
theorem compactSpace_geodesicBallSublevel (h : IsNormalDomain I M p U)
    (hRU : Metric.closedBall 0 R ⊆ U) (hR : 0 ≤ R) (hRW : Metric.closedBall p R ⊆ W) :
    CompactSpace {z : W | dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} :=
  isCompact_iff_compactSpace.1 (isCompact_geodesicBallSublevel h hRU hR hRW)

end TauCeti

namespace IsCompact

open TauCeti in
/-- For centers in a compact set, one radius works for all the compact regular domains with
strictly convex boundary given by smaller closed geodesic balls. -/
theorem exists_pos_isNormalDomain_ball_compactSpace_isStrictlyConvexBoundary_geodesicBallSublevel
    {K : Set M} (hK : IsCompact K) {n : ℕ} (hn : finrank ℝ E = n + 1) :
    ∃ r > 0, ∀ p ∈ K, ∃ h : IsNormalDomain I M p (Metric.ball 0 r), ∀ R (hR : 0 < R), R < r →
      CompactSpace {z : (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens M) |
        dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ∧
      letI := geodesicBallSublevelChartedSpace (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      haveI := isManifold_geodesicBallSublevel (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      letI := geodesicBallSublevelRiemannianBundle (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      haveI := isContMDiffRiemannianBundle_geodesicBallSublevel
        (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h subset_rfl subset_rfl hR.ne' hn
      IsStrictlyConvexBoundary n {z : (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens M) |
        dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} := by
  obtain ⟨r, hr, hh⟩ :=
    hK.exists_pos_isNormalDomain_ball_mul_norm_sq_le_hessian_dist_sq (I := I) one_lt_two
  refine ⟨r, hr, fun p hp ↦ ?_⟩
  obtain ⟨h, hH⟩ := hh p hp
  have hconc := isStrictlyConcaveLevelSetOn_dist_sq_of_hessian_bound h
    fun q hq v ↦ by simpa using hH q hq v
  exact ⟨h, fun R hR hRr ↦
    ⟨compactSpace_geodesicBallSublevel h (Metric.closedBall_subset_ball hRr) hR.le
      (Metric.closedBall_subset_ball hRr),
    isStrictlyConvexBoundary_geodesicBallSublevel h subset_rfl subset_rfl hR.ne' hn hconc⟩⟩

end IsCompact

namespace TauCeti

/-- **Small closed geodesic balls** (the closed-ball part of Paternain–Salo–Uhlmann, Example
3.1.4). Every point `p` of `M`, of dimension `n + 1`, is the centre of a normal ball `B(p, r)`,
`r > 0`, such that for every `0 < R < r` the regular domain `{z ∈ B(p, r) | d(p, z)² ≤ R²}` of
`B(p, r)`, which is the closed geodesic ball `closedBall p R`, is compact and has strictly convex
boundary. -/
theorem exists_isNormalDomain_ball_compactSpace_isStrictlyConvexBoundary_geodesicBallSublevel
    (p : M) {n : ℕ} (hn : finrank ℝ E = n + 1) :
    ∃ r > 0, ∃ h : IsNormalDomain I M p (Metric.ball 0 r), ∀ R (hR : 0 < R), R < r →
      CompactSpace {z : (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens M) |
        dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} ∧
      letI := geodesicBallSublevelChartedSpace (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      haveI := isManifold_geodesicBallSublevel (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      letI := geodesicBallSublevelRiemannianBundle (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h
        subset_rfl subset_rfl hR.ne' hn
      haveI := isContMDiffRiemannianBundle_geodesicBallSublevel
        (W := ⟨Metric.ball p r, Metric.isOpen_ball⟩) h subset_rfl subset_rfl hR.ne' hn
      IsStrictlyConvexBoundary n {z : (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens M) |
        dist p (z : M) ^ (2 : ℕ) ≤ R ^ (2 : ℕ)} := by
  have hK : IsCompact ({p} : Set M) := isCompact_singleton
  obtain ⟨r, hr, h⟩ :=
    hK.exists_pos_isNormalDomain_ball_compactSpace_isStrictlyConvexBoundary_geodesicBallSublevel
      (I := I) hn
  exact ⟨r, hr, h p (Set.mem_singleton p)⟩

end TauCeti
