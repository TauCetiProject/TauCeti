/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.RegularValue.NormSq
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.ConcaveLevelSet
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Sublevel
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction
import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.DistanceLevelSet

/-!
# The punctured ball: a non-compact regular domain

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, and let
`U = E ∖ {0}` (`TauCeti.puncturedSpace E`) be the open submanifold with the restricted metric.
For `c > 0` the squared norm `x(z) = ‖z‖²` on `U` has `c` as a regular value
(`TauCeti.isRegularValue_norm_sq_puncturedSpace`), so `{x ≤ c}` is a regular domain of `U`
with defining function `c - x`. As a subset of `E` it is the punctured closed ball
`closedBall 0 √c ∖ {0}` (`TauCeti.image_subtypeVal_puncturedBallSublevel`), and for `E ≠ 0` it
is not compact (`TauCeti.not_isCompact_puncturedBallSublevel`,
`TauCeti.noncompactSpace_puncturedBallSublevel`): `0` is a limit point of it outside `U`. The
level sets of `x` are strictly concave from the superlevel sets on `U`, so the boundary of the
punctured ball, with the metric pulled back from `U`, is strictly convex at every point
(`TauCeti.isStrictlyConvexAt_puncturedBallSublevel`).

This is the punctured-ball Check of Section 3.2 of the RiemannianManifoldsWithConvexBoundary
roadmap: a regular domain need not be compact.
-/

public section

open Bundle Module Set TopologicalSpace
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} {c : ℝ}

/-- The squared norm on the punctured space `E ∖ {0}` is smooth. -/
theorem contMDiff_norm_sq_puncturedSpace :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z : puncturedSpace E ↦ ‖(z : E)‖ ^ (2 : ℕ)) :=
  (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_subtypeVal

/-- Every nonzero value of the squared norm on the punctured space `E ∖ {0}` is a regular
value. -/
theorem isRegularValue_norm_sq_puncturedSpace (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun z : puncturedSpace E ↦ ‖(z : E)‖ ^ (2 : ℕ)) c :=
  (isRegularValue_norm_sq hc).restrict (puncturedSpace E)

omit [InnerProductSpace ℝ E] in
/-- **The punctured ball is the punctured closed ball.** As a subset of `E`, the sublevel set
`{‖z‖² ≤ c}` of the punctured space is `closedBall 0 √c ∖ {0}`. -/
theorem image_subtypeVal_puncturedBallSublevel (hc : 0 ≤ c) :
    (Subtype.val : puncturedSpace E → E) '' {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} =
      Metric.closedBall 0 √c \ {0} := by
  ext x
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_puncturedSpace, exists_and_right,
    exists_eq_right, mem_sdiff, Metric.mem_closedBall, dist_zero_right, mem_singleton_iff]
  rw [Real.le_sqrt (norm_nonneg x) hc]
  tauto

/-- `0` lies in the closure of the punctured closed ball `closedBall 0 √c ∖ {0}` for `c > 0` and
`E ≠ 0`. -/
theorem zero_mem_closure_closedBall_sqrt_diff_zero [Nontrivial E] (hc : 0 < c) :
    (0 : E) ∈ closure (Metric.closedBall 0 √c \ {0}) := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (ε / 2) √c
  have ht : 0 < t := lt_min (half_pos hε) (Real.sqrt_pos.2 hc)
  refine ⟨t • v, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
    exact min_le_right _ _
  · rw [mem_singleton_iff, smul_eq_zero, not_or]
    exact ⟨ht.ne', fun h ↦ by simp [h] at hv⟩
  · rw [dist_zero_left, norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- **The punctured ball is not compact.** For `c > 0` and `E ≠ 0`, the sublevel set
`{‖z‖² ≤ c}` of the punctured space is not compact: its image in `E` would be closed, but `0` is
in its closure. -/
theorem not_isCompact_puncturedBallSublevel [Nontrivial E] (hc : 0 < c) :
    ¬ IsCompact {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} := by
  intro hK
  have hcl := (hK.image continuous_subtypeVal).isClosed
  rw [image_subtypeVal_puncturedBallSublevel hc.le] at hcl
  have h0 := hcl.closure_subset (zero_mem_closure_closedBall_sqrt_diff_zero hc)
  exact h0.2 rfl

/-- **The punctured ball is a non-compact manifold.** For `c > 0` and `E ≠ 0`, the regular
domain `{‖z‖² ≤ c}` of the punctured space is a non-compact space. -/
theorem noncompactSpace_puncturedBallSublevel [Nontrivial E] (hc : 0 < c) :
    NoncompactSpace {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} :=
  ⟨fun h ↦ not_isCompact_puncturedBallSublevel hc
    (isCompact_iff_isCompact_univ.2 h)⟩

variable [FiniteDimensional ℝ E] (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the punctured ball `{z ∈ E ∖ {0} | ‖z‖² ≤ c}`:
`TauCeti.scalarRegularSublevelChartedSpace` for the squared norm on the punctured space at its
regular value `c`. -/
abbrev puncturedBallSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1))
      {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} :=
  scalarRegularSublevelChartedSpace
    ((contMDiff_norm_sq_puncturedSpace (E := E)).of_le ENat.LEInfty.out)
    (isRegularValue_norm_sq_puncturedSpace hc.ne') hn

/-- The punctured ball is a smooth manifold with boundary. -/
theorem isManifold_puncturedBallSublevel :
    letI := puncturedBallSublevelChartedSpace hc hn
    IsManifold (𝓡∂ (n + 1)) ∞ {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} :=
  isManifold_scalarRegularSublevel (isRegularValue_norm_sq_puncturedSpace hc.ne') hn
    ENat.LEInfty.out contMDiff_norm_sq_puncturedSpace

/-- The flat metric of `E`, restricted to `E ∖ {0}`, pulled back to the punctured ball along
its inclusion: `TauCeti.scalarRegularSublevelMetric` for the squared norm at `c`. -/
abbrev puncturedBallSublevelRiemannianBundle :
    letI := puncturedBallSublevelChartedSpace hc hn
    RiemannianBundle (fun z : {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} ↦
      TangentSpace (𝓡∂ (n + 1)) z) :=
  letI := puncturedBallSublevelChartedSpace hc hn
  haveI := isManifold_puncturedBallSublevel hc hn
  ⟨(scalarRegularSublevelMetric contMDiff_norm_sq_puncturedSpace
    (isRegularValue_norm_sq_puncturedSpace hc.ne') hn).toRiemannianMetric⟩

/-- The metric `TauCeti.puncturedBallSublevelRiemannianBundle` of the punctured ball is
smooth. -/
theorem isContMDiffRiemannianBundle_puncturedBallSublevel :
    letI := puncturedBallSublevelChartedSpace hc hn
    haveI := isManifold_puncturedBallSublevel hc hn
    letI := puncturedBallSublevelRiemannianBundle hc hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun z : {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} ↦
        TangentSpace (𝓡∂ (n + 1)) z) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel contMDiff_norm_sq_puncturedSpace
    (isRegularValue_norm_sq_puncturedSpace hc.ne') hn

/-- **The punctured ball has strictly convex boundary.** For `c > 0`, the regular domain
`{‖z‖² ≤ c}` of the punctured space `E ∖ {0}`, with its half-space atlas and the metric pulled
back from the flat metric, has strictly convex boundary at every point: the level set of `‖·‖²`
through every nonzero point is strictly concave from the superlevel sets. -/
theorem isStrictlyConvexAt_puncturedBallSublevel
    (q : letI := puncturedBallSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c}) :
    letI := puncturedBallSublevelChartedSpace hc hn
    haveI := isManifold_puncturedBallSublevel hc hn
    letI := puncturedBallSublevelRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_puncturedBallSublevel hc hn
    IsStrictlyConvexAt q := by
  have hf := contMDiff_norm_sq_puncturedSpace (E := E)
  have hreg := isRegularValue_norm_sq_puncturedSpace (E := E) hc.ne'
  let := puncturedBallSublevelChartedSpace hc hn
  have := isManifold_puncturedBallSublevel hc hn
  let := puncturedBallSublevelRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_puncturedBallSublevel hc hn
  have hj : IsLocalRiemannianIsometry (𝓡∂ (n + 1)) 𝓘(ℝ, E)
      (fun z : {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c} ↦ ((z : puncturedSpace E) : E)) :=
    (IsLocalRiemannianIsometry.subtype_val (puncturedSpace E)).comp
      (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn)
  have hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y : E ↦ c - ‖y‖ ^ (2 : ℕ))
      (((q : {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c}) : puncturedSpace E) : E) :=
    contMDiffAt_const.sub (contDiff_norm_sq ℝ).contMDiff.contMDiffAt
  rw [IsBoundaryDefiningFunctionOn.isStrictlyConvexAt_iff_isStrictlyConcaveLevelSetAt
    (ρ := fun y : E ↦ c - ‖y‖ ^ (2 : ℕ))
    (isBoundaryDefiningFunctionOn_scalarRegularSublevel hf hreg hn) hj (mem_univ _) hρ]
  have hfun : (fun y : E ↦ -(c - ‖y‖ ^ (2 : ℕ))) = fun y : E ↦ ‖y‖ ^ 2 - c :=
    funext fun y ↦ by ring
  rw [hfun, isStrictlyConcaveLevelSetAt_sub_const_iff, isStrictlyConcaveLevelSetAt_norm_sq_iff]
  exact mem_puncturedSpace.1 ((q : {z : puncturedSpace E | ‖(z : E)‖ ^ (2 : ℕ) ≤ c}) :
    puncturedSpace E).property

end TauCeti
