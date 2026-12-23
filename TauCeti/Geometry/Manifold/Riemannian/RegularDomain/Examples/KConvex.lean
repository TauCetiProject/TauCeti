/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.KConvex
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.CentredBall.Basic
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ProjectionSublevel

/-!
# `k`-convexity of round balls and solid cylinders

Let `E` be a real inner product space of dimension `n + 1`, `n ≥ 1`, with its flat metric.

* The ball of radius `R` has all principal curvatures `1 / R`, so for `k ≤ n` it is `β`-uniformly
  `k`-convex exactly when `β ≤ k / n` (`TauCeti.isUniformlyKConvexAt_closedBallSublevel_iff`). In
  particular it is uniformly two-convex exactly for `β ≤ 2 / n`.
* Let `K ⊆ E` be a subspace with orthogonal projection `P`, `d = dim K` and `r = dim Kᗮ`, so that
  `d + r = n + 1`. The solid cylinder `{‖P x‖² ≤ c}` has principal curvatures `1 / √c`, with
  multiplicity `d - 1`, and `0`, with multiplicity `r`. So it is `k`-convex exactly when `r < k`
  and `2 ≤ d` (`TauCeti.isKConvexAt_starProjectionSublevel_iff`), and for `k ≤ n` it is
  `β`-uniformly `k`-convex exactly when `2 ≤ d` and `β (d - 1) ≤ k - r`, where `k - r` is read as
  `0` for `k ≤ r` (`TauCeti.isUniformlyKConvexAt_starProjectionSublevel_iff`).

So the solid cylinder over a `d`-ball with one flat direction, `r = 1` and `d = n ≥ 2`, is
two-convex, uniformly so exactly for `β ≤ 1 / (n - 1)`, and not strictly convex, while with two
flat directions and `d ≥ 2` it is mean convex and not two-convex. The solid cylinder
`{x₀² + x₁² ≤ 1}` of `ℝ³` is mean convex and nowhere `1`-convex
(`TauCeti.isKConvexAt_solidCylinder_iff`).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n k : ℕ} {β : ℝ}

/-! ### Balls -/

section Ball

variable (a : E) {R : ℝ} (hR : 0 < R) (hn : finrank ℝ E = n + 1)

/-- **The uniform `k`-convexity constant of a round ball**: for `n ≥ 1` and `k ≤ n`, the ball of
radius `R` in dimension `n + 1` is `β`-uniformly `k`-convex at a boundary point exactly when
`β n ≤ k`. -/
theorem isUniformlyKConvexAt_closedBallSublevel_iff [NeZero n] (hk : k ≤ n)
    (q : letI := closedBallSublevelChartedSpace a hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - a‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace a hR hn
    haveI := isManifold_closedBallSublevel a hR hn
    letI := closedBallSublevelRiemannianBundle a hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel a hR hn
    IsUniformlyKConvexAt k β q ↔ β * n ≤ k := by
  let := closedBallSublevelChartedSpace a hR hn
  have := isManifold_closedBallSublevel a hR hn
  let := closedBallSublevelRiemannianBundle a hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel a hR hn
  exact isUniformlyKConvexAt_iff_of_boundaryWeingarten_eq_smul hk (inv_pos.2 hR)
    (boundaryWeingarten_closedBallSublevel a hR hn q)

/-- **Round balls are `k`-convex** for every `k ≠ 0`, in dimension `n + 1 ≥ 2`. -/
theorem isKConvexAt_closedBallSublevel [NeZero n] (hk : k ≠ 0)
    (q : letI := closedBallSublevelChartedSpace a hR hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x - a‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ)}) :
    letI := closedBallSublevelChartedSpace a hR hn
    haveI := isManifold_closedBallSublevel a hR hn
    letI := closedBallSublevelRiemannianBundle a hR hn
    haveI := isContMDiffRiemannianBundle_closedBallSublevel a hR hn
    IsKConvexAt k q := by
  let := closedBallSublevelChartedSpace a hR hn
  have := isManifold_closedBallSublevel a hR hn
  let := closedBallSublevelRiemannianBundle a hR hn
  have := isContMDiffRiemannianBundle_closedBallSublevel a hR hn
  refine IsStrictlyConvexAt.isKConvexAt
    (isStrictlyConvexAt_iff_forall_boundaryPrincipalCurvatures_pos.2 fun i ↦ ?_) hk
  rw [boundaryPrincipalCurvatures_closedBallSublevel a hR hn q i]
  exact inv_pos.2 hR

end Ball

/-! ### Solid cylinders -/

section Cylinder

variable (K : Submodule ℝ E) {c : ℝ} (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- The sum of the `k` smallest principal curvatures of `{‖P x‖² ≤ c}`: the first `dim Kᗮ` of them
vanish, and the others are `1 / √c`. -/
theorem prefixSum_boundaryPrincipalCurvatures_starProjectionSublevel (k : ℕ)
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    prefixSum k (fun i ↦ boundaryPrincipalCurvatures q i.rev) =
      ((min k n - finrank ℝ Kᗮ : ℕ) : ℝ) * (√c)⁻¹ := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  have hdim := K.finrank_add_finrank_orthogonal
  have hκ : (fun i ↦ boundaryPrincipalCurvatures q i.rev) =
      fun i : Fin n ↦ if finrank ℝ Kᗮ ≤ (i : ℕ) then (√c)⁻¹ else 0 := by
    funext i
    rw [boundaryPrincipalCurvatures_starProjectionSublevel K hc hn q]
    refine if_congr ?_ rfl rfl
    rw [Fin.val_rev]
    omega
  have hfilter : (Finset.range (min k n)).filter (finrank ℝ Kᗮ ≤ ·) =
      Finset.Ico (finrank ℝ Kᗮ) (min k n) := by
    ext i
    simp [and_comm]
  rw [hκ, prefixSum_eq_sum_range k fun i ↦ if finrank ℝ Kᗮ ≤ i then (√c)⁻¹ else 0,
    ← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- **`k`-convexity of solid cylinders**: `{‖P x‖² ≤ c}`, for the orthogonal projection `P` onto a
subspace `K`, is `k`-convex at a boundary point exactly when `dim Kᗮ < k` and `2 ≤ dim K`. -/
theorem isKConvexAt_starProjectionSublevel_iff
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    IsKConvexAt k q ↔ finrank ℝ Kᗮ < k ∧ 2 ≤ finrank ℝ K := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  have hdim := K.finrank_add_finrank_orthogonal
  rw [isKConvexAt_iff, prefixSum_boundaryPrincipalCurvatures_starProjectionSublevel K hc hn k q,
    mul_pos_iff_of_pos_right (inv_pos.2 (Real.sqrt_pos.2 hc)), Nat.cast_pos]
  omega

/-- **Mean convexity of solid cylinders**: `{‖P x‖² ≤ c}` is mean convex at a boundary point
exactly when `2 ≤ dim K`. For `dim K = 1` it is a slab, bounded by two hyperplanes. -/
theorem isMeanConvexAt_starProjectionSublevel_iff
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    IsMeanConvexAt q ↔ 2 ≤ finrank ℝ K := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  have hdim := K.finrank_add_finrank_orthogonal
  rw [← isKConvexAt_iff_isMeanConvexAt (le_refl n),
    isKConvexAt_starProjectionSublevel_iff K hc hn q]
  omega

/-- **The uniform `k`-convexity constant of solid cylinders**: for `k ≤ n`, `{‖P x‖² ≤ c}` is
`β`-uniformly `k`-convex at a boundary point exactly when `2 ≤ dim K` and
`β (dim K - 1) ≤ k - dim Kᗮ`, with the truncated difference on the right. -/
theorem isUniformlyKConvexAt_starProjectionSublevel_iff (hk : k ≤ n)
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    IsUniformlyKConvexAt k β q ↔
      2 ≤ finrank ℝ K ∧ β * (finrank ℝ K - 1) ≤ (k - finrank ℝ Kᗮ : ℕ) := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  have hdim := K.finrank_add_finrank_orthogonal
  have hsum : ∑ i, boundaryPrincipalCurvatures q i =
      ((n - finrank ℝ Kᗮ : ℕ) : ℝ) * (√c)⁻¹ := by
    have h := prefixSum_boundaryPrincipalCurvatures_starProjectionSublevel K hc hn n q
    rw [prefixSum_of_le le_rfl, min_self] at h
    exact (Equiv.sum_comp Fin.revPerm (boundaryPrincipalCurvatures q)).symm.trans h
  rw [isUniformlyKConvexAt_iff, isMeanConvexAt_starProjectionSublevel_iff K hc hn q,
    mul_boundaryMeanCurvature, hsum,
    prefixSum_boundaryPrincipalCurvatures_starProjectionSublevel K hc hn k q, min_eq_left hk,
    ← mul_assoc, mul_le_mul_iff_left₀ (inv_pos.2 (Real.sqrt_pos.2 hc))]
  refine and_congr_right fun hd ↦ ?_
  rw [show n - finrank ℝ Kᗮ = finrank ℝ K - 1 by omega, Nat.cast_pred (by omega)]

/-- The solid cylinder `{x₀² + x₁² ≤ 1}` of `ℝ³` is `k`-convex exactly for `k ≥ 2`: it is mean
convex, and it is not strictly convex because of its flat direction. -/
theorem isKConvexAt_solidCylinder_iff
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    IsKConvexAt k q ↔ 2 ≤ k := by
  have h := isKConvexAt_starProjectionSublevel_iff (k := k) cylinderPlane one_pos
    finrank_euclideanSpace_fin q
  rw [finrank_orthogonal_cylinderPlane, finrank_cylinderPlane] at h
  exact h.trans (by omega)

end Cylinder

end TauCeti
