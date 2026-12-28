/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.AffineInvariantDistance
public import TauCeti.Topology.MetricSpace.CATZero
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.AffineInvariantDistance.NonpositiveCurvature
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The positive definite cone is a complete CAT(0) space

The positive definite `n × n` matrices over `𝕜 = ℝ` or `ℂ`, with the affine-invariant distance
`δ(A, B) = ‖log (A^(-1/2) B A^(-1/2))‖_F` (`Matrix.riemDist`), form a metric space
`Matrix.PosDefCone n 𝕜`. This file proves that it is proper, hence complete, and CAT(0): it is a
Hadamard space. The general theory of such spaces (nearest points on convex sets, circumcentres and
fixed points of bounded groups of isometries, barycenters, flat strips) then applies to it.

The cone is a type of its own and not the subtype `{A : Matrix n n 𝕜 // A.PosDef}`, because that
subtype already has the uniform structure of the entries, for which it is not complete when `n` is
nonempty: the matrices `k⁻¹ • 1` converge entrywise to `0`. The two *topologies* agree
(`Matrix.PosDefCone.isEmbedding_toMatrix`). `Matrix.exists_metricSpace_posDef` states the result
for the subtype.

## Main definitions

* `Matrix.PosDefCone n 𝕜`: the positive definite matrices, with the metric `Matrix.riemDist`.
* `Matrix.PosDefCone.wgm t A B`: the weighted geometric mean `A #ₜ B` as a point of the cone.

## Main results

* `Matrix.PosDef.continuousOn_riemDist`: `B ↦ δ(A, B)` is continuous on the positive definite
  matrices.
* `Matrix.PosDefCone.isEmbedding_toMatrix`: the metric topology of the cone is the topology of the
  entries.
* `Matrix.PosDefCone.isGeodesicSegment_wgm`: `t ↦ A #ₜ B` is a geodesic segment from `A` to `B`.
* The instances `ProperSpace (Matrix.PosDefCone n 𝕜)`, which gives completeness, and
  `TauCeti.IsCATZeroSpace (Matrix.PosDefCone n 𝕜)`.
* `Matrix.exists_metricSpace_posDef`: the set of positive definite matrices carries a metric space
  structure with distance `Matrix.riemDist` that is complete and CAT(0).

## Proof outline

The exponential metric increasing property `‖log A - log B‖_F ≤ δ(A, B)` says that the logarithm is
`1`-Lipschitz from the cone to the Hermitian matrices, so the entries of `A = exp (log A)` depend
continuously on `A`; conversely `δ(A, ·)` is continuous in the entries. Since `δ(1, A) = ‖log A‖_F`,
the closed ball of radius `r` about `1` is the image under `exp` of the Hermitian matrices of norm
at most `r`, which is compact. The CN inequality at a midpoint is the semiparallelogram law
`Matrix.PosDef.riemDist_wgm_sq_le` at `t = 1 / 2`, because the midpoint of `A` and `B` is
`A #_(1/2) B` (`Matrix.eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul`).

## References

* R. Bhatia, *Positive Definite Matrices*, Princeton University Press (2007), Section 6.1.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften 319, Springer (1999), Chapter II.10, Theorem 10.39.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜]

variable (n 𝕜) in
/-- The **positive definite cone**: the positive definite matrices indexed by `n` over `𝕜 = ℝ` or
`ℂ`, with the affine-invariant distance `Matrix.riemDist`. It is a structure and not a subtype of
the matrices so that it does not inherit the uniform structure of the entries, which differs from
that of the affine-invariant distance. -/
@[ext]
structure PosDefCone where
  /-- The underlying matrix of a point of the cone. -/
  toMatrix : Matrix n n 𝕜
  /-- The underlying matrix is positive definite. -/
  posDef : toMatrix.PosDef

instance : Nonempty (PosDefCone n 𝕜) := by
  classical exact ⟨⟨1, PosDef.one⟩⟩

variable [Fintype n] [DecidableEq n]

/-- For a positive definite `A`, the affine-invariant distance `B ↦ δ(A, B)` is continuous on the
positive definite matrices. -/
theorem PosDef.continuousOn_riemDist {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ContinuousOn (riemDist A) {B | B.PosDef} := by
  -- Smoothness of the logarithm is stated for the operator norm, which has the same topology.
  have hlog : ContinuousOn (cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜) {P | P.PosDef} := by
    open scoped Matrix.Norms.L2Operator in
    exact (contDiffOn_cfc_log (k := 0)).continuousOn
  have hconj : Continuous fun B : Matrix n n 𝕜 ↦ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
    fun_prop
  have hmaps : MapsTo (fun B ↦ (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) {B | B.PosDef}
      {P : Matrix n n 𝕜 | P.PosDef} :=
    fun _ hB ↦ hA.posDef_inv_sqrt_mul_mul_inv_sqrt hB
  exact (hlog.comp hconj.continuousOn hmaps).norm.congr fun B _ ↦ riemDist_def A B

namespace PosDefCone

/-- The affine-invariant distance makes the positive definite cone a metric space. -/
instance : MetricSpace (PosDefCone n 𝕜) where
  dist A B := riemDist A.toMatrix B.toMatrix
  dist_self A := riemDist_self A.posDef
  dist_comm A B := riemDist_comm A.posDef B.posDef
  dist_triangle A B C := riemDist_triangle B.posDef C.posDef
  eq_of_dist_eq_zero h := PosDefCone.ext ((riemDist_eq_zero_iff (posDef _) (posDef _)).1 h)

theorem dist_def (A B : PosDefCone n 𝕜) : dist A B = riemDist A.toMatrix B.toMatrix := (rfl)

/-! ### The topology of the cone -/

/-- The logarithm is `1`-Lipschitz from the positive definite cone to the matrices with the
Frobenius norm: the exponential metric increasing property. -/
theorem lipschitzWith_cfc_log :
    LipschitzWith 1 fun A : PosDefCone n 𝕜 ↦ cfc Real.log A.toMatrix :=
  .of_dist_le_mul fun A B ↦ by
    simpa [dist_eq_norm, dist_def] using
      frobenius_norm_cfc_log_sub_cfc_log_le_riemDist A.posDef B.posDef

/-- The topology of the affine-invariant distance on the positive definite cone is the topology of
the entries. -/
theorem isEmbedding_toMatrix : IsEmbedding (toMatrix : PosDefCone n 𝕜 → Matrix n n 𝕜) where
  injective _ _ := PosDefCone.ext
  toIsInducing := by
    refine isInducing_iff_nhds.2 fun A ↦ le_antisymm ?_ fun s hs ↦ ?_
    · -- `B = exp (log B)` depends continuously on `B`.
      refine map_le_iff_le_comap.1 ?_
      have h : (toMatrix : PosDefCone n 𝕜 → Matrix n n 𝕜) = fun B ↦ exp (cfc Real.log B.toMatrix) :=
        funext fun B ↦ B.posDef.exp_cfc_log.symm
      have hc : Continuous (toMatrix : PosDefCone n 𝕜 → Matrix n n 𝕜) := by
        rw [h]
        exact exp_continuous.comp lipschitzWith_cfc_log.continuous
      exact hc.tendsto A
    · -- `δ(A, B) → δ(A, A) = 0` as the entries of `B` tend to those of `A`.
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
      have h := (A.posDef.continuousOn_riemDist A.toMatrix A.posDef).eventually
        (gt_mem_nhds (by rwa [riemDist_self A.posDef]))
      refine mem_comap.2 ⟨_, eventually_nhdsWithin_iff.1 h, fun B hB ↦ hball ?_⟩
      rw [Metric.mem_ball, dist_comm, dist_def]
      exact hB B.posDef

/-- The positive definite cone is a proper space: closed balls of the affine-invariant distance are
compact. In particular the cone is complete. -/
instance : ProperSpace (PosDefCone n 𝕜) := by
  refine .of_seq_closedBall (x := ⟨1, PosDef.one⟩) (l := atTop) (r := id) tendsto_id
    (.of_forall fun r ↦ ?_)
  -- The ball of radius `r` about `1` is the image under `exp` of the Hermitian matrices of
  -- Frobenius norm at most `r`.
  have : ProperSpace (Matrix n n 𝕜) := FiniteDimensional.proper 𝕜 _
  have hK : IsCompact (exp '' (Metric.closedBall 0 r ∩ {H : Matrix n n 𝕜 | H.IsHermitian})) :=
    ((isCompact_closedBall _ _).inter_right isClosed_setOfPred_isHermitian).image exp_continuous
  rw [isEmbedding_toMatrix.isCompact_iff]
  refine (congrArg IsCompact (Set.ext fun B ↦ ?_)).mpr hK
  simp only [mem_image, Metric.mem_closedBall, dist_comm _ (⟨1, PosDef.one⟩ : PosDefCone n 𝕜),
    dist_def, riemDist_one_left, id_eq, mem_inter_iff, dist_zero_right, mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨cfc Real.log A.toMatrix, ⟨hA, isHermitian_iff_isSelfAdjoint.2 IsSelfAdjoint.cfc⟩,
      A.posDef.exp_cfc_log⟩
  · rintro ⟨H, ⟨hr, hH⟩, rfl⟩
    exact ⟨⟨exp H, hH.posDef_exp⟩, by rwa [hH.cfc_log_exp], rfl⟩

/-! ### Geodesics and nonpositive curvature -/

/-- The weighted geometric mean `A #ₜ B` of two points of the positive definite cone. As `t` runs
through `[0, 1]` it traces the geodesic segment from `A` to `B`. -/
def wgm (t : ℝ) (A B : PosDefCone n 𝕜) : PosDefCone n 𝕜 where
  toMatrix := TauCeti.wgm t A.toMatrix B.toMatrix
  posDef := isStrictlyPositive_iff_posDef.1 <|
    TauCeti.isStrictlyPositive_wgm t A.posDef.isStrictlyPositive B.posDef.isStrictlyPositive

@[simp]
theorem toMatrix_wgm (t : ℝ) (A B : PosDefCone n 𝕜) :
    (wgm t A B).toMatrix = TauCeti.wgm t A.toMatrix B.toMatrix := (rfl)

/-- The weighted geometric means `t ↦ A #ₜ B` form a geodesic segment from `A` to `B`. -/
theorem isGeodesicSegment_wgm (A B : PosDefCone n 𝕜) :
    TauCeti.IsGeodesicSegment (fun t ↦ wgm t A B) A B where
  source := PosDefCone.ext <| by
    rw [toMatrix_wgm, TauCeti.wgm_zero A.posDef.posSemidef.nonneg B.posDef.isHermitian]
  target := PosDefCone.ext <| by
    rw [toMatrix_wgm, TauCeti.wgm_one A.posDef.isStrictlyPositive B.posDef.isHermitian]
  dist_eq s _ t _ := by simp only [dist_def, toMatrix_wgm, riemDist_wgm_wgm A.posDef B.posDef]

/-- **The positive definite cone is CAT(0)** for the affine-invariant distance. -/
instance : TauCeti.IsCATZeroSpace (PosDefCone n 𝕜) where
  exists_isGeodesicSegment A B := ⟨_, isGeodesicSegment_wgm A B⟩
  dist_sq_le_of_dist_eq_half {A B M} hA hB C := by
    simp only [dist_def] at hA hB ⊢
    -- The midpoint of `A` and `B` is `A #_(1/2) B`.
    rw [eq_wgm_of_riemDist_eq_mul_of_riemDist_eq_mul A.posDef B.posDef M.posDef
      (t := 1 / 2) (by linarith) (by linarith)]
    have h := A.posDef.riemDist_wgm_sq_le B.posDef C.posDef (t := 1 / 2) (by norm_num)
    linarith

end PosDefCone

variable (n 𝕜) in
/-- **The positive definite matrices form a complete CAT(0) space**: the set of positive definite
matrices carries a metric space structure whose distance is the affine-invariant distance
`Matrix.riemDist`, and with it the set is complete and CAT(0). Completeness refers to the uniform
structure of this metric and not to that of the entries, for which the set is not complete when `n`
is nonempty. -/
theorem exists_metricSpace_posDef :
    ∃ m : MetricSpace {A : Matrix n n 𝕜 // A.PosDef},
      (∀ A B : {A : Matrix n n 𝕜 // A.PosDef}, m.dist A B = riemDist A.val B.val) ∧
        @CompleteSpace _ m.toUniformSpace ∧
          @TauCeti.IsCATZeroSpace _ m.toPseudoMetricSpace := by
  -- Transport the structure along a bijection from a type `X` that has no other topology.
  have key {X : Type _} (e : X ≃ PosDefCone n 𝕜) : ∃ m : MetricSpace X,
      (∀ x y, m.dist x y = dist (e x) (e y)) ∧ CompleteSpace X ∧ TauCeti.IsCATZeroSpace X := by
    let m : MetricSpace X := .induced e e.injective inferInstance
    let i : X ≃ᵢ PosDefCone n 𝕜 := ⟨e, fun _ _ ↦ rfl⟩
    have := TauCeti.IsGeodesicSpace.of_isometryEquiv i.symm
    exact ⟨m, fun _ _ ↦ rfl, i.completeSpace, .of_isometry i.isometry⟩
  let e : {A : Matrix n n 𝕜 // A.PosDef} ≃ PosDefCone n 𝕜 :=
    ⟨fun A ↦ ⟨A.val, A.property⟩, fun A ↦ ⟨A.toMatrix, A.posDef⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact key e

end Matrix
