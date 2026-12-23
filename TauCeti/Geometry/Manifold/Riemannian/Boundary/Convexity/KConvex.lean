/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Conformal.PrincipalCurvatures
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.PrincipalCurvatures
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Weingarten.Isometry
import TauCeti.Algebra.Order.BigOperators.Sum.MonotonePrefixSum
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# `k`-convexity and mean convexity of the boundary

Let `M` be a Riemannian manifold with boundary modelled on the half-space `𝓡∂ (n + 1)`, `q ∈ ∂M`,
and let `λ₁ ≤ ⋯ ≤ λₙ` be the principal curvatures of the boundary at `q`, that is
`TauCeti.boundaryPrincipalCurvatures` read backwards, with the sign for which the unit sphere
bounding the closed unit ball has all principal curvatures `1`. The boundary is, at `q`,

* *`k`-convex* (`TauCeti.IsKConvexAt`) if `λ₁ + ⋯ + λₖ > 0`;
* *mean convex* (`TauCeti.IsMeanConvexAt`) if its mean curvature is positive;
* *`β`-uniformly `k`-convex* (`TauCeti.IsUniformlyKConvexAt`) if it is mean convex and
  `λ₁ + ⋯ + λₖ ≥ β (λ₁ + ⋯ + λₙ)`. The right-hand side is `β` times the unaveraged mean curvature
  `n H`, for the averaged `H = TauCeti.boundaryMeanCurvature`; in terms of `H`, `β` becomes `n β`.

`M` has one of these properties when its boundary has it at every point
(`TauCeti.IsKConvexBoundary`, `TauCeti.IsMeanConvexBoundary`,
`TauCeti.IsUniformlyKConvexBoundary`). For `k = 2` these are the two-convex and uniformly
two-convex domains of mean curvature flow. `k`-convexity interpolates between strict convexity
(`k = 1`, `TauCeti.isKConvexAt_one_iff`) and mean convexity (`k = n`,
`TauCeti.isKConvexAt_iff_isMeanConvexAt`). In dimension one (`n = 0`) there are no principal
curvatures, and none of the properties holds at any point, while strict convexity is vacuous.

The analogous notions for a hypersurface immersed in a Riemannian manifold, in the direction of a
chosen normal, are `TauCeti.IsImmersionKConvexAt`, `TauCeti.IsImmersionMeanConvexAt` and
`TauCeti.IsImmersionUniformlyKConvexAt`.

## Main results

* `TauCeti.isLeast_sum_boundarySecondFundamentalForm`,
  `TauCeti.isKConvexAt_iff_forall_orthonormal`: the sum of the `k` smallest principal curvatures
  is the least partial trace of `II_q` over `k` orthonormal vectors, so the boundary is `k`-convex
  at `q` exactly when these partial traces are all positive.
* `TauCeti.IsKConvexAt.mono`: `k`-convexity implies `l`-convexity for `k ≤ l`.
* `TauCeti.IsStrictlyConvexAt.isKConvexAt`, `TauCeti.IsKConvexAt.isMeanConvexAt`: strict
  convexity implies `k`-convexity for `k ≥ 1`, which implies mean convexity.
* `TauCeti.IsUniformlyKConvexAt.mono`, `TauCeti.IsUniformlyKConvexAt.anti`: uniform
  `k`-convexity for `β > 0` passes to larger `k`, and to smaller `β`.
* `TauCeti.IsUniformlyKConvexAt.mul_le`: `β n ≤ k` for `k ≤ n`, with equality attained at umbilic
  points (`TauCeti.isUniformlyKConvexAt_iff_of_boundaryWeingarten_eq_smul`).
* `TauCeti.RiemannianIsometry.isKConvexAt_iff` and its variants: invariance under isometries.
* `Bundle.ContMDiffRiemannianMetric.isKConvexAt_rescale_const_iff`,
  `Bundle.ContMDiffRiemannianMetric.isUniformlyKConvexAt_rescale_const_iff`: invariance under
  rescaling the metric by a constant, that is, under dilations.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (principal curvatures and mean curvature).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

variable {n : ℕ} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {k l : ℕ} {β β' : ℝ} {q : (𝓡∂ (n + 1)).boundary M}

/-! ### Definitions -/

/-- The boundary is **`k`-convex at** `q ∈ ∂M` if the sum of its `k` smallest principal curvatures
at `q` is positive. For `k = 0` this never holds, and for `k ≥ n` it is mean convexity
(`TauCeti.isKConvexAt_iff_isMeanConvexAt`). -/
def IsKConvexAt (k : ℕ) (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  0 < prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev

/-- The boundary is **mean convex at** `q ∈ ∂M` if its mean curvature at `q` is positive. -/
def IsMeanConvexAt (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  0 < boundaryMeanCurvature q

/-- The boundary is **`β`-uniformly `k`-convex at** `q ∈ ∂M` if it is mean convex there and the sum
of its `k` smallest principal curvatures is at least `β` times the sum `n H(q)` of all of them. It
is meant for `β > 0`, when it implies `k`-convexity
(`TauCeti.IsUniformlyKConvexAt.isKConvexAt`). -/
def IsUniformlyKConvexAt (k : ℕ) (β : ℝ) (q : (𝓡∂ (n + 1)).boundary M) : Prop :=
  IsMeanConvexAt q ∧
    β * (n * boundaryMeanCurvature q) ≤ prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev

variable (n M) in
/-- The boundary of `M` is **`k`-convex** if it is `k`-convex at every point. -/
def IsKConvexBoundary (k : ℕ) : Prop :=
  ∀ q : (𝓡∂ (n + 1)).boundary M, IsKConvexAt k q

variable (n M) in
/-- The boundary of `M` is **mean convex** if its mean curvature is positive at every point. -/
def IsMeanConvexBoundary : Prop :=
  ∀ q : (𝓡∂ (n + 1)).boundary M, IsMeanConvexAt q

variable (n M) in
/-- The boundary of `M` is **`β`-uniformly `k`-convex** if it is so at every point, with one
constant `β`. -/
def IsUniformlyKConvexBoundary (k : ℕ) (β : ℝ) : Prop :=
  ∀ q : (𝓡∂ (n + 1)).boundary M, IsUniformlyKConvexAt k β q

/-- `k`-convexity at `q`: the prefix sum of length `k` of the increasing list of principal
curvatures is positive. -/
theorem isKConvexAt_iff :
    IsKConvexAt k q ↔ 0 < prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev :=
  Iff.rfl

/-- `k`-convexity at `q`, for `k ≤ n`: the last `k` entries of the decreasing list of principal
curvatures have a positive sum. -/
theorem isKConvexAt_iff_sum_pos (hk : k ≤ n) :
    IsKConvexAt k q ↔ 0 < ∑ i : Fin n with n - k ≤ i.val, boundaryPrincipalCurvatures q i := by
  rw [isKConvexAt_iff, prefixSum_comp_rev hk]

/-- Mean convexity at `q` is positivity of the mean curvature. -/
theorem isMeanConvexAt_iff : IsMeanConvexAt q ↔ 0 < boundaryMeanCurvature q :=
  Iff.rfl

/-- Mean convexity at `q` is positivity of the sum of the principal curvatures. -/
theorem isMeanConvexAt_iff_sum_pos :
    IsMeanConvexAt q ↔ 0 < ∑ i, boundaryPrincipalCurvatures q i := by
  rw [isMeanConvexAt_iff, boundaryMeanCurvature_eq_sum_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_pos_iff_of_pos_right (Nat.cast_pos.2 hn)]

/-- Uniform `k`-convexity at `q` in terms of the mean curvature `H(q)`: it is mean convexity
together with the bound `λ₁ + ⋯ + λₖ ≥ β n H(q)`. -/
theorem isUniformlyKConvexAt_iff :
    IsUniformlyKConvexAt k β q ↔ IsMeanConvexAt q ∧ β * (n * boundaryMeanCurvature q) ≤
      prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev :=
  Iff.rfl

/-- Uniform `k`-convexity at `q` in terms of the principal curvatures: their sum is positive, and
the sum of the `k` smallest is at least `β` times it. -/
theorem isUniformlyKConvexAt_iff_sum :
    IsUniformlyKConvexAt k β q ↔ 0 < ∑ i, boundaryPrincipalCurvatures q i ∧
      β * ∑ i, boundaryPrincipalCurvatures q i ≤
        prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev := by
  rw [isUniformlyKConvexAt_iff, isMeanConvexAt_iff_sum_pos, mul_boundaryMeanCurvature]

/-- `k`-convexity of the boundary: `k`-convexity at every point of `∂M`. -/
theorem isKConvexBoundary_iff :
    IsKConvexBoundary n M k ↔ ∀ q : (𝓡∂ (n + 1)).boundary M, IsKConvexAt k q :=
  Iff.rfl

/-- Mean convexity of the boundary: mean convexity at every point of `∂M`. -/
theorem isMeanConvexBoundary_iff :
    IsMeanConvexBoundary n M ↔ ∀ q : (𝓡∂ (n + 1)).boundary M, IsMeanConvexAt q :=
  Iff.rfl

/-- Uniform `k`-convexity of the boundary: uniform `k`-convexity at every point of `∂M`, with one
constant. -/
theorem isUniformlyKConvexBoundary_iff :
    IsUniformlyKConvexBoundary n M k β ↔
      ∀ q : (𝓡∂ (n + 1)).boundary M, IsUniformlyKConvexAt k β q :=
  Iff.rfl

/-! ### Partial traces of the second fundamental form -/

/-- **Ky Fan's minimum principle for the second fundamental form of the boundary**: for `k ≤ n`,
the sum of the `k` smallest principal curvatures at `q` is the least value of `∑ᵢ II_q(eᵢ, eᵢ)`
over families `e₁, …, eₖ` in `T_q∂M` orthonormal for the induced metric. -/
theorem isLeast_sum_boundarySecondFundamentalForm (hk : k ≤ n) (q : (𝓡∂ (n + 1)).boundary M) :
    IsLeast {s | ∃ e : Fin k → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
        (∀ i j, boundaryInducedForm q (e i) (e j) = if i = j then 1 else 0) ∧
          ∑ i, boundarySecondFundamentalForm q (e i) (e i) = s}
      (prefixSum k fun i ↦ boundaryPrincipalCurvatures q i.rev) := by
  have h := (isSymmetric_boundaryWeingartenTangent q).isLeast_sum_re_inner_apply_self
    (finrank_boundaryTangentSpace q) hk
  rw [← boundaryPrincipalCurvatures_def, ← prefixSum_def] at h
  -- Read families in `T_q∂M ⊆ T_qM` as families in `T_q∂M`.
  convert h using 1
  ext s
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine ((Equiv.refl (Fin k)).arrowCongr (boundaryTangentEquiv q).toEquiv).exists_congr fun e ↦ ?_
  simp [orthonormal_iff_ite, ← boundaryInducedForm_apply]

/-- **`k`-convexity through partial traces**: for `k ≤ n`, the boundary is `k`-convex at `q`
exactly when `∑ᵢ II_q(eᵢ, eᵢ) > 0` for every family `e₁, …, eₖ` in `T_q∂M` orthonormal for the
induced metric. -/
theorem isKConvexAt_iff_forall_orthonormal (hk : k ≤ n) :
    IsKConvexAt k q ↔ ∀ e : Fin k → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
      (∀ i j, boundaryInducedForm q (e i) (e j) = if i = j then 1 else 0) →
        0 < ∑ i, boundarySecondFundamentalForm q (e i) (e i) := by
  obtain ⟨⟨e, he, hsum⟩, hle⟩ := isLeast_sum_boundarySecondFundamentalForm hk q
  exact ⟨fun h e he ↦ lt_of_lt_of_le h (hle ⟨e, he, rfl⟩), fun h ↦ (h e he).trans_eq hsum⟩

/-! ### Dependence on `k` and `β` -/

/-- The principal curvatures, read backwards, increase. -/
private theorem monotone_boundaryPrincipalCurvatures_rev (q : (𝓡∂ (n + 1)).boundary M) :
    Monotone fun i : Fin n ↦ boundaryPrincipalCurvatures q i.rev :=
  fun _ _ hij ↦ boundaryPrincipalCurvatures_antitone q (Fin.rev_le_rev.2 hij)

/-- The sum of the principal curvatures, as a prefix sum of the reversed list. -/
private theorem prefixSum_boundaryPrincipalCurvatures_rev_of_le (hk : n ≤ k)
    (q : (𝓡∂ (n + 1)).boundary M) :
    prefixSum k (fun i ↦ boundaryPrincipalCurvatures q i.rev) =
      ∑ i, boundaryPrincipalCurvatures q i := by
  rw [prefixSum_of_le hk]
  exact Equiv.sum_comp Fin.revPerm (boundaryPrincipalCurvatures q)

/-- **`k`-convexity implies `l`-convexity for `k ≤ l`.** -/
theorem IsKConvexAt.mono (h : IsKConvexAt k q) (hkl : k ≤ l) : IsKConvexAt l q :=
  (monotone_boundaryPrincipalCurvatures_rev q).prefixSum_pos_of_le h hkl

/-- The boundary is nowhere `0`-convex: the empty sum is not positive. -/
@[simp]
theorem not_isKConvexAt_zero : ¬ IsKConvexAt 0 q := by
  simp [isKConvexAt_iff]

/-- **`n`-convexity is mean convexity**, and so is `k`-convexity for `k ≥ n`. -/
theorem isKConvexAt_iff_isMeanConvexAt (hk : n ≤ k) : IsKConvexAt k q ↔ IsMeanConvexAt q := by
  rw [isKConvexAt_iff, prefixSum_boundaryPrincipalCurvatures_rev_of_le hk,
    isMeanConvexAt_iff_sum_pos]

/-- **A `k`-convex boundary is mean convex**, for every `k`. -/
theorem IsKConvexAt.isMeanConvexAt (h : IsKConvexAt k q) : IsMeanConvexAt q :=
  (isKConvexAt_iff_isMeanConvexAt (le_max_right k n)).1 (h.mono (le_max_left k n))

/-- **`1`-convexity is strict convexity**, for `n ≥ 1`. For `n = 0` strict convexity is vacuous
(`TauCeti.isStrictlyConvexAt_of_eq_zero`) and `1`-convexity fails. -/
theorem isKConvexAt_one_iff [NeZero n] : IsKConvexAt 1 q ↔ IsStrictlyConvexAt q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [isKConvexAt_iff, prefixSum_one, Fin.rev_zero,
    isStrictlyConvexAt_iff_forall_boundaryPrincipalCurvatures_pos]
  exact ⟨fun h i ↦ h.trans_le (boundaryPrincipalCurvatures_antitone q (Fin.le_last i)),
    fun h ↦ h _⟩

/-- **A strictly convex boundary is `k`-convex** for every `k ≠ 0`, for `n ≥ 1`. -/
theorem IsStrictlyConvexAt.isKConvexAt [NeZero n] (h : IsStrictlyConvexAt q) (hk : k ≠ 0) :
    IsKConvexAt k q :=
  (isKConvexAt_one_iff.2 h).mono (Nat.one_le_iff_ne_zero.2 hk)

/-- Uniform `k`-convexity includes mean convexity. -/
theorem IsUniformlyKConvexAt.isMeanConvexAt (h : IsUniformlyKConvexAt k β q) :
    IsMeanConvexAt q :=
  h.1

/-- **Uniform `k`-convexity with `β > 0` implies `k`-convexity.** -/
theorem IsUniformlyKConvexAt.isKConvexAt (h : IsUniformlyKConvexAt k β q) (hβ : 0 < β) :
    IsKConvexAt k q :=
  have h' := isUniformlyKConvexAt_iff_sum.1 h
  (mul_pos hβ h'.1).trans_le h'.2

/-- Uniform `k`-convexity passes to smaller constants. -/
theorem IsUniformlyKConvexAt.anti (h : IsUniformlyKConvexAt k β q) (hβ : β' ≤ β) :
    IsUniformlyKConvexAt k β' q := by
  rw [isUniformlyKConvexAt_iff_sum] at h ⊢
  exact ⟨h.1, (mul_le_mul_of_nonneg_right hβ h.1.le).trans h.2⟩

/-- **Uniform `k`-convexity with `β > 0` implies uniform `l`-convexity for `k ≤ l`**, with the same
constant. -/
theorem IsUniformlyKConvexAt.mono (h : IsUniformlyKConvexAt k β q) (hβ : 0 < β) (hkl : k ≤ l) :
    IsUniformlyKConvexAt l β q := by
  have hk : IsKConvexAt k q := h.isKConvexAt hβ
  refine ⟨h.1, h.2.trans
    ((monotone_boundaryPrincipalCurvatures_rev q).prefixSum_le_prefixSum ?_ hk.le hkl)⟩
  rintro rfl
  exact not_isKConvexAt_zero hk

/-- **The constant of uniform `k`-convexity is at most `k / n`** for `k ≤ n`: the average of the
`k` smallest principal curvatures is at most the average of all of them. -/
theorem IsUniformlyKConvexAt.mul_le (h : IsUniformlyKConvexAt k β q) (hk : k ≤ n) :
    β * n ≤ k := by
  rw [isUniformlyKConvexAt_iff_sum] at h
  have hav := (monotone_boundaryPrincipalCurvatures_rev q).nsmul_prefixSum_le_nsmul_prefixSum
    hk le_rfl
  rw [prefixSum_boundaryPrincipalCurvatures_rev_of_le le_rfl, nsmul_eq_mul, nsmul_eq_mul] at hav
  refine le_of_mul_le_mul_right ?_ h.1
  calc β * n * ∑ i, boundaryPrincipalCurvatures q i
      = n * (β * ∑ i, boundaryPrincipalCurvatures q i) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans hav

/-- **Umbilic points.** If the Weingarten map at `q` is `c • id` with `c > 0`, then for `n ≥ 1` and
`k ≤ n` the boundary is `β`-uniformly `k`-convex at `q` exactly when `β ≤ k / n`. -/
theorem isUniformlyKConvexAt_iff_of_boundaryWeingarten_eq_smul [NeZero n] (hk : k ≤ n) {c : ℝ}
    (hc : 0 < c) (h : boundaryWeingarten q = c • LinearMap.id) :
    IsUniformlyKConvexAt k β q ↔ β * n ≤ k := by
  have h0 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [isUniformlyKConvexAt_iff_sum, prefixSum_eq_sum_castLE hk]
  simp only [boundaryPrincipalCurvatures_eq_of_boundaryWeingarten_eq_smul h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [mul_le_mul_iff_left₀ hc, and_iff_right (mul_pos h0 hc)]

/-! ### Invariance under isometries -/

variable [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
  [IsManifold (𝓡∂ (n + 1)) 2 M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)]

namespace RiemannianIsometry

variable (Φ : RiemannianIsometry (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) M M')

/-- `k`-convexity of the boundary at a point is invariant under isometries. -/
@[simp]
theorem isKConvexAt_iff (q : (𝓡∂ (n + 1)).boundary M) :
    IsKConvexAt k (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M') ↔
      IsKConvexAt k q := by
  rw [TauCeti.isKConvexAt_iff, TauCeti.isKConvexAt_iff, boundaryPrincipalCurvatures_map]

/-- Mean convexity of the boundary at a point is invariant under isometries. -/
@[simp]
theorem isMeanConvexAt_iff (q : (𝓡∂ (n + 1)).boundary M) :
    IsMeanConvexAt (⟨Φ q, Φ.apply_mem_boundary q.property⟩ : (𝓡∂ (n + 1)).boundary M') ↔
      IsMeanConvexAt q := by
  rw [TauCeti.isMeanConvexAt_iff, TauCeti.isMeanConvexAt_iff, boundaryMeanCurvature_map]

/-- Uniform `k`-convexity of the boundary at a point is invariant under isometries, with the same
constant. -/
@[simp]
theorem isUniformlyKConvexAt_iff (q : (𝓡∂ (n + 1)).boundary M) :
    IsUniformlyKConvexAt k β (⟨Φ q, Φ.apply_mem_boundary q.property⟩ :
        (𝓡∂ (n + 1)).boundary M') ↔
      IsUniformlyKConvexAt k β q := by
  rw [TauCeti.isUniformlyKConvexAt_iff_sum, TauCeti.isUniformlyKConvexAt_iff_sum,
    boundaryPrincipalCurvatures_map]

omit [IsManifold (𝓡∂ (n + 1)) 2 M] [IsManifold (𝓡∂ (n + 1)) 2 M']
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M' ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- An isometry `Φ` transfers a property of boundary points from all of `∂M'` to all of `∂M`. -/
private theorem forall_boundary_iff {p : (𝓡∂ (n + 1)).boundary M → Prop}
    {p' : (𝓡∂ (n + 1)).boundary M' → Prop}
    (h : ∀ q : (𝓡∂ (n + 1)).boundary M, p' ⟨Φ q, Φ.apply_mem_boundary q.property⟩ ↔ p q) :
    (∀ q', p' q') ↔ ∀ q, p q := by
  refine ⟨fun H q ↦ (h q).1 (H _), fun H q' ↦ ?_⟩
  have hq : Φ.symm (q' : M') ∈ (𝓡∂ (n + 1)).boundary M :=
    Φ.symm.apply_mem_boundary q'.property
  have hΦq : (⟨Φ (Φ.symm q'), Φ.apply_mem_boundary hq⟩ : (𝓡∂ (n + 1)).boundary M') = q' :=
    Subtype.ext (Φ.apply_symm_apply _)
  exact hΦq ▸ (h ⟨_, hq⟩).2 (H _)

include Φ

/-- `k`-convexity of the boundary is invariant under isometries. -/
theorem isKConvexBoundary_iff : IsKConvexBoundary n M' k ↔ IsKConvexBoundary n M k :=
  Φ.forall_boundary_iff Φ.isKConvexAt_iff

/-- Mean convexity of the boundary is invariant under isometries. -/
theorem isMeanConvexBoundary_iff : IsMeanConvexBoundary n M' ↔ IsMeanConvexBoundary n M :=
  Φ.forall_boundary_iff Φ.isMeanConvexAt_iff

/-- Uniform `k`-convexity of the boundary is invariant under isometries, with the same
constant. -/
theorem isUniformlyKConvexBoundary_iff :
    IsUniformlyKConvexBoundary n M' k β ↔ IsUniformlyKConvexBoundary n M k β :=
  Φ.forall_boundary_iff Φ.isUniformlyKConvexAt_iff

end RiemannianIsometry

end TauCeti

/-! ### Constant rescaling of the metric -/

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) 2 M]
  (g : ContMDiffRiemannianMetric (𝓡∂ (n + 1)) r (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x))

/-- **`k`-convexity is invariant under dilations**: for a constant `c > 0`, the boundary is
`k`-convex at `q` for the metric `c² g` exactly when it is for `g`. -/
theorem isKConvexAt_rescale_const_iff (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) {k : ℕ}
    (q : (𝓡∂ (n + 1)).boundary M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ pow_pos hc 2).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hr;
      IsKConvexAt k q) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hr;
      IsKConvexAt k q) := by
  have h := funext (boundaryPrincipalCurvatures_rescale_const g hr hc q)
  simp only [isKConvexAt_iff, h, div_eq_inv_mul, prefixSum_def, ← Finset.mul_sum,
    mul_pos_iff_of_pos_left (inv_pos.2 hc)]

/-- **Uniform `k`-convexity is invariant under dilations**: for a constant `c > 0`, the boundary is
`β`-uniformly `k`-convex at `q` for the metric `c² g` exactly when it is for `g`, with the same
constant `β`. -/
theorem isUniformlyKConvexAt_rescale_const_iff (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) {k : ℕ} {β : ℝ}
    (q : (𝓡∂ (n + 1)).boundary M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨(g.rescale (fun _ ↦ c ^ 2) contMDiff_const fun _ ↦ pow_pos hc 2).toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hr;
      IsUniformlyKConvexAt k β q) ↔
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩;
      letI : IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x) := IsContMDiffRiemannianBundle.of_le hr;
      IsUniformlyKConvexAt k β q) := by
  have h := funext (boundaryPrincipalCurvatures_rescale_const g hr hc q)
  simp only [isUniformlyKConvexAt_iff_sum, h, div_eq_inv_mul, prefixSum_def, ← Finset.mul_sum,
    mul_pos_iff_of_pos_left (inv_pos.2 hc), mul_left_comm β, mul_le_mul_iff_right₀ (inv_pos.2 hc)]

end Bundle.ContMDiffRiemannianMetric
