/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.AmbientIsometry
import TauCeti.Algebra.Order.BigOperators.Sum.MonotonePrefixSum
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# `k`-convexity and mean convexity of immersed hypersurfaces

Let `f : M → N` be an immersed hypersurface, `m = dim M`, with a unit normal vector `ν` at `f x`,
and let `λ₁ ≤ ⋯ ≤ λₘ` be the principal curvatures of `f` at `x` in the direction `ν`, that is
`TauCeti.immersionPrincipalCurvatures` read backwards. Then `f` is, at `x` and in the direction
`ν`,

* *`k`-convex* (`TauCeti.IsImmersionKConvexAt`) if `λ₁ + ⋯ + λₖ > 0`;
* *mean convex* (`TauCeti.IsImmersionMeanConvexAt`) if `⟪H, ν⟫ > 0` for the mean curvature vector
  `H`;
* *`β`-uniformly `k`-convex* (`TauCeti.IsImmersionUniformlyKConvexAt`) if it is mean convex and
  `λ₁ + ⋯ + λₖ ≥ β (λ₁ + ⋯ + λₘ)`. The right-hand side is `β` times the unaveraged scalar mean
  curvature `m ⟪H, ν⟫`; with the averaged one, `β` becomes `m β`.

A two-sided hypersurface with a chosen unit normal field `ν` has one of these properties when it
has it at every point in the direction `ν x` (`TauCeti.IsKConvexImmersion`,
`TauCeti.IsMeanConvexImmersion`, `TauCeti.IsUniformlyKConvexImmersion`). The sign is that of
`S_ν`: the round sphere has these properties for its *inward* normal. The definitions make sense
for any vector `ν` at `f x`, and depend only on the ray it spans
(`TauCeti.isImmersionKConvexAt_smul_iff`), so the normalization `‖ν‖ = 1` is not part of them.

The sum `λ₁ + ⋯ + λₖ` is the least value of `∑ᵢ ⟪B(eᵢ, eᵢ), ν⟫` over orthonormal families
`e₁, …, eₖ` of `T_xM` (`TauCeti.isLeast_sum_inner_immersionSecondFundamentalFormAt`, Ky Fan's
minimum principle), so `f` is `k`-convex exactly when all these partial traces are positive.

## Main results

* `TauCeti.isImmersionKConvexAt_iff_forall_orthonormal`: `k`-convexity through partial traces.
* `TauCeti.IsImmersionKConvexAt.mono`: `k`-convexity implies `l`-convexity for `k ≤ l`.
* `TauCeti.isImmersionKConvexAt_one_iff`, `TauCeti.isImmersionKConvexAt_iff_isMeanConvexAt`:
  `1`-convexity is positivity of `⟪B(v, v), ν⟫` for `v ≠ 0`, and `m`-convexity is mean convexity.
* `TauCeti.isImmersionKConvexAt_neg_iff`, `TauCeti.IsImmersionKConvexAt.not_neg`: `f` is
  `k`-convex in the direction `-ν` exactly when the sum of its `k` *largest* principal curvatures
  in the direction `ν` is negative, so it is not `k`-convex in both directions.
* `TauCeti.IsImmersionUniformlyKConvexAt.mono`, `TauCeti.IsImmersionUniformlyKConvexAt.anti`:
  uniform `k`-convexity for `β > 0` passes to larger `k`, and to smaller `β`.
* `TauCeti.IsImmersionUniformlyKConvexAt.mul_finrank_le`: `β m ≤ k` for `k ≤ m`, with equality
  attained at umbilic points
  (`TauCeti.isImmersionUniformlyKConvexAt_iff_of_immersionShapeOperatorAt_eq_smul`).
* `TauCeti.IsLocalRiemannianIsometry.isImmersionKConvexAt_comp_iff` and its variants: invariance
  under local isometries of the ambient manifold.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (principal curvatures and mean curvature).
-/

public section

noncomputable section

open Bundle CovariantDerivative Manifold Module
open scoped InnerProductSpace Manifold

namespace TauCeti

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)] [IsManifold J 2 N]
  {cov : CovariantDerivative J F (TangentSpace J : N → Type _)} {f : M → N} {x : M}
  {k l : ℕ} {β β' : ℝ} {ν : TangentSpace J (f x)}

/-! ### Definitions -/

variable (I f x) in
/-- `f` is **`k`-convex** at `x` in the direction `ν` if the sum of its `k` smallest principal
curvatures there is positive. For a hypersurface, `ν` is a chosen unit normal vector; only the ray
of `ν` matters (`TauCeti.isImmersionKConvexAt_smul_iff`). For `k = 0` it never holds, and for
`k ≥ dim M` it is mean convexity (`TauCeti.isImmersionKConvexAt_iff_isMeanConvexAt`). -/
def IsImmersionKConvexAt (ht : cov.IsTorsionFree) (k : ℕ) (ν : TangentSpace J (f x)) : Prop :=
  0 < prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht rfl ν i.rev

variable (I cov f x) in
/-- `f` is **mean convex** at `x` in the direction `ν` if `⟪H, ν⟫ > 0` for its mean curvature
vector `H`. For a hypersurface and a unit normal vector `ν`, `⟪H, ν⟫` is the scalar mean
curvature. -/
def IsImmersionMeanConvexAt (ν : TangentSpace J (f x)) : Prop :=
  0 < ⟪immersionMeanCurvatureVector (I := I) cov f x, ν⟫_ℝ

variable (I f x) in
/-- `f` is **`β`-uniformly `k`-convex** at `x` in the direction `ν` if it is mean convex and the
sum of its `k` smallest principal curvatures is at least `β` times the sum `dim M · ⟪H, ν⟫` of all
of them. It is meant for `β > 0`, when it implies `k`-convexity
(`TauCeti.IsImmersionUniformlyKConvexAt.isImmersionKConvexAt`). -/
def IsImmersionUniformlyKConvexAt (ht : cov.IsTorsionFree) (k : ℕ) (β : ℝ)
    (ν : TangentSpace J (f x)) : Prop :=
  IsImmersionMeanConvexAt I cov f x ν ∧
    β * (finrank ℝ E * ⟪immersionMeanCurvatureVector (I := I) cov f x, ν⟫_ℝ) ≤
      prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht rfl ν i.rev

variable (I f) in
/-- A two-sided hypersurface `f` with chosen unit normal field `ν` is **`k`-convex** if at every
point the sum of its `k` smallest principal curvatures in the direction `ν` is positive. -/
def IsKConvexImmersion (ht : cov.IsTorsionFree) (k : ℕ) (ν : Π y, TangentSpace J (f y)) : Prop :=
  ∀ y, IsImmersionKConvexAt I f y ht k (ν y)

variable (I cov f) in
/-- A two-sided hypersurface `f` with chosen unit normal field `ν` is **mean convex** if its scalar
mean curvature `⟪H, ν⟫` is positive everywhere. -/
def IsMeanConvexImmersion (ν : Π y, TangentSpace J (f y)) : Prop :=
  ∀ y, IsImmersionMeanConvexAt I cov f y (ν y)

variable (I f) in
/-- A two-sided hypersurface `f` with chosen unit normal field `ν` is **`β`-uniformly `k`-convex**
if it is so at every point, with one constant `β`. -/
def IsUniformlyKConvexImmersion (ht : cov.IsTorsionFree) (k : ℕ) (β : ℝ)
    (ν : Π y, TangentSpace J (f y)) : Prop :=
  ∀ y, IsImmersionUniformlyKConvexAt I f y ht k β (ν y)

/-- `k`-convexity in terms of the decreasing list of principal curvatures, for any name `m` of the
dimension of `M`: the sum of the last `k` entries is positive. -/
theorem isImmersionKConvexAt_iff (ht : cov.IsTorsionFree) {m : ℕ} (hm : finrank ℝ E = m) :
    IsImmersionKConvexAt I f x ht k ν ↔
      0 < prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev := by
  subst hm
  rfl

/-- Mean convexity is positivity of `⟪H, ν⟫`. -/
theorem isImmersionMeanConvexAt_iff :
    IsImmersionMeanConvexAt I cov f x ν ↔
      0 < ⟪immersionMeanCurvatureVector (I := I) cov f x, ν⟫_ℝ :=
  Iff.rfl

/-- Uniform `k`-convexity in terms of the mean curvature vector: it is mean convexity together with
the bound `λ₁ + ⋯ + λₖ ≥ β m ⟪H, ν⟫`, `m = dim M`. -/
theorem isImmersionUniformlyKConvexAt_iff (ht : cov.IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ E = m) :
    IsImmersionUniformlyKConvexAt I f x ht k β ν ↔ IsImmersionMeanConvexAt I cov f x ν ∧
      β * (m * ⟪immersionMeanCurvatureVector (I := I) cov f x, ν⟫_ℝ) ≤
        prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev := by
  subst hm
  rfl

/-- Uniform `k`-convexity in terms of the decreasing list of principal curvatures, for any name
`m` of the dimension of `M`: the sum of all principal curvatures is positive, and the sum of the
last `k` is at least `β` times it. -/
theorem isImmersionUniformlyKConvexAt_iff_sum (ht : cov.IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ E = m) :
    IsImmersionUniformlyKConvexAt I f x ht k β ν ↔
      0 < ∑ i, immersionPrincipalCurvatures I f x ht hm ν i ∧
        β * ∑ i, immersionPrincipalCurvatures I f x ht hm ν i ≤
          prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev := by
  subst hm
  rw [IsImmersionUniformlyKConvexAt, isImmersionMeanConvexAt_iff,
    inner_immersionMeanCurvatureVector_eq_sum_div ht rfl]
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · have : IsEmpty (Fin (finrank ℝ E)) := h0 ▸ Fin.isEmpty'
    simp
  · have h0' : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 h0
    rw [mul_div_cancel₀ _ h0'.ne', div_pos_iff_of_pos_right h0']

/-- `k`-convexity of a hypersurface with a chosen normal field, pointwise. -/
theorem isKConvexImmersion_iff {ht : cov.IsTorsionFree} {ν : Π y, TangentSpace J (f y)} :
    IsKConvexImmersion I f ht k ν ↔ ∀ y, IsImmersionKConvexAt I f y ht k (ν y) :=
  Iff.rfl

/-- Mean convexity of a hypersurface with a chosen normal field, pointwise. -/
theorem isMeanConvexImmersion_iff {ν : Π y, TangentSpace J (f y)} :
    IsMeanConvexImmersion I cov f ν ↔ ∀ y, IsImmersionMeanConvexAt I cov f y (ν y) :=
  Iff.rfl

/-- Uniform `k`-convexity of a hypersurface with a chosen normal field, pointwise. -/
theorem isUniformlyKConvexImmersion_iff {ht : cov.IsTorsionFree}
    {ν : Π y, TangentSpace J (f y)} :
    IsUniformlyKConvexImmersion I f ht k β ν ↔
      ∀ y, IsImmersionUniformlyKConvexAt I f y ht k β (ν y) :=
  Iff.rfl

/-! ### Partial traces of the second fundamental form -/

/-- **Ky Fan's minimum principle for the second fundamental form**: for `k ≤ dim M`, the sum of
the `k` smallest principal curvatures in the direction `ν` is the least value of
`∑ᵢ ⟪B(eᵢ, eᵢ), ν⟫` over orthonormal families `e₁, …, eₖ` in `T_xM`. -/
theorem isLeast_sum_inner_immersionSecondFundamentalFormAt (ht : cov.IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ E = m) (hk : k ≤ m) (ν : TangentSpace J (f x)) :
    IsLeast {s | ∃ e : Fin k → TangentSpace I x, Orthonormal ℝ e ∧
        ∑ i, ⟪immersionSecondFundamentalFormAt cov f x (e i) (e i), ν⟫_ℝ = s}
      (prefixSum k fun i ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev) := by
  simpa only [immersionPrincipalCurvatures_def, prefixSum_def, RCLike.re_to_real,
    inner_immersionShapeOperatorAt] using
    (isSymmetric_immersionShapeOperatorAt (I := I) (x := x) ht
      ν).isLeast_sum_re_inner_apply_self hm hk

/-- **`k`-convexity through partial traces**: for `k ≤ dim M`, `f` is `k`-convex at `x` in the
direction `ν` exactly when `∑ᵢ ⟪B(eᵢ, eᵢ), ν⟫ > 0` for every orthonormal family `e₁, …, eₖ` in
`T_xM`. -/
theorem isImmersionKConvexAt_iff_forall_orthonormal (ht : cov.IsTorsionFree)
    (hk : k ≤ finrank ℝ E) :
    IsImmersionKConvexAt I f x ht k ν ↔ ∀ e : Fin k → TangentSpace I x, Orthonormal ℝ e →
      0 < ∑ i, ⟪immersionSecondFundamentalFormAt cov f x (e i) (e i), ν⟫_ℝ := by
  obtain ⟨⟨e, he, hsum⟩, hle⟩ :=
    isLeast_sum_inner_immersionSecondFundamentalFormAt (I := I) (x := x) ht rfl hk ν
  exact ⟨fun h e he ↦ lt_of_lt_of_le h (hle ⟨e, he, rfl⟩), fun h ↦ (h e he).trans_eq hsum⟩

/-! ### Dependence on `k` and `β` -/

/-- The principal curvatures, read backwards, increase. -/
private theorem monotone_immersionPrincipalCurvatures_rev (ht : cov.IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ E = m) (ν : TangentSpace J (f x)) :
    Monotone fun i : Fin m ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev :=
  fun _ _ hij ↦ immersionPrincipalCurvatures_antitone ht hm ν (Fin.rev_le_rev.2 hij)

/-- The sum of the principal curvatures, as a prefix sum of the reversed list. -/
private theorem prefixSum_immersionPrincipalCurvatures_rev_of_le (ht : cov.IsTorsionFree) {m : ℕ}
    (hm : finrank ℝ E = m) (hk : m ≤ k) (ν : TangentSpace J (f x)) :
    prefixSum k (fun i ↦ immersionPrincipalCurvatures I f x ht hm ν i.rev) =
      ∑ i, immersionPrincipalCurvatures I f x ht hm ν i := by
  rw [prefixSum_of_le hk]
  exact Equiv.sum_comp Fin.revPerm (immersionPrincipalCurvatures I f x ht hm ν)

/-- **`k`-convexity implies `l`-convexity for `k ≤ l`.** -/
theorem IsImmersionKConvexAt.mono {ht : cov.IsTorsionFree}
    (h : IsImmersionKConvexAt I f x ht k ν) (hkl : k ≤ l) : IsImmersionKConvexAt I f x ht l ν :=
  (monotone_immersionPrincipalCurvatures_rev ht rfl ν).prefixSum_pos_of_le h hkl

/-- No map is `0`-convex: the empty sum is not positive. -/
@[simp]
theorem not_isImmersionKConvexAt_zero (ht : cov.IsTorsionFree) :
    ¬ IsImmersionKConvexAt I f x ht 0 ν := by
  simp [IsImmersionKConvexAt]

/-- **`dim M`-convexity is mean convexity**, and so is `k`-convexity for `k ≥ dim M`. -/
theorem isImmersionKConvexAt_iff_isMeanConvexAt (ht : cov.IsTorsionFree)
    (hk : finrank ℝ E ≤ k) :
    IsImmersionKConvexAt I f x ht k ν ↔ IsImmersionMeanConvexAt I cov f x ν := by
  rw [IsImmersionKConvexAt, prefixSum_immersionPrincipalCurvatures_rev_of_le ht rfl hk,
    isImmersionMeanConvexAt_iff, inner_immersionMeanCurvatureVector_eq_sum_div ht rfl]
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · have : IsEmpty (Fin (finrank ℝ E)) := h0 ▸ Fin.isEmpty'
    simp
  · rw [div_pos_iff_of_pos_right (Nat.cast_pos.2 h0)]

/-- **A `k`-convex hypersurface is mean convex**, for every `k`. -/
theorem IsImmersionKConvexAt.isImmersionMeanConvexAt {ht : cov.IsTorsionFree}
    (h : IsImmersionKConvexAt I f x ht k ν) : IsImmersionMeanConvexAt I cov f x ν :=
  (isImmersionKConvexAt_iff_isMeanConvexAt ht (le_max_right k _)).1 (h.mono (le_max_left k _))

/-- `1`-convexity is positivity of every principal curvature, for `dim M ≥ 1`. -/
theorem isImmersionKConvexAt_one_iff_forall_pos (ht : cov.IsTorsionFree) {m : ℕ} [NeZero m]
    (hm : finrank ℝ E = m) :
    IsImmersionKConvexAt I f x ht 1 ν ↔
      ∀ i, 0 < immersionPrincipalCurvatures I f x ht hm ν i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  rw [isImmersionKConvexAt_iff ht hm, prefixSum_one, Fin.rev_zero]
  exact ⟨fun h i ↦ h.trans_le (immersionPrincipalCurvatures_antitone ht hm ν (Fin.le_last i)),
    fun h ↦ h _⟩

/-- **`1`-convexity is strict convexity**: for `dim M ≥ 1`, `f` is `1`-convex at `x` in the
direction `ν` exactly when `⟪B(v, v), ν⟫ > 0` for every nonzero `v ∈ T_xM`. For the boundary of a
Riemannian manifold the corresponding condition is `TauCeti.IsStrictlyConvexAt`. -/
theorem isImmersionKConvexAt_one_iff [Nontrivial E] (ht : cov.IsTorsionFree) :
    IsImmersionKConvexAt I f x ht 1 ν ↔ ∀ v : TangentSpace I x, v ≠ 0 →
      0 < ⟪immersionSecondFundamentalFormAt cov f x v v, ν⟫_ℝ := by
  rw [isImmersionKConvexAt_iff_forall_orthonormal ht finrank_pos]
  refine ⟨fun h v hv ↦ ?_, fun h e he ↦ by simpa using h (e 0) (he.ne_zero 0)⟩
  -- Apply the hypothesis to the unit vector `v / ‖v‖` and rescale.
  have hv' : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
  have he : Orthonormal ℝ fun _ : Fin 1 ↦ ‖v‖⁻¹ • v :=
    orthonormal_iff_ite.2 fun i j ↦ by
      rw [Subsingleton.elim i j, ite_eq_left rfl, real_inner_self_eq_norm_sq,
        norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv), one_pow]
  have := h _ he
  simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, smul_apply,
    real_inner_smul_left] at this
  exact (mul_pos_iff_of_pos_left hv').1 ((mul_pos_iff_of_pos_left hv').1 this)

/-- Uniform `k`-convexity includes mean convexity. -/
theorem IsImmersionUniformlyKConvexAt.isImmersionMeanConvexAt {ht : cov.IsTorsionFree}
    (h : IsImmersionUniformlyKConvexAt I f x ht k β ν) : IsImmersionMeanConvexAt I cov f x ν :=
  h.1

/-- **Uniform `k`-convexity with `β > 0` implies `k`-convexity.** -/
theorem IsImmersionUniformlyKConvexAt.isImmersionKConvexAt {ht : cov.IsTorsionFree}
    (h : IsImmersionUniformlyKConvexAt I f x ht k β ν) (hβ : 0 < β) :
    IsImmersionKConvexAt I f x ht k ν :=
  have h' := (isImmersionUniformlyKConvexAt_iff_sum ht rfl).1 h
  (mul_pos hβ h'.1).trans_le h'.2

/-- Uniform `k`-convexity passes to smaller constants. -/
theorem IsImmersionUniformlyKConvexAt.anti {ht : cov.IsTorsionFree}
    (h : IsImmersionUniformlyKConvexAt I f x ht k β ν) (hβ : β' ≤ β) :
    IsImmersionUniformlyKConvexAt I f x ht k β' ν := by
  rw [isImmersionUniformlyKConvexAt_iff_sum ht rfl] at h ⊢
  exact ⟨h.1, (mul_le_mul_of_nonneg_right hβ h.1.le).trans h.2⟩

/-- **Uniform `k`-convexity with `β > 0` implies uniform `l`-convexity for `k ≤ l`**, with the same
constant. -/
theorem IsImmersionUniformlyKConvexAt.mono {ht : cov.IsTorsionFree}
    (h : IsImmersionUniformlyKConvexAt I f x ht k β ν) (hβ : 0 < β) (hkl : k ≤ l) :
    IsImmersionUniformlyKConvexAt I f x ht l β ν := by
  have hk : IsImmersionKConvexAt I f x ht k ν := h.isImmersionKConvexAt hβ
  refine ⟨h.1, h.2.trans
    ((monotone_immersionPrincipalCurvatures_rev ht rfl ν).prefixSum_le_prefixSum ?_ hk.le hkl)⟩
  rintro rfl
  exact not_isImmersionKConvexAt_zero ht hk

/-- **The constant of uniform `k`-convexity is at most `k / dim M`** for `k ≤ dim M`: the average
of the `k` smallest principal curvatures is at most the average of all of them. -/
theorem IsImmersionUniformlyKConvexAt.mul_finrank_le {ht : cov.IsTorsionFree}
    (h : IsImmersionUniformlyKConvexAt I f x ht k β ν) (hk : k ≤ finrank ℝ E) :
    β * finrank ℝ E ≤ k := by
  rw [isImmersionUniformlyKConvexAt_iff_sum ht rfl] at h
  have hav := (monotone_immersionPrincipalCurvatures_rev (I := I) ht rfl
    ν).nsmul_prefixSum_le_nsmul_prefixSum hk le_rfl
  rw [prefixSum_immersionPrincipalCurvatures_rev_of_le ht rfl le_rfl, nsmul_eq_mul,
    nsmul_eq_mul] at hav
  refine le_of_mul_le_mul_right ?_ h.1
  calc β * finrank ℝ E * ∑ i, immersionPrincipalCurvatures I f x ht rfl ν i
      = finrank ℝ E * (β * ∑ i, immersionPrincipalCurvatures I f x ht rfl ν i) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)).trans hav

/-- **Umbilic points.** If `S_ν = c • id` with `c > 0`, then for `dim M ≥ 1` and `k ≤ dim M`, `f`
is `β`-uniformly `k`-convex at `x` in the direction `ν` exactly when `β ≤ k / dim M`. -/
theorem isImmersionUniformlyKConvexAt_iff_of_immersionShapeOperatorAt_eq_smul [Nontrivial E]
    (ht : cov.IsTorsionFree) (hk : k ≤ finrank ℝ E) {c : ℝ} (hc : 0 < c)
    (h : immersionShapeOperatorAt (I := I) cov f x ν = c • 1) :
    IsImmersionUniformlyKConvexAt I f x ht k β ν ↔ β * finrank ℝ E ≤ k := by
  have h0 : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  rw [isImmersionUniformlyKConvexAt_iff_sum ht rfl, prefixSum_eq_sum_castLE hk]
  simp only [immersionPrincipalCurvatures_eq_of_immersionShapeOperatorAt_eq_smul ht rfl ν h,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  rw [mul_le_mul_iff_left₀ hc, and_iff_right (mul_pos h0 hc)]

/-- At a point where `S_ν = c • id` with `c > 0`, `f` is `k`-convex for every `k ≠ 0`, for
`dim M ≥ 1`. -/
theorem isImmersionKConvexAt_of_immersionShapeOperatorAt_eq_smul [Nontrivial E]
    (ht : cov.IsTorsionFree) (hk : k ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : immersionShapeOperatorAt (I := I) cov f x ν = c • 1) :
    IsImmersionKConvexAt I f x ht k ν := by
  have : NeZero (finrank ℝ E) := ⟨finrank_pos.ne'⟩
  refine IsImmersionKConvexAt.mono ?_ (Nat.one_le_iff_ne_zero.2 hk)
  exact (isImmersionKConvexAt_one_iff_forall_pos ht rfl).2 fun i ↦ by
    rwa [immersionPrincipalCurvatures_eq_of_immersionShapeOperatorAt_eq_smul ht rfl ν h]

/-! ### Dependence on the normal vector -/

/-- **Reversing the normal**: `f` is `k`-convex at `x` in the direction `-ν` exactly when the sum
of its `k` largest principal curvatures in the direction `ν` is negative. -/
theorem isImmersionKConvexAt_neg_iff (ht : cov.IsTorsionFree) {m : ℕ} (hm : finrank ℝ E = m) :
    IsImmersionKConvexAt I f x ht k (-ν) ↔
      prefixSum k (immersionPrincipalCurvatures I f x ht hm ν) < 0 := by
  rw [isImmersionKConvexAt_iff ht hm, ← neg_pos]
  simp only [immersionPrincipalCurvatures_neg, Fin.rev_rev, prefixSum_def,
    Finset.sum_neg_distrib]

/-- Reversing the normal reverses the sign in mean convexity. -/
theorem isImmersionMeanConvexAt_neg_iff :
    IsImmersionMeanConvexAt I cov f x (-ν) ↔
      ⟪immersionMeanCurvatureVector (I := I) cov f x, ν⟫_ℝ < 0 := by
  rw [isImmersionMeanConvexAt_iff, inner_neg_right, neg_pos]

/-- A hypersurface is not mean convex in two opposite directions. -/
theorem IsImmersionMeanConvexAt.not_neg (h : IsImmersionMeanConvexAt I cov f x ν) :
    ¬ IsImmersionMeanConvexAt I cov f x (-ν) :=
  fun h' ↦ lt_asymm h (isImmersionMeanConvexAt_neg_iff.1 h')

/-- **A hypersurface is not `k`-convex in one direction and `l`-convex in the opposite one.** -/
theorem IsImmersionKConvexAt.not_neg {ht : cov.IsTorsionFree}
    (h : IsImmersionKConvexAt I f x ht k ν) : ¬ IsImmersionKConvexAt I f x ht l (-ν) :=
  fun h' ↦ h.isImmersionMeanConvexAt.not_neg h'.isImmersionMeanConvexAt

/-- `k`-convexity depends only on the ray of `ν`. -/
@[simp]
theorem isImmersionKConvexAt_smul_iff (ht : cov.IsTorsionFree) {c : ℝ} (hc : 0 < c) :
    IsImmersionKConvexAt I f x ht k (c • ν) ↔ IsImmersionKConvexAt I f x ht k ν := by
  rw [IsImmersionKConvexAt, immersionPrincipalCurvatures_smul ht rfl hc.le]
  exact (iff_of_eq (congrArg (0 < ·) (prefixSum_smul k c _))).trans (mul_pos_iff_of_pos_left hc)

/-- Mean convexity depends only on the ray of `ν`. -/
@[simp]
theorem isImmersionMeanConvexAt_smul_iff {c : ℝ} (hc : 0 < c) :
    IsImmersionMeanConvexAt I cov f x (c • ν) ↔ IsImmersionMeanConvexAt I cov f x ν := by
  rw [isImmersionMeanConvexAt_iff, real_inner_smul_right, mul_pos_iff_of_pos_left hc,
    isImmersionMeanConvexAt_iff]

/-- Uniform `k`-convexity depends only on the ray of `ν`. -/
@[simp]
theorem isImmersionUniformlyKConvexAt_smul_iff (ht : cov.IsTorsionFree) {c : ℝ} (hc : 0 < c) :
    IsImmersionUniformlyKConvexAt I f x ht k β (c • ν) ↔
      IsImmersionUniformlyKConvexAt I f x ht k β ν := by
  rw [IsImmersionUniformlyKConvexAt, IsImmersionUniformlyKConvexAt,
    isImmersionMeanConvexAt_smul_iff hc, immersionPrincipalCurvatures_smul ht rfl hc.le,
    real_inner_smul_right]
  refine and_congr_right fun _ ↦ ?_
  have h := prefixSum_smul k c fun i ↦ immersionPrincipalCurvatures I f x ht rfl ν i.rev
  rw [mul_left_comm (finrank ℝ E : ℝ) c, mul_left_comm β c]
  exact (iff_of_eq (congrArg (_ ≤ ·) h)).trans (mul_le_mul_iff_right₀ hc)

/-! ### Ambient isometries -/

namespace IsLocalRiemannianIsometry

variable {F' G' N' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} [TopologicalSpace N'] [ChartedSpace G' N']
  [IsManifold J' 2 N'] [RiemannianBundle (fun y : N' ↦ TangentSpace J' y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J' 1 F' (fun y : N' ↦ TangentSpace J' y)]
  {cov' : CovariantDerivative J' F' (TangentSpace J' : N' → Type _)} {Φ : N → N'}

/-- **Mean convexity is invariant under ambient isometries**: `Φ ∘ f` is mean convex in the
direction `dΦ ν` exactly when `f` is mean convex in the direction `ν`. -/
theorem isImmersionMeanConvexAt_comp_iff (hΦ : IsLocalRiemannianIsometry J J' Φ)
    (hcov : cov.IsLeviCivitaConnection) (hcov' : cov'.IsLeviCivitaConnection)
    (hf : ContMDiffAt I J 2 f x) :
    IsImmersionMeanConvexAt I cov' (Φ ∘ f) x (mfderiv J J' Φ (f x) ν) ↔
      IsImmersionMeanConvexAt I cov f x ν := by
  rw [isImmersionMeanConvexAt_iff, ← hΦ.mfderiv_immersionMeanCurvatureVector hcov hcov' hf,
    hΦ.inner_mfderiv, isImmersionMeanConvexAt_iff]

/-- **`k`-convexity is invariant under ambient isometries**: `Φ ∘ f` is `k`-convex in the
direction `dΦ ν` exactly when `f` is `k`-convex in the direction `ν`. -/
theorem isImmersionKConvexAt_comp_iff (hΦ : IsLocalRiemannianIsometry J J' Φ)
    (hcov : cov.IsLeviCivitaConnection) (hcov' : cov'.IsLeviCivitaConnection)
    (hf : ContMDiffAt I J 2 f x) :
    IsImmersionKConvexAt I (Φ ∘ f) x ((cov'.isTorsionFree_iff_torsion_eq_zero).2 hcov'.torsion) k
        (mfderiv J J' Φ (f x) ν) ↔
      IsImmersionKConvexAt I f x ((cov.isTorsionFree_iff_torsion_eq_zero).2 hcov.torsion) k ν := by
  rw [isImmersionKConvexAt_iff _ rfl, hΦ.immersionPrincipalCurvatures_comp hcov hcov' hf,
    isImmersionKConvexAt_iff _ rfl]

/-- **Uniform `k`-convexity is invariant under ambient isometries**, with the same constant. -/
theorem isImmersionUniformlyKConvexAt_comp_iff (hΦ : IsLocalRiemannianIsometry J J' Φ)
    (hcov : cov.IsLeviCivitaConnection) (hcov' : cov'.IsLeviCivitaConnection)
    (hf : ContMDiffAt I J 2 f x) :
    IsImmersionUniformlyKConvexAt I (Φ ∘ f) x
        ((cov'.isTorsionFree_iff_torsion_eq_zero).2 hcov'.torsion) k β
        (mfderiv J J' Φ (f x) ν) ↔
      IsImmersionUniformlyKConvexAt I f x
        ((cov.isTorsionFree_iff_torsion_eq_zero).2 hcov.torsion) k β ν := by
  rw [isImmersionUniformlyKConvexAt_iff_sum _ rfl, hΦ.immersionPrincipalCurvatures_comp hcov hcov' hf,
    isImmersionUniformlyKConvexAt_iff_sum _ rfl]

end IsLocalRiemannianIsometry

end TauCeti
