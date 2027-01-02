/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Symmetric operators: realification, negation, norms of powers, limits and polarization

Facts about symmetric operators complementing Mathlib's
`Mathlib.Analysis.InnerProductSpace.Symmetric`:

* symmetry is equivalent to symmetry of the realification
  (`LinearMap.isSymmetric_restrictScalars_iff`),
* the negative of a symmetric linear map is symmetric (`LinearMap.IsSymmetric.neg`), and
  conversely (`LinearMap.isSymmetric_neg_iff`);
* a symmetric linear map satisfies `‖T x‖² ≤ ‖x‖ ‖T (T x)‖`
  (`LinearMap.IsSymmetric.norm_apply_sq_le`), so the squared norms `‖Tⁿ x‖²` are convex in `n`
  (`LinearMap.IsSymmetric.two_mul_norm_pow_succ_apply_sq_le`);
* a symmetric linear map satisfies `‖T (T x) - x‖² = ‖T (T x)‖² + ‖x‖² - 2 ‖T x‖²`
  (`LinearMap.IsSymmetric.norm_apply_apply_sub_sq`);
* the symmetric bounded operators form a closed subset of `E →L[𝕜] E`
  (`ContinuousLinearMap.isClosed_setOf_isSymmetric`), so a limit of symmetric bounded operators
  is symmetric. No completeness of `E` is needed: the condition `⟪T x, y⟫ = ⟪x, T y⟫` is closed
  in `T` for each pair `x, y`.

The same argument applies to operators `A : D →L[𝕜] H` from a topological vector space into an
inner product space that are symmetric relative to a fixed continuous linear map
`ι : D →L[𝕜] H`, in the sense that `⟪A x, ι y⟫ = ⟪ι x, A y⟫`. For a pair `x, y`, the operators
satisfying this identity form a closed set
(`ContinuousLinearMap.isClosed_setOf_inner_apply_eq_inner_apply`), so if operators converge along
a filter and satisfy the identity for `x, y` frequently along it, so does their limit
(`ContinuousLinearMap.inner_apply_eq_inner_apply_of_tendsto`); and if an operator satisfies it
for `x, y`, so does its negative (`ContinuousLinearMap.inner_neg_apply_eq_inner_neg_apply`).

Over `ℂ` and with no topology, linear maps `S, T : V → H` from a complex vector space satisfy
`⟪S v, T w⟫ = ⟪T v, S w⟫` for all `v` and `w` if and only if `⟪S v, T v⟫` is real for every `v`
(`LinearMap.forall_inner_eq_inner_iff_forall_im_inner_eq_zero`). For `V = H` and `T = id` this is
Mathlib's `LinearMap.isSymmetric_iff_inner_map_self_real`. The relative form applies to an
operator `A` on a space `V` of smooth functions or sections, with no inner product of its own,
mapped to an `L²` space by `T`: with `S = T ∘ A` it says that `A` is formally self-adjoint as soon
as its quadratic form is real.
-/

public section

open Filter
open scoped InnerProductSpace Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace LinearMap

/-- A linear map is symmetric exactly when its restriction to real scalars is symmetric
for the real part of the inner product. -/
@[simp]
theorem isSymmetric_restrictScalars_iff {T : E →ₗ[𝕜] E} :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    haveI := IsScalarTower.restrictScalars ℝ 𝕜 E
    (T.restrictScalars ℝ).IsSymmetric ↔ T.IsSymmetric := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine ⟨fun h x y ↦ ?_, fun h ↦ h.restrictScalars⟩
  have re (u v : E) : RCLike.re (inner 𝕜 (T u) v) = RCLike.re (inner 𝕜 u (T v)) := by
    simpa only [real_inner_eq_re_inner 𝕜, coe_restrictScalars ℝ] using h u v
  refine RCLike.ext (re x y) ?_
  simpa [inner_smul_left] using re ((RCLike.I : 𝕜) • x) y

/-- The negative of a symmetric linear map is symmetric. -/
theorem IsSymmetric.neg {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  simpa using IsSymmetric.zero.sub hT

/-- A linear map is symmetric if and only if its negative is. -/
@[simp]
theorem isSymmetric_neg_iff (T : E →ₗ[𝕜] E) : (-T).IsSymmetric ↔ T.IsSymmetric :=
  ⟨fun h ↦ neg_neg T ▸ h.neg, IsSymmetric.neg⟩

/-- **The interpolation inequality for a symmetric linear map.** If `T` is symmetric, then
`‖T x‖ ^ 2 = re ⟪x, T (T x)⟫ ≤ ‖x‖ * ‖T (T x)‖`. -/
theorem IsSymmetric.norm_apply_sq_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
  rw [@norm_sq_eq_re_inner 𝕜, hT x (T x)]
  exact re_inner_le_norm _ _

/-- For a symmetric linear map `T`, the squared distance between `x` and `T (T x)` is
`‖T (T x)‖ ^ 2 + ‖x‖ ^ 2 - 2 * ‖T x‖ ^ 2`. -/
theorem IsSymmetric.norm_apply_apply_sub_sq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    ‖T (T x) - x‖ ^ 2 = ‖T (T x)‖ ^ 2 + ‖x‖ ^ 2 - 2 * ‖T x‖ ^ 2 := by
  rw [@norm_sub_sq 𝕜, hT (T x) x, inner_self_eq_norm_sq]
  ring

/-- For a symmetric linear map `T` the squared norms `‖(T ^ n) x‖ ^ 2` are convex in `n`: twice
the value at `n + 1` is at most the sum of the values at `n` and `n + 2`. -/
theorem IsSymmetric.two_mul_norm_pow_succ_apply_sq_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (n : ℕ) (x : E) :
    2 * ‖(T ^ (n + 1)) x‖ ^ 2 ≤ ‖(T ^ n) x‖ ^ 2 + ‖(T ^ (n + 2)) x‖ ^ 2 := by
  simp only [pow_succ' T, mul_apply_eq_comp]
  linarith [hT.norm_apply_sq_le ((T ^ n) x), two_mul_le_add_sq ‖(T ^ n) x‖ ‖T (T ((T ^ n) x))‖]

/-- **Polarization for a pair of maps.** Two linear maps `S` and `T` from a complex vector space to
a complex inner product space satisfy `⟪S v, T w⟫ = ⟪T v, S w⟫` for all `v` and `w` if and only if
`⟪S v, T v⟫` is real for every `v`. -/
theorem forall_inner_eq_inner_iff_forall_im_inner_eq_zero {V H : Type*} [AddCommGroup V]
    [Module ℂ V] [SeminormedAddCommGroup H] [InnerProductSpace ℂ H] {S T : V →ₗ[ℂ] H} :
    (∀ v w, ⟪S v, T w⟫_ℂ = ⟪T v, S w⟫_ℂ) ↔ ∀ v, (⟪S v, T v⟫_ℂ).im = 0 := by
  refine ⟨fun h v ↦ Complex.conj_eq_iff_im.1 (by rw [inner_conj_symm, h]), fun h v w ↦ ?_⟩
  have key (a : V) : ⟪S a, T a⟫_ℂ - ⟪T a, S a⟫_ℂ = 0 := by
    rw [← inner_conj_symm (T a), Complex.conj_eq_iff_im.2 (h a), sub_self]
  -- Compare the diagonal values at `v + w` and `v + i w`.
  have h₁ := key (v + w)
  have h₂ := key (v + Complex.I • w)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I] at h₁ h₂
  linear_combination (1 / 2 : ℂ) * h₁ - (Complex.I / 2) * h₂ - (1 / 2 - Complex.I / 2) * key v
    - (1 / 2 - Complex.I / 2) * key w
    + ((⟪S v, T w⟫_ℂ - ⟪S w, T v⟫_ℂ + ⟪T w, S v⟫_ℂ - ⟪T v, S w⟫_ℂ) / 2 -
      Complex.I / 2 * (⟪S w, T w⟫_ℂ - ⟪T w, S w⟫_ℂ)) * Complex.I_sq

end LinearMap

namespace ContinuousLinearMap

/-- **The identity `⟪T x, ι y⟫ = ⟪ι x, T y⟫` is closed in `T`.** For a fixed continuous linear map
`ι : D →L[𝕜] H` and a pair `x, y : D`, the operators `T : D →L[𝕜] H` with
`⟪T x, ι y⟫ = ⟪ι x, T y⟫` form a closed subset of `D →L[𝕜] H`. -/
theorem isClosed_setOf_inner_apply_eq_inner_apply {D H : Type*} [AddCommGroup D]
    [TopologicalSpace D] [Module 𝕜 D] [ContinuousSMul 𝕜 D] [SeminormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (ι : D →L[𝕜] H) (x y : D) :
    IsClosed {T : D →L[𝕜] H | ⟪T x, ι y⟫_𝕜 = ⟪ι x, T y⟫_𝕜} :=
  isClosed_eq (by fun_prop) (by fun_prop)

/-- The symmetric bounded operators form a closed subset of `E →L[𝕜] E`. -/
theorem isClosed_setOf_isSymmetric :
    IsClosed {T : E →L[𝕜] E | (T : E →ₗ[𝕜] E).IsSymmetric} := by
  simp only [LinearMap.IsSymmetric, coe_coe, Set.ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_setOf_inner_apply_eq_inner_apply (.id 𝕜 E) x y

/-- **Limits preserve symmetry relative to a continuous linear map.** Fix a continuous linear map
`ι : D →L[𝕜] H` and `x y : D`. If operators `A s : D →L[𝕜] H` converge to `B` along a filter `l`
and satisfy `⟪A s x, ι y⟫ = ⟪ι x, A s y⟫` for `s` frequently along `l`, then `B` satisfies
`⟪B x, ι y⟫ = ⟪ι x, B y⟫`. -/
theorem inner_apply_eq_inner_apply_of_tendsto {α D H : Type*} [AddCommGroup D]
    [TopologicalSpace D] [Module 𝕜 D] [ContinuousSMul 𝕜 D] [SeminormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι : D →L[𝕜] H} {A : α → D →L[𝕜] H} {B : D →L[𝕜] H} {l : Filter α}
    {x y : D} (hA : Tendsto A l (𝓝 B))
    (hSymm : ∃ᶠ s in l, ⟪A s x, ι y⟫_𝕜 = ⟪ι x, A s y⟫_𝕜) :
    ⟪B x, ι y⟫_𝕜 = ⟪ι x, B y⟫_𝕜 :=
  (isClosed_setOf_inner_apply_eq_inner_apply ι x y).mem_of_frequently_of_tendsto hSymm hA

/-- **Negation preserves symmetry relative to a continuous linear map.** Fix a continuous linear
map `ι : D →L[𝕜] H` and `x y : D`. If `B : D →L[𝕜] H` satisfies `⟪B x, ι y⟫ = ⟪ι x, B y⟫`, then
so does `-B`. -/
theorem inner_neg_apply_eq_inner_neg_apply {D H : Type*} [AddCommGroup D] [TopologicalSpace D]
    [Module 𝕜 D] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ι B : D →L[𝕜] H}
    {x y : D} (hB : ⟪B x, ι y⟫_𝕜 = ⟪ι x, B y⟫_𝕜) : ⟪(-B) x, ι y⟫_𝕜 = ⟪ι x, (-B) y⟫_𝕜 := by
  simp only [neg_apply, inner_neg_left, inner_neg_right, hB]

end ContinuousLinearMap
