/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import Mathlib.LinearAlgebra.Center
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm

/-!
# Elementary inequalities for positive operators

For a positive operator `T` on a possibly infinite-dimensional Hilbert space and real `α > 0`,
`α • 1 + T` is invertible (`ContinuousLinearMap.IsPositive.isUnit_smul_one_add`), because
`re ⟪(α • 1 + T) x, x⟫ ≥ α ‖x‖²` bounds it below. This applies in particular to `T = X†X`,
which makes `(1 + X†X)⁻¹` available in formulas such as the orthogonal projection onto a
graph subspace.

The quadratic form of a positive endomorphism `A` controls its off-diagonal entries,
`2 re ⟪x, A y⟫ ≤ re ⟪x, A x⟫ + re ⟪y, A y⟫`
(`LinearMap.IsPositive.two_mul_re_inner_le`), and if `-K ≤ A ≤ K`, then
`2 |re ⟪x, A y⟫| ≤ re ⟪x, K x⟫ + re ⟪y, K y⟫`
(`LinearMap.two_mul_abs_re_inner_le_of_isPositive_add_of_isPositive_sub`).

A positive endomorphism with trace zero is zero (`LinearMap.IsPositive.trace_eq_zero_iff`), so
endomorphisms `S ≤ T` with the same trace are equal (`LinearMap.eq_of_le_of_trace_eq`); in
particular symmetric endomorphisms `S ≤ T` with the same eigenvalues are equal
(`LinearMap.IsSymmetric.eq_of_re_inner_le_of_eigenvalues_eq`).

An operator `D` between real or complex Hilbert spaces satisfies `D D† ≤ 1` in the Loewner
order exactly when it is a contraction (`ContinuousLinearMap.self_comp_adjoint_le_one_iff`), so
the defect operator `1 - D D†` of a contraction is positive.

Scaling a nonzero positive bounded operator preserves positivity iff the scalar is nonnegative
(`ContinuousLinearMap.IsPositive.isPositive_smul_iff`, `ContinuousLinearMap.smul_one_nonneg_iff`),
and left multiplication `a ↦ T * a` preserves the positive cone iff `T` is a nonnegative scalar
multiple of `1` (`ContinuousLinearMap.forall_nonneg_mul_nonneg_iff`).

If `0 ≤ D ≤ C` in the Loewner order then `‖D x‖² ≤ ‖C‖ re ⟪D x, x⟫`
(`ContinuousLinearMap.norm_apply_sq_le_of_nonneg_of_le`), obtained without square roots by
expanding `re ⟪D (c x - D x), c x - D x⟫ ≥ 0` with `c = ‖C‖`. Hence the operator norm is monotone
on positive operators (`ContinuousLinearMap.norm_le_norm_of_nonneg_of_le`), for real as well as
complex scalars, and an operator between `A` and `B` has norm at most `‖A‖ + ‖B - A‖`
(`ContinuousLinearMap.norm_le_norm_add_norm_sub_of_le_of_le`). Conjugating a positive operator
by a symmetric one keeps it positive (`ContinuousLinearMap.IsPositive.conj_of_isSymmetric`), with
no completeness assumption. Powers of a positive operator are positive
(`ContinuousLinearMap.IsPositive.pow`), and the powers of a positive contraction `0 ≤ T ≤ 1`
decrease (`ContinuousLinearMap.pow_le_pow_of_le_one`), because
`T - T²` is the positive sum `(1 - T) T (1 - T) + T (1 - T) T`. These inequalities drive Vigier's
monotone convergence theorem. Every operator `T ≤ 1` satisfies the operator Bernoulli
inequality `1 - (1 - T)ⁿ ≤ n • T` (`ContinuousLinearMap.one_sub_one_sub_pow_le_nsmul`).

Compressing a positive operator to `Kᗮ` keeps it positive
(`ContinuousLinearMap.one_sub_starProjection_mul_mul_nonneg`). An operator `B ≤ 1` whose range
lies in a closed subspace `K` satisfies
`B ≤ K.starProjection` (`ContinuousLinearMap.le_starProjection_of_range_le`), and conjugation by
an isometric isomorphism of Hilbert spaces is an order embedding
(`LinearIsometryEquiv.conjStarAlgEquiv_le_conjStarAlgEquiv_iff`).

A vector on which the quadratic form of a positive endomorphism vanishes lies in its kernel
(`LinearMap.IsPositive.apply_eq_zero_of_inner_map_self_eq_zero`), so the quadratic form is
strictly positive outside the kernel (`LinearMap.IsPositive.re_inner_pos_left_of_apply_ne_zero`).
For a symmetric endomorphism
`p` and a positive endomorphism `q`, the kernels of `p * q * p` and `q * p` agree
(`LinearMap.IsSymmetric.ker_mul_mul_of_isPositive`). In finite dimension an
endomorphism is strictly positive exactly when it is positive and injective
(`LinearMap.isStrictlyPositive_toContinuousLinearMap_iff`). Any left inverse of a positive
endomorphism in finite dimension is positive (`LinearMap.IsPositive.isPositive_of_comp_eq_id`),
and `Ring.inverse` preserves positivity on any inner product space
(`LinearMap.IsPositive.ringInverse`). For a positive endomorphism `W` and any linear map `X`,
`ker (X† ∘ₗ W ∘ₗ X) = ker (W ∘ₗ X)` (`LinearMap.IsPositive.ker_adjoint_comp_comp`), so for positive
injective `S`, the weighted Gram operator `X† ∘ₗ S⁻¹ ∘ₗ X` is a unit exactly when `X` is injective
(`LinearMap.IsPositive.isUnit_adjoint_comp_ringInverse_comp_iff`).
-/

public section

namespace LinearMap

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear map is positive exactly when its realification is positive for the
real part of the inner product. -/
@[simp]
theorem isPositive_restrictScalars_iff {T : E →ₗ[𝕜] E} :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    haveI := IsScalarTower.restrictScalars ℝ 𝕜 E
    (T.restrictScalars ℝ).IsPositive ↔ T.IsPositive := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have := IsScalarTower.restrictScalars ℝ 𝕜 E
  simp only [IsPositive, isSymmetric_restrictScalars_iff, coe_restrictScalars ℝ,
    RCLike.re_to_real, real_inner_eq_re_inner 𝕜]

/-- For a positive endomorphism `A`, `2 re ⟪x, A y⟫ ≤ re ⟪x, A x⟫ + re ⟪y, A y⟫`. -/
theorem IsPositive.two_mul_re_inner_le {A : E →ₗ[𝕜] E} (hA : A.IsPositive) (x y : E) :
    2 * RCLike.re ⟪x, A y⟫_𝕜 ≤ RCLike.re ⟪x, A x⟫_𝕜 + RCLike.re ⟪y, A y⟫_𝕜 := by
  have h := hA.re_inner_nonneg_right (x - y)
  have hsymm : RCLike.re ⟪y, A x⟫_𝕜 = RCLike.re ⟪x, A y⟫_𝕜 := by
    rw [← hA.isSymmetric x y, ← inner_conj_symm, RCLike.conj_re]
  simp only [map_sub, inner_sub_left, inner_sub_right] at h
  linarith

/-- If `K + A` and `K - A` are positive, the quadratic form of `K` controls the off-diagonal
entries of `A`: `2 |re ⟪x, A y⟫| ≤ re ⟪x, K x⟫ + re ⟪y, K y⟫`. In the Loewner order of bounded
operators, the hypothesis is `-K ≤ A ≤ K`. -/
theorem two_mul_abs_re_inner_le_of_isPositive_add_of_isPositive_sub {A K : E →ₗ[𝕜] E}
    (h₁ : (K + A).IsPositive) (h₂ : (K - A).IsPositive) (x y : E) :
    2 * |RCLike.re ⟪x, A y⟫_𝕜| ≤ RCLike.re ⟪x, K x⟫_𝕜 + RCLike.re ⟪y, K y⟫_𝕜 := by
  have a₁ := h₁.two_mul_re_inner_le x y
  have a₂ := h₁.two_mul_re_inner_le x (-y)
  have a₃ := h₂.two_mul_re_inner_le x y
  have a₄ := h₂.two_mul_re_inner_le x (-y)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_neg, inner_add_right, inner_sub_right,
    inner_neg_right, inner_neg_left, map_add, map_sub] at a₁ a₂ a₃ a₄
  rcases abs_cases (RCLike.re ⟪x, A y⟫_𝕜) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- A positive endomorphism of a finite-dimensional space has trace zero iff it is zero: its
eigenvalues are nonnegative and sum to the trace. -/
theorem IsPositive.trace_eq_zero_iff [FiniteDimensional 𝕜 E] {A : E →ₗ[𝕜] E}
    (hA : A.IsPositive) : A.trace 𝕜 E = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hsum : ∑ i, hA.isSymmetric.eigenvalues rfl i = 0 := by
    rw [← hA.isSymmetric.re_trace_eq_sum_eigenvalues rfl, h, map_zero]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hA.nonneg_eigenvalues rfl i).mp hsum
  exact (hA.isSymmetric.eigenvectorBasis rfl).toBasis.ext fun i ↦ by
    simp [hA.isSymmetric.apply_eigenvectorBasis, hzero]

/-- Two endomorphisms `S ≤ T` in the Loewner order of a finite-dimensional space with the same
trace are equal: `T - S` is positive with trace zero. -/
theorem eq_of_le_of_trace_eq [FiniteDimensional 𝕜 E] {S T : E →ₗ[𝕜] E} (hST : S ≤ T)
    (htr : S.trace 𝕜 E = T.trace 𝕜 E) : S = T :=
  (sub_eq_zero.mp ((le_def.mp hST).trace_eq_zero_iff.mp (by rw [map_sub, htr, sub_self]))).symm

/-- Two symmetric endomorphisms `S ≤ T` in the Loewner order of a finite-dimensional space with the
same sorted eigenvalues are equal, since they have the same trace. -/
theorem IsSymmetric.eq_of_re_inner_le_of_eigenvalues_eq [FiniteDimensional 𝕜 E]
    {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (hST : ∀ x, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜)
    (heq : hS.eigenvalues hn = hT.eigenvalues hn) : S = T :=
  eq_of_le_of_trace_eq ⟨hT.sub hS, fun x ↦ by simpa [inner_sub_left, sub_nonneg] using hST x⟩
    (by rw [hS.trace_eq_sum_eigenvalues hn, hT.trace_eq_sum_eigenvalues hn, heq])

/-- A vector on which the quadratic form of a positive operator vanishes is in its kernel. -/
theorem IsPositive.apply_eq_zero_of_inner_map_self_eq_zero {T : E →ₗ[𝕜] E} (hT : T.IsPositive)
    {x : E} (hx : ⟪T x, x⟫_𝕜 = 0) : T x = 0 := by
  -- The real part of `⟪T ·, ·⟫` is a positive semidefinite symmetric real bilinear form, so its
  -- radical consists of the vectors on which it vanishes.
  let _ := NormedSpace.restrictScalars ℝ 𝕜 E
  let B : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun u v ↦ RCLike.re ⟪T u, v⟫_𝕜)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left])
    (fun c u v ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c u, map_smul, inner_smul_left,
        RCLike.conj_ofReal, RCLike.re_ofReal_mul, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [inner_add_right, map_add])
    (fun c u v ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) c v, inner_smul_right, RCLike.re_ofReal_mul,
        smul_eq_mul])
  have hB : LinearMap.IsSymm B := LinearMap.isSymm_def.mpr fun u v ↦ by
    rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, RingHom.id_apply, hT.isSymmetric,
      ← inner_conj_symm, RCLike.conj_re]
  have hBx := (B.apply_apply_same_eq_zero_iff hT.re_inner_nonneg_left hB (x := x)).mp
    (by rw [LinearMap.mk₂_apply, hx, map_zero])
  -- Evaluate `B x = 0` at `T x`.
  have : RCLike.re ⟪T x, T x⟫_𝕜 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hBx) (T x)
  rwa [inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this

/-- The quadratic form of a positive operator is strictly positive at every vector outside its
kernel. -/
theorem IsPositive.re_inner_pos_left_of_apply_ne_zero {T : E →ₗ[𝕜] E} (hT : T.IsPositive) {x : E}
    (hx : T x ≠ 0) : 0 < RCLike.re ⟪T x, x⟫_𝕜 :=
  -- The quadratic form is real, so it vanishes with its real part.
  (hT.re_inner_nonneg_left x).lt_of_ne fun h ↦ hx <|
    hT.apply_eq_zero_of_inner_map_self_eq_zero <| by
      rw [← hT.isSymmetric.coe_re_inner_apply_self, ← h, RCLike.ofReal_zero]

/-- The kernel of a sum of positive maps is the intersection of their kernels. -/
theorem IsPositive.ker_add {p q : E →ₗ[𝕜] E} (hp : p.IsPositive) (hq : q.IsPositive) :
    (p + q).ker = p.ker ⊓ q.ker := by
  ext x
  simp only [mem_ker, LinearMap.add_apply, Submodule.mem_inf]
  refine ⟨fun h => ?_, fun ⟨a, b⟩ => by rw [a, b, add_zero]⟩
  have he := congrArg (fun y => RCLike.re ⟪y, x⟫_𝕜) h
  simp only [inner_add_left, map_add, inner_zero_left, map_zero] at he
  rw [add_eq_zero_iff_of_nonneg_left (hp.re_inner_nonneg_left x)
    (hq.re_inner_nonneg_left x)] at he
  exact ⟨Classical.byContradiction fun h => (hp.re_inner_pos_left_of_apply_ne_zero h).ne he.1.symm,
    Classical.byContradiction fun h => (hq.re_inner_pos_left_of_apply_ne_zero h).ne he.2.symm⟩

/-- In finite dimension, an endomorphism is strictly positive exactly when it is positive and
injective. -/
theorem isStrictlyPositive_toContinuousLinearMap_iff [FiniteDimensional 𝕜 E] {a : E →ₗ[𝕜] E} :
    IsStrictlyPositive (LinearMap.toContinuousLinearMap a) ↔
      a.IsPositive ∧ Function.Injective a := by
  have := FiniteDimensional.completeSpace 𝕜 E
  rw [IsStrictlyPositive.iff_of_unital, ContinuousLinearMap.nonneg_iff_isPositive,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff, ContinuousLinearMap.isUnit_iff_bijective,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap']
  exact and_congr Iff.rfl ⟨fun h ↦ h.1, fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩

/-- For symmetric `p` and positive `q`, left multiplication by `p` leaves the kernel of
`q * p` unchanged. -/
theorem IsSymmetric.ker_mul_mul_of_isPositive {p q : E →ₗ[𝕜] E}
    (hp : p.IsSymmetric) (hq : q.IsPositive) :
    (p * q * p).ker = (q * p).ker := by
  ext x
  simp only [mem_ker, _root_.mul_apply_eq_comp]
  refine ⟨fun h ↦ hq.apply_eq_zero_of_inner_map_self_eq_zero ?_, fun h ↦ by rw [h, map_zero]⟩
  rw [← hp, h, inner_zero_left]

/-- Any left inverse of a positive endomorphism on a finite-dimensional inner product space is
positive. -/
theorem IsPositive.isPositive_of_comp_eq_id [FiniteDimensional 𝕜 E] {S Sinv : E →ₗ[𝕜] E}
    (hS : S.IsPositive) (hSinv : Sinv ∘ₗ S = LinearMap.id) : Sinv.IsPositive :=
  LinearMap.IsPositive.toLinearMap_symm
    (T := LinearEquiv.ofLinearMap S Sinv ((LinearMap.comp_eq_id_comm 𝕜 E).mp hSinv) hSinv) hS

/-- The `Ring.inverse` of a positive endomorphism is positive, on any inner product space and
without assuming invertibility (since `Ring.inverse` vanishes on non-units). -/
theorem IsPositive.ringInverse {S : E →ₗ[𝕜] E} (hS : S.IsPositive) :
    (Ring.inverse S).IsPositive := by
  by_cases hu : IsUnit S
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact LinearMap.IsPositive.toLinearMap_symm
      (T := LinearEquiv.ofLinearMap (u : E →ₗ[𝕜] E) (↑u⁻¹ : E →ₗ[𝕜] E) u.mul_inv u.inv_mul) hS
  · rw [Ring.inverse_non_unit S hu]
    exact isPositive_zero

/-- For a positive endomorphism `W` and a linear map `X`, `X† ∘ₗ W ∘ₗ X` has the same kernel as
`W ∘ₗ X`. -/
theorem IsPositive.ker_adjoint_comp_comp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {W : E →ₗ[𝕜] E} (hW : W.IsPositive) (X : F →ₗ[𝕜] E) :
    LinearMap.ker (X.adjoint ∘ₗ W ∘ₗ X) = LinearMap.ker (W ∘ₗ X) := by
  ext x
  simp only [mem_ker, comp_apply]
  refine ⟨fun hx ↦ hW.apply_eq_zero_of_inner_map_self_eq_zero ?_, fun hx ↦ by rw [hx, map_zero]⟩
  rw [← adjoint_inner_left, hx, inner_zero_left]

/-- For positive injective `S` on a finite-dimensional space, the weighted Gram operator
`X† ∘ₗ S⁻¹ ∘ₗ X` is a unit in `Module.End 𝕜 F` iff `X` is injective. -/
theorem IsPositive.isUnit_adjoint_comp_ringInverse_comp_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    {S : E →ₗ[𝕜] E} (hS : S.IsPositive) (hS_inj : Function.Injective S) (X : F →ₗ[𝕜] E) :
    IsUnit (X.adjoint ∘ₗ Ring.inverse S ∘ₗ X) ↔ Function.Injective X := by
  have hunit : IsUnit S := (isUnit_iff_ker_eq_bot S).mpr (ker_eq_bot.mpr hS_inj)
  have hinv_inj : Function.Injective (Ring.inverse S : E →ₗ[𝕜] E) :=
    LinearMap.injective_of_comp_eq_id (Ring.inverse S) S (Ring.mul_inverse_cancel S hunit)
  rw [isUnit_iff_ker_eq_bot, hS.ringInverse.ker_adjoint_comp_comp,
    ker_comp_of_ker_eq_bot X (ker_eq_bot.mpr hinv_inj), ker_eq_bot]

end LinearMap

namespace ContinuousLinearMap

open scoped InnerProductSpace InnerProduct ComplexOrder

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Realification preserves and reflects positivity, even without completeness.
The real quadratic form is the real part of the original one. -/
@[simp]
theorem isPositive_restrictScalars_iff {T : E →L[𝕜] E} :
    letI := InnerProductSpace.rclikeToReal 𝕜 E
    (T.restrictScalars ℝ).IsPositive ↔ T.IsPositive := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  rw [← isPositive_toLinearMap_iff, coe_restrictScalars,
    LinearMap.isPositive_restrictScalars_iff, isPositive_toLinearMap_iff]

/-- Scaling a nonzero positive bounded operator by `α : 𝕜` preserves positivity if and only if
`0 ≤ α`. -/
theorem IsPositive.isPositive_smul_iff {T : E →L[𝕜] E} (hT : T.IsPositive) (hT' : T ≠ 0)
    {α : 𝕜} : (α • T).IsPositive ↔ 0 ≤ α :=
  (isPositive_toLinearMap_iff _).symm.trans <|
    hT.toLinearMap.isPositive_smul_iff (ContinuousLinearMap.coe_injective.ne hT')

/-- On a nontrivial inner product space, `c • 1` is nonnegative in the Loewner order if and only if
`0 ≤ c`. -/
@[simp]
theorem smul_one_nonneg_iff [Nontrivial E] {c : 𝕜} :
    0 ≤ c • (1 : E →L[𝕜] E) ↔ 0 ≤ c := by
  simpa only [nonneg_iff_isPositive] using
    isPositive_one.isPositive_smul_iff (E := E) (𝕜 := 𝕜) one_ne_zero (α := c)

/-- An operator bounded below by a nonnegative real multiple of `1` is positive. -/
theorem IsPositive.of_smul_one_le {c : ℝ} (hc : 0 ≤ c) {T : E →L[𝕜] E}
    (hT : (c : 𝕜) • (1 : E →L[𝕜] E) ≤ T) : T.IsPositive :=
  nonneg_iff_isPositive.mp <|
    (smul_nonneg (RCLike.ofReal_nonneg.mpr hc) (nonneg_iff_isPositive.mpr isPositive_one)).trans hT

/-- If `T ≤ b • 1` with `b ≤ 1`, then `1 - T` is positive. -/
theorem IsPositive.one_sub_of_le_smul_one {b : ℝ} (hb : b ≤ 1) {T : E →L[𝕜] E}
    (hT : T ≤ (b : 𝕜) • (1 : E →L[𝕜] E)) : (1 - T).IsPositive := by
  have h1 : (0 : E →L[𝕜] E) ≤ 1 := nonneg_iff_isPositive.mpr isPositive_one
  refine le_def.mp (hT.trans ?_)
  have hb' : (b : 𝕜) ≤ 1 := by
    simpa only [RCLike.ofReal_one] using (RCLike.ofReal_le_ofReal (K := 𝕜)).mpr hb
  simpa only [one_smul] using smul_le_smul_of_nonneg_right hb' h1

/-- A Loewner lower bound `c • 1 ≤ T` gives the quadratic-form lower bound
`c ‖v‖² ≤ Re ⟪T v, v⟫`. -/
theorem mul_norm_sq_le_re_inner_of_smul_one_le {c : ℝ} {T : E →L[𝕜] E}
    (hT : (c : 𝕜) • (1 : E →L[𝕜] E) ≤ T) (v : E) :
    c * ‖v‖ ^ 2 ≤ RCLike.re ⟪T v, v⟫_𝕜 := by
  simpa [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K] using
    (le_def.mp hT).re_inner_nonneg_left v

/-- A Loewner upper bound `T ≤ c • 1` gives the quadratic-form upper bound
`Re ⟪T v, v⟫ ≤ c ‖v‖²`. -/
theorem re_inner_le_mul_norm_sq_of_le_smul_one {c : ℝ} {T : E →L[𝕜] E}
    (hT : T ≤ (c : 𝕜) • (1 : E →L[𝕜] E)) (v : E) :
    RCLike.re ⟪T v, v⟫_𝕜 ≤ c * ‖v‖ ^ 2 := by
  simpa [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K] using
    (le_def.mp hT).re_inner_nonneg_left v

/-- Left multiplication `a ↦ T * a` on `E →L[𝕜] E` preserves the Loewner positive cone if and only
if `T = c • 1` for some nonnegative scalar `c : 𝕜`. -/
theorem forall_nonneg_mul_nonneg_iff {T : E →L[𝕜] E} :
    (∀ a : E →L[𝕜] E, 0 ≤ a → 0 ≤ T * a) ↔ ∃ c : 𝕜, 0 ≤ c ∧ T = c • 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases subsingleton_or_nontrivial E with hE | hE
    · exact ⟨0, le_rfl, Subsingleton.elim _ _⟩
    have hT0 : 0 ≤ T := by
      simpa only [mul_one] using h 1 (nonneg_iff_isPositive.mpr isPositive_one)
    have hT : T.IsPositive := nonneg_iff_isPositive.mp hT0
    have hdep (x : E) : ¬ LinearIndependent 𝕜 ![x, T.toLinearMap x] := by
      rw [LinearIndependent.pair_iff]
      intro hlin
      rcases eq_or_ne x 0 with rfl | hx
      · exact one_ne_zero (hlin 1 0 (by simp)).1
      let P : E →L[𝕜] E := InnerProductSpace.rankOne 𝕜 x x
      have hP : P.IsPositive := InnerProductSpace.isPositive_rankOne_self x
      have hTP : (T * P).IsPositive := nonneg_iff_isPositive.mp (h P (nonneg_iff_isPositive.mpr hP))
      have hcomm : T (P x) = P (T x) := ext_inner_right 𝕜 fun z => by
        calc ⟪T (P x), z⟫_𝕜 = ⟪(T * P) x, z⟫_𝕜 := rfl
          _ = ⟪x, (T * P) z⟫_𝕜 := hTP.isSymmetric x z
          _ = ⟪T x, P z⟫_𝕜 := (hT.isSymmetric x (P z)).symm
          _ = ⟪P (T x), z⟫_𝕜 := (hP.isSymmetric (T x) z).symm
      have hmul : ⟪x, x⟫_𝕜 • T x = ⟪x, T x⟫_𝕜 • x := by
        simpa [P, InnerProductSpace.rankOne_apply, map_smul] using hcomm
      have hcomb : (-⟪x, T x⟫_𝕜) • x + ⟪x, x⟫_𝕜 • T.toLinearMap x = 0 := by
        rw [neg_smul, neg_add_eq_zero]
        exact hmul.symm
      exact (inner_self_ne_zero (𝕜 := 𝕜)).mpr hx (hlin (-⟪x, T x⟫_𝕜) ⟪x, x⟫_𝕜 hcomb).2
    obtain ⟨c, hc⟩ := T.toLinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hdep
    have hT_eq : T = c • 1 := ContinuousLinearMap.coe_injective hc
    exact ⟨c, smul_one_nonneg_iff.mp (hT_eq ▸ hT0), hT_eq⟩
  · rintro ⟨c, hc, rfl⟩ a ha
    rw [smul_mul_assoc, one_mul]
    exact smul_nonneg hc ha

/-- A positive operator with norm at most `C` has real spectrum contained in `[0, C]`. -/
theorem IsPositive.spectrum_subset_Icc_of_norm_le [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {T : E →L[𝕜] E} (hT : T.IsPositive) {C : ℝ} (h : ‖T‖ ≤ C) :
    spectrum ℝ T ⊆ Set.Icc 0 C := by
  intro μ hμ
  constructor
  · exact spectrum_nonneg_of_nonneg (𝕜 := ℝ) hT.nonneg hμ
  · have hμ' : algebraMap ℝ 𝕜 μ ∈ spectrum 𝕜 T := spectrum.algebraMap_mem 𝕜 hμ
    have hnorm : |μ| ≤ ‖T‖ := by
      simpa only [RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, Real.norm_eq_abs] using
        spectrum.norm_le_norm_of_mem hμ'
    exact (le_abs_self μ).trans (hnorm.trans h)

/-- A positive operator dominated by `C` in the Loewner order satisfies
`‖D x‖² ≤ ‖C‖ re ⟪D x, x⟫`. -/
theorem norm_apply_sq_le_of_nonneg_of_le {D C : E →L[𝕜] E} (hD : 0 ≤ D) (hDC : D ≤ C)
    (x : E) : ‖D x‖ ^ 2 ≤ ‖C‖ * RCLike.re ⟪D x, x⟫_𝕜 := by
  have hpos := nonneg_iff_isPositive.mp hD
  have hle : ∀ z, RCLike.re ⟪D z, z⟫_𝕜 ≤ ‖C‖ * ‖z‖ ^ 2 := fun z => by
    have h1 := (le_def.mp hDC).re_inner_nonneg_left z
    have h2 := (re_inner_le_norm (𝕜 := 𝕜) (C z) z).trans
      (mul_le_mul_of_nonneg_right (C.le_opNorm z) (norm_nonneg z))
    simp only [sub_apply, inner_sub_left, map_sub, sub_nonneg] at h1
    nlinarith
  rcases (norm_nonneg C).eq_or_lt with hc | hc
  · have hC : C = 0 := norm_eq_zero.mp hc.symm
    subst hC
    simp [le_antisymm hDC hD]
  · have h1 := hpos.re_inner_nonneg_left ((‖C‖ : 𝕜) • x - D x)
    have h2 := hle (D x)
    have hDD : ⟪D (D x), x⟫_𝕜 = ⟪D x, D x⟫_𝕜 := hpos.isSymmetric (D x) x
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hDD, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re] at h1
    nlinarith

/-- On positive operators the operator norm is monotone for the Loewner order. -/
theorem norm_le_norm_of_nonneg_of_le {D C : E →L[𝕜] E} (hD : 0 ≤ D) (hDC : D ≤ C) :
    ‖D‖ ≤ ‖C‖ :=
  norm_le_of_norm_sq_le_mul_re_inner D (norm_nonneg C)
    (norm_apply_sq_le_of_nonneg_of_le hD hDC)

/-- An operator lying between `A` and `B` in the Loewner order has norm at most `‖A‖ + ‖B - A‖`. -/
theorem norm_le_norm_add_norm_sub_of_le_of_le {A S B : E →L[𝕜] E} (hAS : A ≤ S) (hSB : S ≤ B) :
    ‖S‖ ≤ ‖A‖ + ‖B - A‖ :=
  calc ‖S‖ ≤ ‖A‖ + ‖S - A‖ := norm_le_norm_add_norm_sub' S A
    _ ≤ ‖A‖ + ‖B - A‖ := by
      gcongr
      exact norm_le_norm_of_nonneg_of_le (sub_nonneg.2 hAS) (sub_le_sub_right hSB _)

/-- Rewrites `T ^ k * T * T ^ k` as a single power. -/
private theorem pow_mul_mul_pow (T : E →L[𝕜] E) (k : ℕ) :
    T ^ k * T * T ^ k = T ^ (2 * k + 1) := by
  rw [← pow_succ, ← pow_add]
  congr 1
  ring

/-- Conjugating a positive operator by a symmetric one gives a positive operator. Unlike
Mathlib's `ContinuousLinearMap.IsPositive.conj_adjoint`, this needs no completeness of `E`. -/
@[aesop safe apply]
theorem IsPositive.conj_of_isSymmetric {S A : E →L[𝕜] E} (hA : A.IsPositive)
    (hS : (S : E →ₗ[𝕜] E).IsSymmetric) : (S * A * S).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · calc ⟪S (A (S x)), y⟫_𝕜 = ⟪A (S x), S y⟫_𝕜 := hS _ _
      _ = ⟪S x, A (S y)⟫_𝕜 := hA.isSymmetric _ _
      _ = ⟪x, S (A (S y))⟫_𝕜 := hS _ _
  · rw [reApplyInnerSelf_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    rw [show ⟪S (A (S x)), x⟫_𝕜 = ⟪A (S x), S x⟫_𝕜 from hS _ _]
    exact hA.re_inner_nonneg_left (S x)

/-- The powers of a positive operator are symmetric. -/
private theorem isSymmetric_pow {T : E →L[𝕜] E} (hT : T.IsPositive) (k : ℕ) :
    ((T ^ k : E →L[𝕜] E) : E →ₗ[𝕜] E).IsSymmetric :=
  toLinearMap_pow T k ▸ hT.isSymmetric.pow k

/-- The powers of a positive contraction decrease in the Loewner order, one step at a time. -/
private theorem pow_succ_le_pow {T : E →L[𝕜] E} (h0 : 0 ≤ T) (h1 : T ≤ 1) (n : ℕ) :
    T ^ (n + 1) ≤ T ^ n := by
  have hT := nonneg_iff_isPositive.mp h0
  have hsa : (T : E →ₗ[𝕜] E).IsSymmetric := hT.isSymmetric
  have h1' : (1 - T).IsPositive := le_def.mp h1
  rw [le_def]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : T ^ (2 * k) - T ^ (2 * k + 1) = T ^ k * (1 - T) * T ^ k := by
      rw [mul_sub, sub_mul, mul_one, ← pow_add, pow_mul_mul_pow, two_mul]
    rw [h]
    exact h1'.conj_of_isSymmetric (isSymmetric_pow hT k)
  · -- `T - T² = (1 - T) T (1 - T) + T (1 - T) T` is positive.
    have hTT : (T - T * T).IsPositive := by
      have h : T - T * T = (1 - T) * T * (1 - T) + T * (1 - T) * T := by noncomm_ring
      rw [h]
      exact (hT.conj_of_isSymmetric h1'.isSymmetric).add (h1'.conj_of_isSymmetric hsa)
    have h : T ^ (2 * k + 1) - T ^ (2 * k + 1 + 1) = T ^ k * (T - T * T) * T ^ k := by
      have h2 : T ^ k * (T * T) * T ^ k = T ^ (2 * k + 1 + 1) := by
        rw [← mul_assoc, ← pow_succ, ← pow_succ, ← pow_add]
        congr 1
        ring
      rw [mul_sub, sub_mul, pow_mul_mul_pow, h2]
    rw [h]
    exact hTT.conj_of_isSymmetric (isSymmetric_pow hT k)

/-- The powers of a positive operator are positive. -/
@[aesop safe apply]
theorem IsPositive.pow {T : E →L[𝕜] E} (hT : T.IsPositive) (n : ℕ) : (T ^ n).IsPositive := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa [← pow_add, ← two_mul] using isPositive_one.conj_of_isSymmetric (isSymmetric_pow hT k)
  · rw [← pow_mul_mul_pow]
    exact hT.conj_of_isSymmetric (isSymmetric_pow hT k)

/-- The powers of a positive contraction `0 ≤ T ≤ 1` decrease in the Loewner order. -/
theorem pow_le_pow_of_le_one {T : E →L[𝕜] E} (h0 : 0 ≤ T) (h1 : T ≤ 1) {m n : ℕ}
    (hmn : m ≤ n) : T ^ n ≤ T ^ m :=
  antitone_nat_of_succ_le (pow_succ_le_pow h0 h1) hmn

/-- **Operator Bernoulli inequality.** An operator `T ≤ 1` satisfies `1 - (1 - T)ⁿ ≤ n • T`:
with the positive operator `S = 1 - T`, the difference `n • T - (1 - Sⁿ)` is the sum over `i < n`
of `T - T Sⁱ = ∑ j < i, T Sʲ T`, a sum of positive operators since `T = 1 - S` is symmetric. -/
theorem one_sub_one_sub_pow_le_nsmul {T : E →L[𝕜] E} (h1 : T ≤ 1) (n : ℕ) :
    1 - (1 - T) ^ n ≤ n • T := by
  have hS : (1 - T).IsPositive := le_def.mp h1
  have hT : (T : E →ₗ[𝕜] E).IsSymmetric := fun x y ↦ by
    simpa [inner_sub_left, inner_sub_right] using hS.isSymmetric x y
  have hterm (i : ℕ) : T - T * (1 - T) ^ i = ∑ j ∈ Finset.range i, T * (1 - T) ^ j * T := by
    have h := geom_sum_mul_neg (1 - T) i
    rw [sub_sub_cancel] at h
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, h, mul_sub, mul_one]
  have hdiff : n • T - (1 - (1 - T) ^ n) = ∑ i ∈ Finset.range n, (T - T * (1 - T) ^ i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      ← mul_neg_geom_sum, sub_sub_cancel]
  rw [le_def, hdiff]
  refine isPositive_sum _ fun i _ ↦ ?_
  rw [hterm]
  exact isPositive_sum _ fun j _ ↦ (hS.pow j).conj_of_isSymmetric hT

/-- Compressing a positive operator to the orthogonal complement of a subspace `K` keeps it
positive: `0 ≤ (1 - P) R (1 - P)` for `P = K.starProjection`. -/
theorem one_sub_starProjection_mul_mul_nonneg (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    {R : E →L[𝕜] E} (hR0 : 0 ≤ R) :
    0 ≤ (1 - K.starProjection) * R * (1 - K.starProjection) := by
  rw [nonneg_iff_isPositive, ← Submodule.starProjection_orthogonal' K]
  simpa only [← mul_def, mul_assoc] using
    (nonneg_iff_isPositive.1 hR0).conj_starProjection Kᗮ

variable [CompleteSpace E]

/-- On a complete space, `α • 1 + T` is invertible for every positive operator `T` and
real `α > 0`, since its quadratic form is bounded below by `α ‖x‖²`. -/
theorem IsPositive.isUnit_smul_one_add {T : E →L[𝕜] E} (hT : T.IsPositive) {α : ℝ}
    (hα : 0 < α) : IsUnit ((α : 𝕜) • 1 + T) := by
  refine isUnit_of_forall_le_norm_inner_map _ (c := ⟨α, hα.le⟩) hα fun x => ?_
  calc ‖x‖ ^ 2 * α ≤ RCLike.re ⟪((α : 𝕜) • 1 + T) x, x⟫_𝕜 := by
        simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
          inner_smul_left, inner_self_eq_norm_sq_to_K, map_add,
          RCLike.conj_ofReal, RCLike.re_ofReal_mul, RCLike.re_ofReal_pow]
        linarith [hT.re_inner_nonneg_left x]
    _ ≤ ‖⟪((α : 𝕜) • 1 + T) x, x⟫_𝕜‖ := RCLike.re_le_norm _

/-- On a complete space, `1 + T` is invertible for every positive operator `T`. For instance
`1 + X†X` is invertible, by `ContinuousLinearMap.isPositive_adjoint_comp_self`. -/
theorem IsPositive.isUnit_one_add {T : E →L[𝕜] E} (hT : T.IsPositive) : IsUnit (1 + T) := by
  simpa using hT.isUnit_smul_one_add zero_lt_one

/-- An operator `B ≤ 1` whose range lies in a closed subspace `K` is dominated by the orthogonal
projection onto `K`. -/
theorem le_starProjection_of_range_le {B : E →L[𝕜] E} (hB1 : B ≤ 1) (K : Submodule 𝕜 E)
    [K.HasOrthogonalProjection] (hBK : LinearMap.range (B : E →ₗ[𝕜] E) ≤ K) :
    B ≤ K.starProjection := by
  -- `B = P B P` for `P = K.starProjection`, so `P - B = P (1 - B) P` is positive.
  have hB : IsSelfAdjoint B := by
    simpa using (IsSelfAdjoint.one (E →L[𝕜] E)).sub (le_def.1 hB1).isSelfAdjoint
  have hPB : K.starProjection * B = B :=
    ext fun x ↦ K.starProjection_eq_self_iff.2 (hBK ⟨x, rfl⟩)
  have hBP : B * K.starProjection = B := by
    simpa [hB.star_eq, isStarProjection_starProjection.isSelfAdjoint.star_eq] using
      congrArg star hPB
  have hP : K.starProjection * K.starProjection = K.starProjection :=
    isStarProjection_starProjection.isIdempotentElem.eq
  rw [le_def]
  convert (le_def.1 hB1).conj_starProjection K using 1
  simp only [← mul_def, mul_sub, sub_mul, one_mul, hBP, hPB, hP]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator `D` composed with its adjoint is bounded above by the identity in the Loewner
order exactly when `D` is a contraction, `‖D‖ ≤ 1`; that is, the defect operator `1 - D D†` is
positive exactly for contractions. -/
theorem self_comp_adjoint_le_one_iff (D : F →L[𝕜] E) : D ∘L D.adjoint ≤ 1 ↔ ‖D‖ ≤ 1 := by
  have hsa : IsSelfAdjoint (1 - D ∘L D.adjoint) :=
    (IsSelfAdjoint.one _).sub (isPositive_self_comp_adjoint D).isSelfAdjoint
  have hquad (z : E) :
      (1 - D ∘L D.adjoint).reApplyInnerSelf z = ‖z‖ ^ 2 - ‖D.adjoint z‖ ^ 2 := by
    simp only [reApplyInnerSelf, sub_apply, one_apply_eq_self, inner_sub_left, comp_apply,
      ← D.adjoint_inner_right, map_sub, inner_self_eq_norm_sq]
  rw [le_def, isPositive_def', and_iff_right hsa, ← LinearIsometryEquiv.norm_map adjoint D,
    opNorm_le_iff zero_le_one]
  refine forall_congr' fun z ↦ ?_
  rw [hquad, sub_nonneg, one_mul, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

end ContinuousLinearMap

namespace LinearIsometryEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Conjugation by a linear isometric equivalence of Hilbert spaces is an order embedding for the
Loewner order. Over `ℂ` or `ℝ` this is an instance of `map_le_map_iff`, since the operators then
form a `StarOrderedRing`; for a general `RCLike` field no such instance is synthesized (it needs an
`Algebra ℝ (E →L[𝕜] E)` structure), and this statement covers that case. -/
@[simp]
theorem conjStarAlgEquiv_le_conjStarAlgEquiv_iff (e : E ≃ₗᵢ[𝕜] F) {A B : E →L[𝕜] E} :
    e.conjStarAlgEquiv A ≤ e.conjStarAlgEquiv B ↔ A ≤ B := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.le_def, ← _root_.map_sub,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff,
    ← ContinuousLinearMap.isPositive_toLinearMap_iff, conjStarAlgEquiv_apply]
  exact LinearMap.isPositive_linearIsometryEquiv_conj_iff e

end LinearIsometryEquiv
