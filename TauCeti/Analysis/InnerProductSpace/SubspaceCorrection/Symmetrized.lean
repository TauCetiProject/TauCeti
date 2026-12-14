/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Symmetrization of a smoother

For a bounded operator `T` on a Hilbert space, a forward correction has error operator
`1 - T`. A forward correction followed by its adjoint correction has error operator
`(1 - T)† * (1 - T)`. The symmetrized correction is therefore `T + T† - T† * T`.

The factorization of its complementary operator relates the quadratic form of the symmetrized
correction to the decrease in squared error norm under a forward correction. This is the
algebraic identity used in the convergence theory of two-level subspace correction. In finite
dimension, strict contraction of the forward error operator is equivalent to positive
definiteness of the symmetrized correction.
The bound `ContinuousLinearMap.mul_norm_sq_le_re_inner_symmetrized` holds on any Hilbert space,
bounding the real quadratic form below by `(1 - ‖1 - T‖ ^ 2) * ‖x‖ ^ 2`.

## References

* J. Xu, L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  Theorem 4.1(a) and equations (4.5)–(4.7), p. 610.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), commit 609a366,
  `NASC/Multilevel.lean` (prior formalization of the related two-level identity).
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]

/-- The symmetrized smoother `T + T† - T† * T` on a Hilbert space. -/
noncomputable def symmetrized (T : V →L[𝕜] V) : V →L[𝕜] V :=
  T + adjoint T - adjoint T * T

/-- The defining operator formula for the symmetrized smoother. -/
theorem symmetrized_def (T : V →L[𝕜] V) :
    T.symmetrized = T + adjoint T - adjoint T * T :=
  (rfl)

/-- The value of the symmetrized smoother at a vector. -/
@[simp]
theorem symmetrized_apply (T : V →L[𝕜] V) (x : V) :
    T.symmetrized x = T x + adjoint T x - adjoint T (T x) := by
  simp [symmetrized_def]

/-- The error operator of a symmetrized smoother is the product of the adjoint of the
forward error operator and the forward error operator. -/
theorem one_sub_symmetrized (T : V →L[𝕜] V) :
    1 - T.symmetrized = adjoint (1 - T) * (1 - T) := by
  simp only [symmetrized_def, map_sub, adjoint_one, sub_mul, mul_sub, one_mul, mul_one]
  abel

/-- The symmetrized smoother is self-adjoint. -/
theorem isSelfAdjoint_symmetrized (T : V →L[𝕜] V) : IsSelfAdjoint T.symmetrized := by
  rw [symmetrized_def, ← star_eq_adjoint]
  exact (IsSelfAdjoint.add_star_self T).sub (IsSelfAdjoint.star_mul_self T)

/-- Taking the adjoint of a symmetrized smoother leaves it unchanged. -/
@[simp]
theorem adjoint_symmetrized (T : V →L[𝕜] V) : adjoint T.symmetrized = T.symmetrized :=
  isSelfAdjoint_iff'.mp T.isSelfAdjoint_symmetrized

/-- The symmetrized zero smoother is zero. -/
@[simp]
theorem symmetrized_zero : (0 : V →L[𝕜] V).symmetrized = 0 := by
  simp [symmetrized_def]

/-- The symmetrized identity smoother is the identity. -/
@[simp]
theorem symmetrized_one : (1 : V →L[𝕜] V).symmetrized = 1 := by
  simp [symmetrized_def]

/-- The quadratic form of the symmetrized smoother equals the decrease in squared norm
of a vector under the forward error operator. -/
theorem inner_symmetrized_apply (T : V →L[𝕜] V) (x : V) :
    ⟪T.symmetrized x, x⟫_𝕜 = (‖x‖ : 𝕜) ^ 2 - (‖(1 - T) x‖ : 𝕜) ^ 2 := by
  calc
    ⟪T.symmetrized x, x⟫_𝕜 = ⟪(1 - adjoint (1 - T) * (1 - T) : V →L[𝕜] V) x, x⟫_𝕜 := by
      rw [← T.one_sub_symmetrized, sub_sub_cancel]
    _ = _ := by
      simp only [sub_apply, inner_sub_left, mul_def, comp_apply, adjoint_inner_left,
        one_def, id_apply, inner_self_eq_norm_sq_to_K]

/-- The real quadratic form of the symmetrized smoother is the decrease in squared error norm. -/
theorem re_inner_symmetrized_apply (T : V →L[𝕜] V) (x : V) :
    RCLike.re ⟪T.symmetrized x, x⟫_𝕜 = ‖x‖ ^ 2 - ‖(1 - T) x‖ ^ 2 := by
  simp only [T.inner_symmetrized_apply, map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- A lower bound on the symmetrized smoother quadratic form in terms of the forward
error operator norm. -/
theorem mul_norm_sq_le_re_inner_symmetrized (T : V →L[𝕜] V) (v : V) :
    (1 - ‖1 - T‖ ^ 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪T.symmetrized v, v⟫_𝕜 := by
  rw [T.re_inner_symmetrized_apply]
  exact (1 - T).one_sub_opNorm_sq_mul_norm_sq_le v

omit [CompleteSpace V] in
/-- In a finite-dimensional real or complex inner product space, the forward error operator
of a smoother has norm strictly less than one if and only if the symmetrized smoother has
strictly positive quadratic form on every nonzero vector. -/
theorem norm_one_sub_lt_one_iff [FiniteDimensional 𝕜 V] (T : V →L[𝕜] V) :
    letI := FiniteDimensional.completeSpace 𝕜 V
    ‖1 - T‖ < 1 ↔ ∀ v ≠ 0, 0 < T.symmetrized.reApplyInnerSelf v := by
  let := FiniteDimensional.completeSpace 𝕜 V
  let := FiniteDimensional.proper_rclike 𝕜 𝕜
  rw [(1 - T).opNorm_lt_iff zero_lt_one]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  simp only [one_mul, reApplyInnerSelf_apply, inner_symmetrized_apply, map_sub,
    RCLike.re_ofReal_pow, sub_pos, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

open Module (finrank)

variable [FiniteDimensional 𝕜 V] {n : ℕ}

/-- Every eigenvalue of the symmetrized smoother is at most one, whether or not
the forward error operator is a contraction. -/
theorem eigenvalues_symmetrized_le_one (T : V →L[𝕜] V)
    (hn : finrank 𝕜 V = n) (k : Fin n) :
    T.isSelfAdjoint_symmetrized.isSymmetric.eigenvalues hn k ≤ 1 := by
  let hS := T.isSelfAdjoint_symmetrized.isSymmetric
  have h := T.re_inner_symmetrized_apply (hS.eigenvectorBasis hn k)
  rw [← coe_coe, hS.apply_eigenvectorBasis] at h
  simp only [inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re] at h
  linarith [sq_nonneg ‖(1 - T) (hS.eigenvectorBasis hn k)‖]

end ContinuousLinearMap
