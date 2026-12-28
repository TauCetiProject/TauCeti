/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers

/-!
# The polar factor and the nearest isometric embedding in Frobenius norm

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces and `U_A` its
canonical polar factor `LinearMap.polarFactor`. For a linear isometry `V : E →ₗᵢ[𝕜] F`, expanding
the Frobenius seminorm through the real trace pairing gives

  `‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫`,

while `‖A - U_A‖_F² = ‖A‖_F² + rank A - 2 N₁(A)`, since `‖U_A‖_F² = rank A` and
`⟪U_A, A⟫ = N₁(A)`. Trace duality bounds `⟪V, A⟫ ≤ ‖V‖_op N₁(A) ≤ N₁(A)`, so
`‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry `V` and every `A`. Equality forces
`dim E ≤ rank A` and `⟪V, A⟫ = N₁(A)`. Then `V` attains trace duality with
`‖V‖_F² = dim E ≤ rank A = ‖U_A‖_F²`, and every such maximizer other than `U_A` has strictly
larger Frobenius seminorm, so `V = U_A`. Thus for injective `A`, `U_A` is an isometric
embedding and the unique one nearest to `A`; for non-injective `A`, `U_A` is not an isometric
embedding and every isometric embedding is strictly farther from `A`.

Passing to adjoints gives the same statements for co-isometries `V` (`V ∘ V† = 1`); for
surjective `A` the polar factor is the unique nearest co-isometry.

This is the rectangular, canonical-factor form of the nearest unitary matrix theorem
`Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le`. It is what makes the polar
factor the *orthogonalization* of `A` used by spectral steepest descent and its Newton–Schulz
approximations.

## Main results

* `LinearMap.sq_frobenius_sub_linearIsometry`: `‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫`.
* `LinearMap.sq_frobenius_sub_polarFactor`: `‖A - U_A‖_F² = ‖A‖_F² + rank A - 2 N₁(A)`.
* `LinearMap.frobenius_sub_polarFactor_le`: `‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry
  `V`.
* `LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff`: a linear isometry is as close to
  `A` as `U_A` only when it is `U_A`, so for injective `A` the polar factor is the unique nearest
  isometric embedding.
* `LinearMap.frobenius_sub_polarFactor_le_of_comp_adjoint_eq_id`,
  `LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff_of_comp_adjoint_eq_id`: the same
  for co-isometries.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Proposition 4.
* K. Fan and A. J. Hoffman, *Some metric inequalities in the space of matrices*, Proc. Amer.
  Math. Soc. 6 (1955), 111–116.
* A prior formalization for invertible square real matrices, in singular value decomposition
  coordinates, is in lean4-mlir (https://github.com/brettkoonce/lean4-mlir,
  `LeanMlir/Proofs/Foundation/Muon/Geometry.lean`, BSD-3 licensed).
-/

public section

open LinearMap Module

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace TauCeti.UnitarilyInvariantSeminorm

/-- **The Frobenius distance to a linear isometry**:
`‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫`. -/
theorem _root_.LinearMap.sq_frobenius_sub_linearIsometry (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) ^ 2 =
      frobenius 𝕜 E F A ^ 2 + finrank 𝕜 E - 2 * traceInner V.toLinearMap A := by
  rw [← V.sq_frobenius_toLinearMap]
  simp only [← traceInner_self_eq_sq_frobenius, traceInner_sub_left, traceInner_sub_right,
    traceInner_comm A V.toLinearMap]
  ring

/-- **The Frobenius distance to the polar factor**:
`‖A - U_A‖_F² = ‖A‖_F² + rank A - 2 N₁(A)`. -/
theorem _root_.LinearMap.sq_frobenius_sub_polarFactor (A : E →ₗ[𝕜] F) :
    frobenius 𝕜 E F (A - A.polarFactor) ^ 2 =
      frobenius 𝕜 E F A ^ 2 + finrank 𝕜 (range A) - 2 * nuclear 𝕜 E F A := by
  rw [← A.sq_frobenius_polarFactor, ← A.traceInner_polarFactor_left]
  simp only [← traceInner_self_eq_sq_frobenius, traceInner_sub_left, traceInner_sub_right,
    traceInner_comm A A.polarFactor]
  ring

/-- The excess of the squared Frobenius distance from `A` to a linear isometry `V` over that to
the polar factor is `(dim E - rank A) + 2 (N₁(A) - ⟪V, A⟫)`, a sum of two nonnegative terms. -/
private theorem sq_frobenius_sub_linearIsometry_sub_sq_frobenius_sub_polarFactor
    (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) ^ 2 - frobenius 𝕜 E F (A - A.polarFactor) ^ 2 =
      ((finrank 𝕜 E : ℝ) - finrank 𝕜 (range A)) +
        2 * (nuclear 𝕜 E F A - traceInner V.toLinearMap A) := by
  rw [A.sq_frobenius_sub_linearIsometry V, A.sq_frobenius_sub_polarFactor]
  ring

/-- Both terms of the excess are nonnegative: `rank A ≤ dim E`, and `⟪V, A⟫ ≤ N₁(A)` by trace
duality. The operator-norm bound is Mathlib's `LinearIsometry.norm_toContinuousLinearMap_le`,
as `toContinuousLinearMap V.toLinearMap` is `V.toContinuousLinearMap` by definition. -/
private theorem finrank_range_le_and_traceInner_linearIsometry_le_nuclear
    (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    (finrank 𝕜 (range A) : ℝ) ≤ finrank 𝕜 E ∧ traceInner V.toLinearMap A ≤ nuclear 𝕜 E F A :=
  ⟨by exact_mod_cast A.finrank_range_le,
    A.isGreatest_re_trace_adjoint_comp.2
      ⟨_, (opNorm_apply _).trans_le V.norm_toContinuousLinearMap_le, (traceInner_def _ _).symm⟩⟩

/-- **No isometric embedding is closer to `A` than the polar factor** in Frobenius norm:
`‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry `V`. No hypothesis on `A` is needed. For
injective `A`, `U_A` is an isometric embedding, hence a nearest one; when `A` is not injective,
`U_A` is not itself an isometry and is strictly closer to `A` than every isometry
(`LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff`). -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V.toLinearMap) := by
  refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp (sub_nonneg.mp ?_)
  rw [sq_frobenius_sub_linearIsometry_sub_sq_frobenius_sub_polarFactor A V]
  obtain ⟨hr, ht⟩ := finrank_range_le_and_traceInner_linearIsometry_le_nuclear A V
  linarith

/-- **Equality case of the nearest-isometry bound.** A linear isometry `V` is at least as close
to `A` as the polar factor in Frobenius norm exactly when `V = U_A`. In particular `A` is then
injective, and for injective `A` the polar factor is the unique nearest isometric embedding. -/
theorem _root_.LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff (A : E →ₗ[𝕜] F)
    (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - V.toLinearMap) ≤ frobenius 𝕜 E F (A - A.polarFactor) ↔
      V.toLinearMap = A.polarFactor := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := sq_frobenius_sub_linearIsometry_sub_sq_frobenius_sub_polarFactor A V
  have hle : frobenius 𝕜 E F (A - V.toLinearMap) ^ 2 ≤
      frobenius 𝕜 E F (A - A.polarFactor) ^ 2 := pow_le_pow_left₀ (apply_nonneg _ _) h 2
  obtain ⟨hr, ht⟩ := finrank_range_le_and_traceInner_linearIsometry_le_nuclear A V
  -- Both nonnegative terms of the excess vanish, so `⟪V, A⟫ = N₁(A)` and `dim E ≤ rank A`.
  have htr : traceInner V.toLinearMap A = nuclear 𝕜 E F A := by linarith
  -- A trace-duality maximizer other than `U_A` has `‖U_A‖_F² < ‖V‖_F²`, i.e. `rank A < dim E`.
  by_contra hne
  -- `‖V‖_op ≤ 1` is read off Mathlib's bound for `V.toContinuousLinearMap`, as in the helper above.
  have hlt := (sq_lt_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mpr
    (frobenius_polarFactor_lt_of_re_trace_adjoint_comp_eq_nuclear
      ((opNorm_apply _).trans_le V.norm_toContinuousLinearMap_le)
      (by rwa [← traceInner_def]) hne)
  rw [A.sq_frobenius_polarFactor, V.sq_frobenius_toLinearMap] at hlt
  linarith

/-- **No co-isometry is closer to `A` than the polar factor** in Frobenius norm:
`‖A - U_A‖_F ≤ ‖A - V‖_F` for every `V` with `V ∘ V† = 1`; for surjective `A`, `U_A` is a
co-isometry, hence a nearest one. This is `LinearMap.frobenius_sub_polarFactor_le` for the
adjoints. -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le_of_comp_adjoint_eq_id (A : E →ₗ[𝕜] F)
    {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V) := by
  -- `V†` is an isometry, and the Frobenius seminorm is invariant under adjoints.
  rw [← frobenius_adjoint (A - A.polarFactor), ← frobenius_adjoint (A - V),
    map_sub adjoint, map_sub adjoint, ← polarFactor_adjoint,
    ← adjointIsometryOfCompAdjointEqId_toLinearMap hV]
  exact A.adjoint.frobenius_sub_polarFactor_le _

/-- **Equality case of the nearest co-isometry bound.** A map `V` with `V ∘ V† = 1` is at least
as close to `A` as the polar factor in Frobenius norm exactly when `V = U_A`. In particular `A` is
then surjective, and for surjective `A` the polar factor is the unique nearest co-isometry. -/
theorem _root_.LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff_of_comp_adjoint_eq_id
    (A : E →ₗ[𝕜] F) {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - V) ≤ frobenius 𝕜 E F (A - A.polarFactor) ↔ V = A.polarFactor := by
  -- `V†` is an isometry, and the Frobenius seminorm is invariant under adjoints.
  rw [← frobenius_adjoint (A - V), ← frobenius_adjoint (A - A.polarFactor), map_sub adjoint,
    map_sub adjoint, ← adjoint.injective.eq_iff, ← polarFactor_adjoint,
    ← adjointIsometryOfCompAdjointEqId_toLinearMap hV]
  exact A.adjoint.frobenius_sub_le_frobenius_sub_polarFactor_iff _

end TauCeti.UnitarilyInvariantSeminorm
