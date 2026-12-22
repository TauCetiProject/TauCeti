/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Nuclear.Maximizers

/-!
# The polar factor is the nearest isometric embedding in Frobenius norm

Let `A : E →ₗ[𝕜] F` be a linear map between finite-dimensional inner product spaces and `U_A` its
canonical polar factor `LinearMap.polarFactor`. For a linear isometry `V : E →ₗᵢ[𝕜] F`, expanding
the Frobenius seminorm through the real trace pairing gives

  `‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫`,

while `‖A - U_A‖_F² = ‖A‖_F² + rank A - 2 N₁(A)`, since `‖U_A‖_F² = rank A` and
`⟪U_A, A⟫ = N₁(A)`. Trace duality bounds `⟪V, A⟫ ≤ ‖V‖_op N₁(A) ≤ N₁(A)`, so
`‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry `V` and every `A`. Equality forces
`rank A = dim E`, so `A` is injective, and `⟪V, A⟫ = N₁(A)`, so `V ∘ |A| = A`; by uniqueness of
the isometric polar factorization, `V = U_A`. Thus for injective `A` the polar factor is the
unique isometric embedding nearest to `A`, and for non-injective `A` no isometric embedding is as
close to `A` as `U_A`.

Passing to adjoints gives the same statements for co-isometries `V` (`V ∘ V† = 1`), which is
the relevant form when `A` is surjective.

This is the rectangular, canonical-factor form of the nearest unitary matrix theorem
`Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le`. It is what makes the polar
factor the *orthogonalization* of `A` used by spectral steepest descent and its Newton–Schulz
approximations.

## Main results

* `LinearIsometry.sq_frobenius_toLinearMap`: `‖V‖_F² = dim E` for a linear isometry `V`.
* `LinearMap.sq_frobenius_sub_linearIsometry`: `‖A - V‖_F² = ‖A‖_F² + dim E - 2 ⟪V, A⟫`.
* `LinearMap.sq_frobenius_sub_polarFactor`: `‖A - U_A‖_F² = ‖A‖_F² + rank A - 2 N₁(A)`.
* `LinearMap.frobenius_sub_polarFactor_le`: `‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry
  `V`.
* `LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff`: a linear isometry is as close to
  `A` as `U_A` only when it is `U_A`.
* `LinearMap.frobenius_sub_polarFactor_le_of_comp_adjoint_eq_id`,
  `LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff_of_comp_adjoint_eq_id`: the same
  for co-isometries.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*, 2024,
  arXiv:2409.20325, Proposition 4.
* K. Fan and A. J. Hoffman, *Some metric inequalities in the space of matrices*, Proc. Amer.
  Math. Soc. 6 (1955), 111–116.
-/

public section

open LinearMap Module

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace TauCeti.UnitarilyInvariantSeminorm

omit [FiniteDimensional 𝕜 F] in
/-- The squared Frobenius seminorm of a linear isometry is the dimension of its source. -/
theorem _root_.LinearIsometry.sq_frobenius_toLinearMap (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F V.toLinearMap ^ 2 = finrank 𝕜 E := by
  rw [sq_frobenius_apply (stdOrthonormalBasis 𝕜 E)]
  simp

omit [FiniteDimensional 𝕜 F] in
/-- A linear isometry has operator norm at most one. -/
theorem _root_.LinearIsometry.opNorm_toLinearMap_le_one (V : E →ₗᵢ[𝕜] F) :
    opNorm 𝕜 E F V.toLinearMap ≤ 1 := by
  rw [opNorm_apply]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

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

/-- **The polar factor is a nearest isometric embedding** in Frobenius norm:
`‖A - U_A‖_F ≤ ‖A - V‖_F` for every linear isometry `V`. No hypothesis on `A` is needed; when
`A` is not injective, `U_A` is not itself an isometry and is strictly closer to `A` than every
isometry (`LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff`). -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le (A : E →ₗ[𝕜] F) (V : E →ₗᵢ[𝕜] F) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V.toLinearMap) := by
  refine (sq_le_sq₀ (apply_nonneg _ _) (apply_nonneg _ _)).mp (sub_nonneg.mp ?_)
  rw [sq_frobenius_sub_linearIsometry_sub_sq_frobenius_sub_polarFactor A V]
  have hr : (finrank 𝕜 (range A) : ℝ) ≤ finrank 𝕜 E := by exact_mod_cast A.finrank_range_le
  have ht : traceInner V.toLinearMap A ≤ nuclear 𝕜 E F A :=
    A.isGreatest_re_trace_adjoint_comp.2 ⟨_, V.opNorm_toLinearMap_le_one, (traceInner_def _ _).symm⟩
  linarith

/-- **Uniqueness of the nearest isometric embedding.** A linear isometry `V` is at least as close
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
  have hr : (finrank 𝕜 (range A) : ℝ) ≤ finrank 𝕜 E := by exact_mod_cast A.finrank_range_le
  have ht : traceInner V.toLinearMap A ≤ nuclear 𝕜 E F A :=
    A.isGreatest_re_trace_adjoint_comp.2 ⟨_, V.opNorm_toLinearMap_le_one, (traceInner_def _ _).symm⟩
  -- Both nonnegative terms of the excess vanish: `rank A = dim E` and `⟪V, A⟫ = N₁(A)`.
  have hrank : finrank 𝕜 (range A) = finrank 𝕜 E := by
    exact_mod_cast le_antisymm hr (by linarith)
  have htr : traceInner V.toLinearMap A = nuclear 𝕜 E F A := by linarith
  -- Full rank makes `A` injective.
  have hA : Function.Injective A := by
    have hker := A.finrank_range_add_finrank_ker
    rw [hrank, add_eq_left] at hker
    exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
  -- Attaining trace duality factors `A` through its modulus, so `V` is the polar isometry.
  have hcomp : V.toLinearMap ∘ₗ A.operatorAbs = A :=
    (re_trace_adjoint_comp_eq_nuclear_iff V.opNorm_toLinearMap_le_one).mp
      (by rwa [← traceInner_def])
  rw [eq_polarIsometry_of_comp_eq hA A.isPositive_operatorAbs V hcomp, polarIsometry_toLinearMap]

/-- **The polar factor is a nearest co-isometry** in Frobenius norm: `‖A - U_A‖_F ≤ ‖A - V‖_F`
for every `V` with `V ∘ V† = 1`. This is `LinearMap.frobenius_sub_polarFactor_le` for the
adjoints. -/
theorem _root_.LinearMap.frobenius_sub_polarFactor_le_of_comp_adjoint_eq_id (A : E →ₗ[𝕜] F)
    {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - A.polarFactor) ≤ frobenius 𝕜 E F (A - V) := by
  -- `V†` is an isometry, and the Frobenius seminorm is invariant under adjoints.
  obtain ⟨W, hW⟩ : ∃ W : F →ₗᵢ[𝕜] E, W.toLinearMap = V.adjoint :=
    ⟨V.adjoint.isometryOfInner fun x y ↦ by
      rw [adjoint_inner_left, ← comp_apply V V.adjoint, hV, id_apply],
      isometryOfInner_toLinearMap _ _⟩
  rw [← frobenius_adjoint (A - A.polarFactor), ← frobenius_adjoint (A - V),
    map_sub adjoint, map_sub adjoint, ← polarFactor_adjoint, ← hW]
  exact A.adjoint.frobenius_sub_polarFactor_le W

/-- **Uniqueness of the nearest co-isometry.** A map `V` with `V ∘ V† = 1` is at least as close
to `A` as the polar factor in Frobenius norm exactly when `V = U_A`. In particular `A` is then
surjective, and for surjective `A` the polar factor is the unique nearest co-isometry. -/
theorem _root_.LinearMap.frobenius_sub_le_frobenius_sub_polarFactor_iff_of_comp_adjoint_eq_id
    (A : E →ₗ[𝕜] F) {V : E →ₗ[𝕜] F} (hV : V ∘ₗ V.adjoint = LinearMap.id) :
    frobenius 𝕜 E F (A - V) ≤ frobenius 𝕜 E F (A - A.polarFactor) ↔ V = A.polarFactor := by
  -- `V†` is an isometry, and the Frobenius seminorm is invariant under adjoints.
  obtain ⟨W, hW⟩ : ∃ W : F →ₗᵢ[𝕜] E, W.toLinearMap = V.adjoint :=
    ⟨V.adjoint.isometryOfInner fun x y ↦ by
      rw [adjoint_inner_left, ← comp_apply V V.adjoint, hV, id_apply],
      isometryOfInner_toLinearMap _ _⟩
  rw [← frobenius_adjoint (A - V), ← frobenius_adjoint (A - A.polarFactor), map_sub adjoint,
    map_sub adjoint, ← adjoint.injective.eq_iff, ← polarFactor_adjoint, ← hW]
  exact A.adjoint.frobenius_sub_le_frobenius_sub_polarFactor_iff W

end TauCeti.UnitarilyInvariantSeminorm
