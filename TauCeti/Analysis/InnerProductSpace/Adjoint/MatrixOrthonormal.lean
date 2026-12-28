/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Continuous endomorphisms as matrices in an orthonormal basis

An orthonormal basis `b` of a finite-dimensional inner product space `E` identifies the star algebra
`E →L[𝕜] E` with a matrix algebra. Mathlib has this for `E →ₗ[𝕜] E`
(`LinearMap.toMatrixOrthonormal`) and, for the standard basis of Euclidean space, for `E →L[𝕜] E`
(`Matrix.toEuclideanCLM`). On units it is an isomorphism `(E →L[𝕜] E)ˣ ≃ₜ* GL ι 𝕜` of topological
groups, which carries the isometries to the unitary matrices.

## Main definitions

* `ContinuousLinearMap.toMatrixOrthonormal b`: the star algebra isomorphism from `E →L[𝕜] E` to
  matrices.
* `ContinuousLinearMap.unitsToMatrixOrthonormal b`: the isomorphism of topological groups from
  `(E →L[𝕜] E)ˣ` to `GL ι 𝕜`.

## Main results

* `ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq`: an invertible operator is
  unitary exactly when it preserves the norm.
* `ContinuousLinearMap.unitsToMatrixOrthonormal_mem_unitarySubgroup_iff`: an invertible operator is
  unitary exactly when its matrix is.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An invertible operator on a Hilbert space is unitary exactly when it preserves the norm. -/
theorem mem_unitarySubgroup_iff_forall_norm_apply_eq [CompleteSpace E] {u : (E →L[𝕜] E)ˣ} :
    u ∈ unitarySubgroup (E →L[𝕜] E)ˣ ↔ ∀ v, ‖(u : E →L[𝕜] E) v‖ = ‖v‖ := by
  rw [mem_unitarySubgroup_iff, TauCeti.mem_unitary_units_iff]
  refine ⟨norm_map_of_mem_unitary, fun h ↦ ?_⟩
  have h1 : star (u : E →L[𝕜] E) * u = 1 := (norm_map_iff_adjoint_comp_self _).1 h
  have h2 : star (u : E →L[𝕜] E) = ↑u⁻¹ := Units.eq_inv_of_mul_eq_one_right h1
  exact Unitary.mem_iff.2 ⟨h1, by rw [h2, Units.mul_inv]⟩

variable [FiniteDimensional 𝕜 E] [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι 𝕜 E)

/-- The isomorphism of star algebras from the continuous endomorphisms of a finite-dimensional inner
product space to matrices given by an orthonormal basis. -/
def toMatrixOrthonormal : (E →L[𝕜] E) ≃⋆ₐ[𝕜] Matrix ι ι 𝕜 :=
  StarAlgEquiv.trans
    (StarAlgEquiv.symm
      { LinearMap.toContinuousLinearMap with
        map_mul' := fun _ _ ↦ rfl
        map_star' := LinearMap.adjoint_toContinuousLinearMap })
    (LinearMap.toMatrixOrthonormal b)

/-- The matrix of a continuous endomorphism is the matrix of the underlying linear map. -/
theorem toMatrixOrthonormal_eq (A : E →L[𝕜] E) :
    toMatrixOrthonormal b A = LinearMap.toMatrixOrthonormal b (A : E →ₗ[𝕜] E) := by
  rfl

/-- The entries of the matrix of `A` are `⟪b i, A (b j)⟫`. -/
@[simp]
theorem toMatrixOrthonormal_apply_apply (A : E →L[𝕜] E) (i j : ι) :
    toMatrixOrthonormal b A i j = inner 𝕜 (b i) (A (b j)) := by
  rw [toMatrixOrthonormal_eq, LinearMap.toMatrixOrthonormal_apply_apply, coe_coe]

theorem continuous_toMatrixOrthonormal : Continuous (toMatrixOrthonormal b) :=
  (toMatrixOrthonormal b).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

theorem continuous_toMatrixOrthonormal_symm : Continuous (toMatrixOrthonormal b).symm :=
  (toMatrixOrthonormal b).symm.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional

/-- The isomorphism of topological groups from the invertible operators on a finite-dimensional
inner product space to a general linear group given by an orthonormal basis. -/
def unitsToMatrixOrthonormal : (E →L[𝕜] E)ˣ ≃ₜ* Matrix.GeneralLinearGroup ι 𝕜 :=
  Units.mapContinuousMulEquiv
    { (toMatrixOrthonormal b : (E →L[𝕜] E) ≃* Matrix ι ι 𝕜) with
      continuous_toFun := continuous_toMatrixOrthonormal b
      continuous_invFun := continuous_toMatrixOrthonormal_symm b }

@[simp]
theorem val_unitsToMatrixOrthonormal_apply (u : (E →L[𝕜] E)ˣ) :
    (unitsToMatrixOrthonormal b u : Matrix ι ι 𝕜) = toMatrixOrthonormal b u := by
  rfl

@[simp]
theorem val_unitsToMatrixOrthonormal_symm_apply (g : Matrix.GeneralLinearGroup ι 𝕜) :
    ((unitsToMatrixOrthonormal b).symm g : E →L[𝕜] E) = (toMatrixOrthonormal b).symm g := by
  rfl

/-- The isomorphism from invertible operators to invertible matrices preserves the star. -/
theorem unitsToMatrixOrthonormal_star (u : (E →L[𝕜] E)ˣ) :
    unitsToMatrixOrthonormal b (star u) = star (unitsToMatrixOrthonormal b u) :=
  Units.ext <| by simp only [val_unitsToMatrixOrthonormal_apply, Units.coe_star, map_star]

/-- An invertible operator is unitary exactly when its matrix in an orthonormal basis is. -/
theorem unitsToMatrixOrthonormal_mem_unitarySubgroup_iff {u : (E →L[𝕜] E)ˣ} :
    unitsToMatrixOrthonormal b u ∈ unitarySubgroup (Matrix.GeneralLinearGroup ι 𝕜) ↔
      u ∈ unitarySubgroup (E →L[𝕜] E)ˣ := by
  simp only [mem_unitarySubgroup_iff, Unitary.mem_iff, ← unitsToMatrixOrthonormal_star, ← map_mul,
    map_eq_one_iff _ (unitsToMatrixOrthonormal b).injective]

end ContinuousLinearMap
