/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Cartan.Basis
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Adjoint.Basic

/-!
# The adjoint action of `Sp(2n, ℝ)` as matrices

The real symplectic group `G = Sp(2n, ℝ)` (`TauCeti.GLSymplectic l ℝ`, with `n = card l`) acts on
its Lie algebra `sp l ℝ` by `Ad(A) X = A X A⁻¹` (`TauCeti.GLSymplectic.adjointAction`). This file
writes this action as matrices in the basis `LieAlgebra.Symplectic.cartanBasis` of `sp l ℝ`, which
is orthonormal for the Cartan metric `⟪X, Y⟫ = -κ(X, θ Y) = (2 n + 2) trace (X Yᵀ)`. The resulting
homomorphism `TauCeti.GLSymplectic.adjointMatrix : G →* GL(N, ℝ)`, `N = dim sp l ℝ`, has the
kernel of `Ad`, the subgroup `{±1}` (`TauCeti.GLSymplectic.ker_adjointMatrix`). Since the
Cartan-adjoint of `Ad(A)` is `Ad(Aᵀ)` (`TauCeti.GLSymplectic.isAdjointPair_adjointAction`), the
transpose of the matrix of `Ad(A)` is the matrix of `Ad(Aᵀ)`
(`TauCeti.GLSymplectic.transpose_coe_adjointMatrix`), so the image `Ad(G)` is stable under the
transpose, and the matrix of `Ad(A)` is orthogonal exactly when `A` is. So the orthogonal elements
of `Ad(G)` are the adjoint matrices of `Sp(2n, ℝ) ∩ O(2n)`
(`TauCeti.GLSymplectic.range_adjointMatrix_inf_unitarySubgroup`).

## Main definitions

* `TauCeti.GLSymplectic.adjointMatrix l`: the adjoint action `Ad : Sp(2n, ℝ) →* GL(N, ℝ)` in the
  Cartan-orthonormal basis.

## Main results

* `TauCeti.GLSymplectic.ker_adjointMatrix`: the kernel of `adjointMatrix` is the kernel of `Ad`.
* `TauCeti.GLSymplectic.transpose_coe_adjointMatrix`: `Ad(A)ᵀ = Ad(Aᵀ)`.
* `TauCeti.GLSymplectic.adjointMatrix_mem_GLOrthogonal_iff`: the matrix of `Ad(A)` is orthogonal
  exactly when `A` is.
* `TauCeti.GLSymplectic.star_mem_range_adjointMatrix`: `Ad(Sp(2n, ℝ))` is transpose stable.
* `TauCeti.GLSymplectic.range_adjointMatrix_inf_unitarySubgroup`: the orthogonal matrices of
  `Ad(Sp(2n, ℝ))` are the adjoint matrices of `Sp(2n, ℝ) ∩ O(2n)`, the realified unitary group.
-/

public section

noncomputable section

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

open LieAlgebra.Symplectic (sp cartanBasis toMatrix₂_cartanBasis)

variable (l) in
/-- **The adjoint action of `Sp(2n, ℝ)` as matrices**: `A ↦ Ad(A)`, `Ad(A) X = A X A⁻¹`, written
in the Cartan-orthonormal basis `LieAlgebra.Symplectic.cartanBasis` of `sp l ℝ`. -/
def adjointMatrix : GLSymplectic l ℝ →* GL (Fin (finrank ℝ (sp l ℝ))) ℝ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (cartanBasis l)).toRingEquiv.toMonoidHom).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (sp l ℝ)).symm.toMonoidHom.comp
      (adjointAction l ℝ))

/-- The matrix of `adjointMatrix l A` is the matrix of `Ad(A)` in `cartanBasis`. -/
theorem coe_adjointMatrix (A : GLSymplectic l ℝ) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      LinearMap.toMatrix (cartanBasis l) (cartanBasis l) (adjointAction l ℝ A) :=
  (rfl)

/-- The entries of `adjointMatrix l A` are the Cartan-metric pairings
`⟪Ad(A) (b j), b i⟫` with the basis vectors. -/
theorem coe_adjointMatrix_apply (A : GLSymplectic l ℝ) (i j : Fin (finrank ℝ (sp l ℝ))) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) i j =
      (LieAlgebra.Symplectic.cartanInvolution l ℝ).twistedKillingForm
        (adjointAction l ℝ A (cartanBasis l j)) (cartanBasis l i) := by
  rw [coe_adjointMatrix, LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis toMatrix₂_cartanBasis,
    LinearEquiv.coe_toLinearMap]

/-- The kernel of `adjointMatrix` is the kernel of the adjoint action, the matrices `c • 1` with
`c ^ 2 = 1` (`TauCeti.GLSymplectic.mem_ker_adjointAction_iff`). -/
@[simp]
theorem ker_adjointMatrix : (adjointMatrix l).ker = (adjointAction l ℝ).ker := by
  ext A
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, coe_adjointMatrix, Units.val_one,
    ← LinearMap.toMatrix_one (cartanBasis l), (LinearMap.toMatrix _ _).injective.eq_iff,
    LinearMap.ext_iff, LinearEquiv.ext_iff]
  simp

/-- **The adjoint matrices are transpose stable**: the transpose of the matrix of `Ad(A)` in the
Cartan-orthonormal basis is the matrix of `Ad(Aᵀ)`, where `Aᵀ = (θ A)⁻¹`. -/
theorem transpose_coe_adjointMatrix (A : GLSymplectic l ℝ) :
    (adjointMatrix l A : Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ)ᵀ =
      (adjointMatrix l (GLSymplectic.cartanInvolution A)⁻¹ :
        Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ) := by
  rw [coe_adjointMatrix, coe_adjointMatrix]
  exact (isAdjointPair_adjointAction A).transpose_toMatrix toMatrix₂_cartanBasis

/-- **`Ad(A)` is orthogonal exactly when `A` is.** The matrix of `Ad(A)` in the Cartan-orthonormal
basis is orthogonal, that is `Ad(A)` preserves the Cartan metric, exactly when `A` is an orthogonal
matrix. -/
theorem adjointMatrix_mem_GLOrthogonal_iff (A : GLSymplectic l ℝ) :
    adjointMatrix l A ∈ GLOrthogonal (Fin (finrank ℝ (sp l ℝ))) ℝ ↔
      (A : GL (l ⊕ l) ℝ) ∈ GLOrthogonal (l ⊕ l) ℝ := by
  rw [GLOrthogonal.mem_iff, transpose_coe_adjointMatrix, ← Units.val_mul, ← map_mul,
    Units.val_eq_one, ← MonoidHom.mem_ker, ker_adjointMatrix,
    cartanInvolution_inv_mul_mem_ker_adjointAction_iff]

/-- The image `Ad(Sp(2n, ℝ))` is stable under the transpose. -/
theorem star_mem_range_adjointMatrix {g : GL (Fin (finrank ℝ (sp l ℝ))) ℝ}
    (hg : g ∈ (adjointMatrix l).range) : star g ∈ (adjointMatrix l).range := by
  obtain ⟨A, rfl⟩ := hg
  refine ⟨(GLSymplectic.cartanInvolution A)⁻¹, Units.ext ?_⟩
  rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_coe_adjointMatrix]

/-- **The compact part of the adjoint matrix group is `Ad(U(n))`**: the orthogonal matrices of
`Ad(Sp(2n, ℝ))` are the adjoint matrices of the orthogonal symplectic matrices, the realified
unitary group. -/
theorem range_adjointMatrix_inf_unitarySubgroup :
    (adjointMatrix l).range ⊓ unitarySubgroup (GL (Fin (finrank ℝ (sp l ℝ))) ℝ) =
      ((GLOrthogonal (l ⊕ l) ℝ).subgroupOf (GLSymplectic l ℝ)).map (adjointMatrix l) := by
  ext g
  simp only [Subgroup.mem_inf, MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_subgroupOf,
    ← GLOrthogonal.eq_unitarySubgroup]
  constructor
  · rintro ⟨⟨A, rfl⟩, hA⟩
    exact ⟨A, (adjointMatrix_mem_GLOrthogonal_iff A).1 hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨⟨A, rfl⟩, (adjointMatrix_mem_GLOrthogonal_iff A).2 hA⟩

end TauCeti.GLSymplectic
