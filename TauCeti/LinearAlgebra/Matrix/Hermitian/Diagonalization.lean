/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.Algebra.Star.Pi
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.BilinearMap.Gram.Congruence
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Diagonalising hermitian matrices by congruence

Over a field `K` whose involution `star` is not the identity, every hermitian matrix `J` is
congruent to a diagonal one: there is an invertible `B` with `Bᴴ J B` diagonal
(`Matrix.IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal`). The columns of `B` are
an orthogonal basis of `K^n` for the hermitian form `star x ⬝ᵥ J *ᵥ y`, which exists by
`TauCeti.exists_isOrthoᵢ_basis_of_forall_form_swap`. For the trivial involution this fails: over
`𝔽₂` the matrix `!![0, 1; 1, 0]` is symmetric, and `xᵀ J x = 0` for every `x`, so every congruent
matrix has zero diagonal and is not diagonal, being invertible.
-/

public section

open Module

namespace Matrix.IsHermitian

/-- **Hermitian matrices are congruent to diagonal ones.** Over a field whose involution `star` is
not the identity, for every hermitian matrix `J` there is an invertible `B` with `Bᴴ J B`
diagonal: its columns are an orthogonal basis for the hermitian form `star x ⬝ᵥ J *ᵥ y`
(`TauCeti.exists_isOrthoᵢ_basis_of_forall_form_swap`). -/
theorem exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal {K n : Type*} [Field K] [StarRing K]
    [Fintype n] [DecidableEq n] (hstar : ∃ z : K, star z ≠ z) {J : Matrix n n K}
    (hJ : J.IsHermitian) :
    ∃ B : Matrix n n K, IsUnit B ∧ ∃ d : n → K, Bᴴ * J * B = diagonal d := by
  let F := Matrix.toLinearMapₛₗ₂' K (starRingEnd K) (RingHom.id K) J
  have hF (x y : n → K) : F x y = star x ⬝ᵥ J *ᵥ y := by
    rw [Matrix.toLinearMapₛₗ₂'_apply', TauCeti.starRingEnd_comp_eq_star]
  obtain ⟨b, hb⟩ := TauCeti.exists_isOrthoᵢ_basis_of_forall_form_swap (ε := 1) hstar
    (B := F) fun x y ↦ by
      rw [hF, hF, one_smul, starRingEnd_apply, hJ.star_dotProduct_mulVec_comm]
  let e : Fin (finrank K (n → K)) ≃ n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card])
  let b' := b.reindex e
  -- the columns of `B` are the vectors of `b'`
  refine ⟨(Pi.basisFun K n).toMatrix b', ?_, fun i ↦ F (b' i) (b' i), ?_⟩
  · have := (Pi.basisFun K n).invertibleToMatrix b'
    exact isUnit_of_invertible _
  · -- `b'` is orthogonal, and its Gram matrix is `Bᴴ J B` by the change-of-basis law
    have hb' : F.IsOrthoᵢ b' := fun i j hij ↦ by
      rw [Function.onFun, Basis.reindex_apply, Basis.reindex_apply]
      exact hb (e.symm.injective.ne hij)
    have h := LinearMap.conjTranspose_toMatrix_mul_toMatrix₂_mul_toMatrix F (Pi.basisFun K n)
      (Pi.basisFun K n) b' b' LinearMap.id LinearMap.id
    rw [LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.toMatrix₂_basisFun_toLinearMapₛₗ₂'] at h
    rw [h, ← hb'.toMatrix₂_eq_diagonal]
    ext i j
    rw [of_apply, LinearMap.toMatrix₂_apply, LinearMap.id_apply, LinearMap.id_apply]
end Matrix.IsHermitian
