/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent

/-!
# Differential and normalizer of a diagonal representation

A family of characters `wt : Fin n → G` gives a homomorphism `D(G) → GLₙ` to the diagonal matrices,
with coordinate map `TauCeti.DiagonalizableGroup.diagonalCoordinateMap`. This file computes two
pieces of data of this homomorphism in terms of matrices: its differential, and the action of a
matrix that maps weight vectors to weight vectors. In particular, a matrix that preserves the weight
spaces commutes with the image.

## Main results

* `TauCeti.DiagonalizableGroup.tangentMatrix_derivationComp_diagonalCoordinateMap`: the tangent
  vector of `D(X)` given by an additive map `c` acts by the diagonal matrix of the values of `c` at
  the weights.
* `TauCeti.DiagonalizableGroup.conjugatesBy_diagonalCoordinateMap`: an invertible matrix whose
  nonzero entries relate only the weights `wt i` and `wt j = w (wt i)` acts on `D(G)` through `w`.
* `TauCeti.DiagonalizableGroup.commute_diagonalCoordinateMap`: a matrix with vanishing entries
  between different weights commutes with the image of the diagonal representation.
-/

public section

open WithConv

universe u v w

namespace TauCeti.DiagonalizableGroup

variable {R : Type u} {M : Type w} {n : ℕ} [CommRing R] [AddCommMonoid M] [Module R M]

/-- **The differential of a diagonal representation.** The tangent vector of `D(X)` given by an
additive map `c : X → B`, for a commutative `R`-algebra `B`, acts by the diagonal matrix of the
values of `c` at the weights. -/
theorem tangentMatrix_derivationComp_diagonalCoordinateMap {X : Type v} [AddCommGroup X]
    {B : Type*} [CommRing B] [Algebra R B] (b : Module.Basis (Fin n) R M) (wt : Fin n → X)
    (c : X →ₗ[ℤ] B) :
    GeneralLinear.tangentMatrix n (derivationComp (B := B)
      (diagonalCoordinateMap b fun a ↦ Multiplicative.ofAdd (wt a))
      ((tangentLinearEquiv R X B).symm c)) = Matrix.diagonal fun a ↦ c (wt a) := by
  ext i j
  rw [GeneralLinear.tangentMatrix_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    diagonalCoordinateMap_X]
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      algEquivSelf_tangentLinearEquiv_symm_single]
  · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero, map_zero]

/-- **Matrices that permute the weights of a diagonal representation.** Let `w` be an endomorphism
of the character group `G`. If the entry of an invertible matrix over a commutative `R`-algebra in
row `i` and column `j` vanishes unless `w` sends the `i`-th weight to the `j`-th weight, then the
matrix acts on `D(G)` through `w`. -/
theorem conjugatesBy_diagonalCoordinateMap {G : Type v} [CommGroup G]
    {B : Type*} [CommRing B] [Algebra R B] (b : Module.Basis (Fin n) R M) {wt : Fin n → G}
    {g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] B)} {w : G →* G}
    (hg : ∀ i j, (GeneralLinear.pointsMulEquiv n g : Matrix (Fin n) (Fin n) B) i j ≠ 0 →
      w (wt i) = wt j) :
    (diagonalCoordinateMap b wt).ConjugatesBy g w := by
  classical
  rw [BialgHom.conjugatesBy_iff]
  intro t
  have hD (t : WithConv (MonoidAlgebra R G →ₐ[R] MonoidAlgebra B G)) :
      (GeneralLinear.pointsMulEquiv n ((diagonalCoordinateMap b wt).mapDomain t) :
        Matrix (Fin n) (Fin n) (MonoidAlgebra B G)) =
      Matrix.diagonal fun i ↦ (charOfPoint t.ofConv (wt i) : MonoidAlgebra B G) := by
    rw [← pointToGeneralLinear_comp_diagonalCoordinateMap b wt t,
      GeneralLinear.pointsMulEquiv_apply, BialgHom.mapDomain_apply]
  refine (GeneralLinear.pointsMulEquiv n).injective (Units.ext ?_)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hD, hD,
    GeneralLinear.pointsMulEquiv_mapValue]
  ext1 i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.GeneralLinearGroup.map_apply]
  by_cases h : (GeneralLinear.pointsMulEquiv n g : Matrix (Fin n) (Fin n) B) i j = 0
  · rw [h, map_zero, zero_mul, mul_zero]
  · rw [← hg i j h, mul_comm]
    simp

open TensorProduct in
/-- A matrix commutes with the image of the diagonal representation of `D(G)` with weights `wt` if
its entries between different weights vanish. Here the matrix has entries in an `R`-algebra `L`, and
the image is given by the universal point of `D(G)`, so both are compared over `R[G] ⊗[R] L`. -/
theorem commute_diagonalCoordinateMap {G : Type v} [CommGroup G] (e : Module.Basis (Fin n) R M)
    {wt : Fin n → G} {L : Type*} [CommRing L] [Algebra R L]
    {b : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] L)}
    (hb : ∀ i j, wt i ≠ wt j →
      (GeneralLinear.pointToGeneralLinear n b : Matrix (Fin n) (Fin n) L) i j = 0) :
    Commute (AlgHom.mapValue (Algebra.TensorProduct.includeLeft :
        MonoidAlgebra R G →ₐ[R] MonoidAlgebra R G ⊗[R] L)
        (toConv (diagonalCoordinateMap e wt :
          GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] MonoidAlgebra R G)))
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : L →ₐ[R] MonoidAlgebra R G ⊗[R] L)
        b) := by
  have h : (diagonalCoordinateMap e wt).ConjugatesBy b (.id G) :=
    conjugatesBy_diagonalCoordinateMap e fun i j hij ↦ by_contra fun hne ↦
      hij (by rw [GeneralLinear.pointsMulEquiv_apply, hb i j hne])
  have := h.mapValue_mul_mapDomain
    (Algebra.TensorProduct.includeRight : L →ₐ[R] MonoidAlgebra R G ⊗[R] L)
    (toConv Algebra.TensorProduct.includeLeft)
  rw [pointsMap_id, MonoidHom.id_apply, BialgHom.mapDomain_apply] at this
  rw [AlgHom.mapValue_apply _ (toConv _)]
  exact this.symm

end TauCeti.DiagonalizableGroup
