/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Product.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker

/-!
# Direct sums and tensor products as homomorphisms of group schemes

Let `n i`, for `i : ι`, be a finite family of natural numbers and `R` a commutative ring. The direct
sum and the tensor product of the standard representations of the factors of `∏ᵢ GLₙᵢ` are
homomorphisms of group schemes over `R`

* `∏ᵢ GLₙᵢ → GLₗ`, `(gᵢ) ↦ ⨁ᵢ gᵢ`, for `l = ∑ᵢ nᵢ`, and
* `∏ᵢ GLₙᵢ → GLₗ`, `(gᵢ) ↦ ⨂ᵢ gᵢ`, for `l = ∏ᵢ nᵢ`.

This file constructs them on coordinate Hopf algebras and computes them on points: they are the
block diagonal matrix and the Kronecker product. The bases of the direct sum and of the tensor
product are `Σ i, Fin (n i)` and `∀ i, Fin (n i)`. A list `e` of the basis, that is a bijection with
`Fin l`, is part of the data, so no order of the blocks is preferred.

## Main definitions

* `TauCeti.GeneralLinear.blockDiagonalBialgHom`: the direct sum.
* `TauCeti.GeneralLinear.kroneckerBialgHom`: the tensor product.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_mapDomain_blockDiagonalBialgHom` and
  `TauCeti.GeneralLinear.pointsMulEquiv_mapDomain_kroneckerBialgHom`: the values on points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 4.
-/

public section

noncomputable section

open Matrix WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable {R : Type u} [CommRing R] {l : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}

/-- The generic matrix of the factor `GLₙᵢ`, over the coordinate ring of `∏ᵢ GLₙᵢ`. -/
private def factorMatrix (i : ι) :
    Matrix (Fin (n i)) (Fin (n i)) (coordinateHopfAlgebraPi R n) :=
  (genericMatrix R (n i)).map (includeGLFactor R n i).hom

private theorem map_comul_factorMatrix (i : ι) :
    (factorMatrix (R := R) (n := n) i).map (Bialgebra.comulAlgHom R _) =
      (factorMatrix i).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        (factorMatrix i).map (Algebra.TensorProduct.includeRight (R := R)) :=
  Comodule.map_comul_map R (genericMatrix R (n i)) _ (map_comul_genericMatrix R (n i))

private theorem map_counit_factorMatrix (i : ι) :
    (factorMatrix (R := R) (n := n) i).map (Bialgebra.counitAlgHom R _) = 1 :=
  Comodule.map_counit_map R (genericMatrix R (n i)) _ (map_counit_genericMatrix R (n i))

private theorem map_factorMatrix {A : Type*} [CommRing A] [Algebra R A] (i : ι)
    (x : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] A)) :
    (factorMatrix i).map x.ofConv =
      (pointsMulEquiv (n i) (BialgHom.mapDomain (includeGLFactor R n i).hom x)).val := by
  ext j k
  simp [factorMatrix, genericMatrix_apply]

variable [DecidableEq ι]

/-! ### Direct sums -/

/-- **The direct sum `∏ᵢ GLₙᵢ → GLₗ`** of the standard representations of the factors, on coordinate
Hopf algebras, for a list `e` of the basis of the direct sum. -/
def blockDiagonalBialgHom (e : (Σ i, Fin (n i)) ≃ Fin l) :
    coordinateHopfAlgebra R l →ₐc[R] coordinateHopfAlgebraPi R n :=
  coordinateBialgHomOfMultiplicative R l (reindex e e (blockDiagonal' factorMatrix))
    (by
      simp only [reindex_apply, ← submatrix_map, blockDiagonal'_map _ _ (map_zero _),
        map_comul_factorMatrix, blockDiagonal'_mul, submatrix_mul_equiv])
    (by
      simp only [reindex_apply, ← submatrix_map, blockDiagonal'_map _ _ (map_zero _),
        map_counit_factorMatrix]
      simp [← Pi.one_def])

/-- The direct sum maps the generic matrix of `GLₗ` to the block diagonal matrix of the generic
matrices of the factors. -/
@[simp]
theorem map_genericMatrix_blockDiagonalBialgHom (e : (Σ i, Fin (n i)) ≃ Fin l) :
    (genericMatrix R l).map (blockDiagonalBialgHom (R := R) e) =
      reindex e e (blockDiagonal' fun i ↦
        (genericMatrix R (n i)).map (includeGLFactor R n i).hom) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- **The direct sum on points** is the block diagonal matrix. -/
-- Match the image of the point before `BialgHom.mapDomain_apply` unfolds it.
@[simp↓]
theorem pointsMulEquiv_mapDomain_blockDiagonalBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (e : (Σ i, Fin (n i)) ≃ Fin l) (x : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] A)) :
    pointsMulEquiv l (BialgHom.mapDomain (blockDiagonalBialgHom e) x) =
      e.reindexGL A (blockDiagonal'GL A (fun i ↦ Fin (n i)) fun i ↦
        pointsMulEquiv (n i) (BialgHom.mapDomain (includeGLFactor R n i).hom x)) := by
  refine Units.ext ?_
  rw [Equiv.coe_reindexGL, coe_blockDiagonal'GL]
  simp only [← map_factorMatrix]
  rw [← blockDiagonal'_map _ _ (map_zero _)]
  ext i j
  simp [blockDiagonalBialgHom]

/-! ### Tensor products -/

/-- **The tensor product `∏ᵢ GLₙᵢ → GLₗ`** of the standard representations of the factors, on
coordinate Hopf algebras, for a list `e` of the basis of the tensor product. -/
def kroneckerBialgHom (e : (∀ i, Fin (n i)) ≃ Fin l) :
    coordinateHopfAlgebra R l →ₐc[R] coordinateHopfAlgebraPi R n :=
  coordinateBialgHomOfMultiplicative R l (reindex e e (kroneckerPi factorMatrix))
    (by
      simp only [reindex_apply, ← submatrix_map, map_kroneckerPi,
        map_comul_factorMatrix, kroneckerPi_mul, submatrix_mul_equiv])
    (by
      simp only [reindex_apply, ← submatrix_map, map_kroneckerPi, map_counit_factorMatrix]
      simp)

/-- The tensor product maps the generic matrix of `GLₗ` to the Kronecker product of the generic
matrices of the factors. -/
@[simp]
theorem map_genericMatrix_kroneckerBialgHom (e : (∀ i, Fin (n i)) ≃ Fin l) :
    (genericMatrix R l).map (kroneckerBialgHom (R := R) e) =
      reindex e e (kroneckerPi fun i ↦ (genericMatrix R (n i)).map (includeGLFactor R n i).hom) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- **The tensor product on points** is the Kronecker product. -/
-- Match the image of the point before `BialgHom.mapDomain_apply` unfolds it.
@[simp↓]
theorem pointsMulEquiv_mapDomain_kroneckerBialgHom {A : Type*} [CommRing A] [Algebra R A]
    (e : (∀ i, Fin (n i)) ≃ Fin l) (x : WithConv (coordinateHopfAlgebraPi R n →ₐ[R] A)) :
    pointsMulEquiv l (BialgHom.mapDomain (kroneckerBialgHom e) x) =
      e.reindexGL A (GeneralLinearGroup.kroneckerPiHom A (fun i ↦ Fin (n i)) fun i ↦
        pointsMulEquiv (n i) (BialgHom.mapDomain (includeGLFactor R n i).hom x)) := by
  refine Units.ext ?_
  rw [Equiv.coe_reindexGL, GeneralLinearGroup.coe_kroneckerPiHom]
  simp only [← map_factorMatrix]
  rw [← map_kroneckerPi]
  ext i j
  simp [kroneckerBialgHom]

end TauCeti.GeneralLinear
