/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.Minpoly.PowDvd
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Eigenvalues of matrices over a subring

Let `M` be a square matrix with entries in a commutative ring `A`, and let `μ` be an eigenvalue
of `M` acting on `K^n` for an `A`-algebra `K`. The characteristic polynomial of `M` is a monic
polynomial over `A` of degree `n`, and this file records two arithmetic constraints it puts on
`μ`.

* `μ` is a root of the characteristic polynomial, hence integral over `A`
  (`Matrix.isIntegral_of_hasEigenvalue_map`). So when `A` is integrally closed with fraction field
  `F`, an eigenvalue lying in `F` lies in `A`: a rational eigenvalue of an integer matrix is an
  integer.
* The dimension of the eigenspace of `μ` is at most the multiplicity of `μ` as a root of the
  characteristic polynomial. So for `M` over a perfect field `F`, an eigenvalue whose eigenspace
  has dimension more than `n / 2` lies in `F`
  (`Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`, which applies the
  polynomial root-multiplicity bound
  `TauCeti.mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity`).

Together they are the arithmetic input of integrality theorems for graph spectra, such as
Neumann's theorem on equiangular lines.

## Main results

* `Matrix.mem_range_algebraMap_of_hasEigenvalue_map`: over an integrally closed domain `A` with
  fraction field `F`, an eigenvalue of a matrix over `A` that lies in `F` lies in `A`.
* `Matrix.mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace`: an eigenvalue of a matrix
  over a perfect field `F` whose eigenspace has dimension more than half the size of the matrix
  lies in `F`.
-/

public section

open Module Polynomial

namespace Matrix

variable {n : Type*} [Fintype n]

/-- Let `A` be an integrally closed domain with fraction field `F`, and `K` a domain that is an
`F`-algebra. An eigenvalue in `K` of the image of a square matrix over `A` that lies in `F` lies in
`A`. For instance a rational eigenvalue of an integer matrix is an integer. -/
theorem mem_range_algebraMap_of_hasEigenvalue_map {A F K : Type*} [CommRing A]
    [IsIntegrallyClosed A] [Field F] [Algebra A F] [IsFractionRing A F] [CommRing K] [IsDomain K]
    [Algebra A K] [Algebra F K] [IsScalarTower A F K] {M : Matrix n n A} {μ : K}
    (h : End.HasEigenvalue (M.map (algebraMap A K)).mulVecLin μ)
    (hμ : μ ∈ (algebraMap F K).range) : μ ∈ (algebraMap A K).range := by
  obtain ⟨q, rfl⟩ := hμ
  have hq : IsIntegral A q :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F K) (algebraMap F K).injective).1
      (isIntegral_of_hasEigenvalue_map h)
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨r, IsScalarTower.algebraMap_apply A F K r⟩

/-- An eigenvalue `μ` of a square matrix `M` over a perfect field `F`, acting on `L^n` for a field
`L` extending `F`, lies in `F` as soon as its eigenspace has dimension more than half the size of
`M`. -/
theorem mem_range_algebraMap_of_card_lt_two_mul_finrank_eigenspace {F L : Type*} [Field F]
    [PerfectField F] [Field L] [Algebra F L] (M : Matrix n n F) {μ : L}
    (h : Fintype.card n < 2 * finrank L (End.eigenspace (M.map (algebraMap F L)).mulVecLin μ)) :
    μ ∈ (algebraMap F L).range := by
  classical
  have hle := LinearMap.finrank_eigenspace_le (M.map (algebraMap F L)).mulVecLin μ
  rw [charpoly_mulVecLin, charpoly_map] at hle
  refine TauCeti.mem_range_algebraMap_of_natDegree_lt_two_mul_rootMultiplicity
    M.charpoly_monic.ne_zero ?_
  rw [charpoly_natDegree_eq_dim]
  omega

end Matrix
