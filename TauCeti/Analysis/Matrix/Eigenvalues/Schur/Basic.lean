/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Block
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Triangular.Intertwining
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Unitary Schur triangularization

Every complex square matrix is unitarily similar to an upper triangular matrix. Any prescribed
ordering of the characteristic roots, with their algebraic multiplicities, can be put on the
diagonal. When the eigenvalues are distinct and their order is fixed, the unitary matrix is
determined up to right multiplication by the diagonal torus. Every representative of the coset
gives the same ordered diagonal. This is the triangular representation used in the spectral
change of variables for complex Ginibre matrices. Existence also holds for real matrices with
split characteristic polynomial.

The same holds for an operator `T` on a finite-dimensional inner product space: its matrix in
some orthonormal basis is upper triangular with a prescribed diagonal `d` exactly when the
characteristic polynomial of `T` factors as `∏ i, (X - C (d i))` over the scalar field
(`LinearMap.exists_orthonormalBasis_isUpperTriangular_diag_iff`). Over `ℂ` the characteristic
polynomial always splits, so every enumeration of its roots with multiplicity occurs
(`LinearMap.exists_orthonormalBasis_isUpperTriangular_diag`).

Both statements are the case of blocks of order one of the block triangularization with prescribed
characteristic polynomials of the blocks
(`Matrix.exists_unitary_blockTriangular_charpoly_iff`,
`LinearMap.exists_orthonormalBasis_blockTriangular_charpoly_iff`).

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág,
  *Zeros of Gaussian Analytic Functions and Determinantal Point Processes*, §6.3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 1985:
  Theorem 2.3.1 (p. 79).
-/

public section

open Module.End Polynomial

namespace Matrix

section Ordered

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Ordered Schur triangularization.** A tuple is the diagonal of an upper triangular unitary
conjugate of A exactly when it lists the characteristic roots of A with their multiplicities. -/
theorem exists_unitary_isUpperTriangular_diag_iff {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι 𝕜) (d : ι → 𝕜) :
    (∃ U : unitaryGroup ι 𝕜,
      (star U.val * A * U.val).IsUpperTriangular ∧ (star U.val * A * U.val).diag = d) ↔
    A.charpoly = ∏ i, (X - C (d i)) := by
  have h := A.exists_unitary_blockTriangular_charpoly_iff id fun i ↦ X - C (d i)
  have hd (i : ι) : (X - C (d i)).Monic ∧ (X - C (d i)).natDegree = Fintype.card {j // id j = i} :=
    ⟨monic_X_sub_C _, by simp⟩
  simpa only [charpoly_toSquareBlock_id, sub_right_inj, C_inj, hd, implies_true, true_and,
    funext_iff, diag_apply] using h

/-- A square matrix over an `RCLike` field with split characteristic polynomial has an upper
triangular unitary conjugate. -/
theorem exists_unitary_isUpperTriangular_of_splits {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι 𝕜) (hs : A.charpoly.Splits) :
    ∃ U : unitaryGroup ι 𝕜, (star U.val * A * U.val).IsUpperTriangular := by
  have hdeg : (A.charpoly.map (algebraMap 𝕜 𝕜)).natDegree = Fintype.card ι := by
    simp
  obtain ⟨d, hd⟩ := (exists_isRootEnumeration_iff_splits hdeg).mpr (by simpa using hs)
  have hprod : A.charpoly = ∏ i, (X - C (d i)) := by
    simpa [A.charpoly_monic.leadingCoeff] using hd.eq_C_mul_prod_X_sub_C hdeg.le
  obtain ⟨U, hU, -⟩ := (exists_unitary_isUpperTriangular_diag_iff A d).mpr hprod
  exact ⟨U, hU⟩

end Ordered

/-- **Schur triangularization.** Every complex square matrix has an upper triangular unitary
conjugate. -/
theorem exists_unitary_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : ∃ U : unitaryGroup ι ℂ, (star U.val * A * U.val).IsUpperTriangular :=
  A.exists_unitary_isUpperTriangular_of_splits (IsAlgClosed.splits A.charpoly)

/-- Every representative of the same diagonal torus coset as a unitary triangularizer also
triangularizes the matrix and gives the same ordered diagonal, even with repeated roots. -/
theorem isUpperTriangular_diag_of_inv_mul_mem_unitaryTorus {ι : Type*}
    [Fintype ι] [DecidableEq ι] [LT ι] (A : Matrix ι ι ℂ) {U V : unitaryGroup ι ℂ}
    (hU : (star U.val * A * U.val).IsUpperTriangular) (hV : U⁻¹ * V ∈ TauCeti.unitaryTorus ι) :
    (star V.val * A * V.val).IsUpperTriangular ∧
      (star V.val * A * V.val).diag = (star U.val * A * U.val).diag := by
  obtain ⟨z, hz⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp hV
  have hVeq : V = U * TauCeti.unitaryTorusHom ι z := by
    rw [hz]
    simp
  have hconj : star V.val * A * V.val =
      diagonal (star fun i ↦ (z i : ℂ)) * (star U.val * A * U.val) *
        diagonal (fun i ↦ (z i : ℂ)) := by
    rw [hVeq]
    simp only [Submonoid.coe_mul, star_mul, TauCeti.coe_unitaryTorusHom, Matrix.mul_assoc]
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
  rw [hconj]
  refine ⟨fun i j hji ↦ ?_, funext fun i ↦ ?_⟩
  · simp [hU hji]
  · simp only [diag_apply, mul_diagonal, diagonal_mul, Pi.star_apply, mul_right_comm _ _ (z i : ℂ),
      Complex.star_def, Circle.conj_coe_mul_self, one_mul]

/-- Two unitary triangularizations with the same distinct diagonal entries in the same order
differ by a diagonal unitary change of basis. -/
theorem inv_mul_mem_unitaryTorus_of_isUpperTriangular {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) {U V : unitaryGroup ι ℂ}
    (hU : (star U.val * A * U.val).IsUpperTriangular)
    (hV : (star V.val * A * V.val).IsUpperTriangular)
    (hdiag : (star U.val * A * U.val).diag = (star V.val * A * V.val).diag)
    (hinj : Function.Injective (star U.val * A * U.val).diag) :
    U⁻¹ * V ∈ TauCeti.unitaryTorus ι := by
  let P := U⁻¹ * V
  have hP : P.val = star U.val * V.val := by
    simp only [P, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hintertwine : (star U.val * A * U.val) * P.val = P.val * (star V.val * A * V.val) := by
    calc
      _ = star U.val * A * V.val := by
        simp only [hP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.val (star U.val), mem_unitaryGroup_iff.mp U.property,
          Matrix.one_mul]
      _ = _ := by
        simp only [hP, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V.val (star V.val), mem_unitaryGroup_iff.mp V.property,
          Matrix.one_mul]
  have htri := hU.isUpperTriangular_of_mul_eq_mul hV hintertwine fun {i j} hji ↦ by
    rw [← diag_apply (star U.val * A * U.val), ← diag_apply (star V.val * A * V.val), ← hdiag]
    exact hinj.ne hji.ne'
  rw [← TauCeti.comap_toUnits_upperTriangularGroup_eq_unitaryTorus]
  simpa only [Subgroup.mem_comap, TauCeti.UpperTriangularGroup.mem_iff, Unitary.val_toUnits_apply]
    using htri

/-- When the characteristic roots are listed in a fixed order and are distinct, there is a
unique coset of unitary matrices, modulo right multiplication by the diagonal torus, admitting
an upper triangular conjugate with the prescribed diagonal. -/
theorem existsUnique_schurFlag {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (d : ι → ℂ) (hd : A.charpoly = ∏ i, (X - C (d i)))
    (hinj : Function.Injective d) :
    ∃! q : unitaryGroup ι ℂ ⧸ TauCeti.unitaryTorus ι,
      ∃ U : unitaryGroup ι ℂ, QuotientGroup.mk U = q ∧
        (star U.val * A * U.val).IsUpperTriangular ∧ (star U.val * A * U.val).diag = d := by
  obtain ⟨U, hU, hdU⟩ := (exists_unitary_isUpperTriangular_diag_iff A d).mpr hd
  refine ⟨QuotientGroup.mk U, ⟨U, rfl, hU, hdU⟩, ?_⟩
  rintro q ⟨V, rfl, hV, hdV⟩
  have h := A.inv_mul_mem_unitaryTorus_of_isUpperTriangular hU hV (hdU.trans hdV.symm)
    (hdU.symm ▸ hinj)
  exact (QuotientGroup.eq.mpr h).symm

end Matrix

namespace LinearMap

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [LinearOrder ι]

/-- **Schur triangularization of an operator.** A tuple `d` is the diagonal of an upper
triangular matrix of `T` in some orthonormal basis exactly when the characteristic polynomial of
`T` is `∏ i, (X - C (d i))`, that is, when it splits over `𝕜` and `d` lists its roots with their
multiplicities. -/
theorem exists_orthonormalBasis_isUpperTriangular_diag_iff (T : E →ₗ[𝕜] E) (d : ι → 𝕜) :
    (∃ e : OrthonormalBasis ι 𝕜 E, (toMatrix e.toBasis e.toBasis T).IsUpperTriangular ∧
      (toMatrix e.toBasis e.toBasis T).diag = d) ↔
    T.charpoly = ∏ i, (X - C (d i)) := by
  have h := T.exists_orthonormalBasis_blockTriangular_charpoly_iff _root_.id fun i ↦ X - C (d i)
  have hd (i : ι) :
      (X - C (d i)).Monic ∧ (X - C (d i)).natDegree = Fintype.card {j // _root_.id j = i} :=
    ⟨monic_X_sub_C _, by simp⟩
  simpa only [Matrix.charpoly_toSquareBlock_id, sub_right_inj, C_inj, hd, implies_true, true_and,
    funext_iff, Matrix.diag_apply] using h

/-- **Schur triangularization of a complex operator.** For every enumeration `α` of the
characteristic roots of `T`, with their multiplicities, the matrix of `T` in some orthonormal
basis is upper triangular with diagonal `α`. -/
theorem exists_orthonormalBasis_isUpperTriangular_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) {α : ι → ℂ}
    (hα : Multiset.map α Finset.univ.val = T.charpoly.roots) :
    ∃ e : OrthonormalBasis ι ℂ E, (toMatrix e.toBasis e.toBasis T).IsUpperTriangular ∧
      (toMatrix e.toBasis e.toBasis T).diag = α := by
  refine (T.exists_orthonormalBasis_isUpperTriangular_diag_iff α).mpr <|
    eq_prod_X_sub_C_of_monic_of_roots_eq T.charpoly_monic ?_ hα.symm
  rw [← IsAlgClosed.card_roots_eq_natDegree, ← hα, Multiset.card_map, Finset.card_val]

end LinearMap
