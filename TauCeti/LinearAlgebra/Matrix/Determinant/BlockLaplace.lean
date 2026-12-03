/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Block Laplace expansion of a determinant along a block of columns

Expanding an alternating `k`-form on `I → R` in the standard exterior-power basis expresses its
value on the columns of a rectangular matrix `X : Matrix I (Fin k) R` as a sum of `k × k` minors
acting on the values of the form on the corresponding standard basis vectors
(`AlternatingMap.map_col_eq_sum_det_submatrix`).

Applying this to the determinant of a block-column matrix `(fromCols (M * X) Z).submatrix id e`,
curried in the columns of `Z` via `AlternatingMap.currySum`, yields the block Laplace expansion
along the first `k` columns (`Matrix.det_fromCols_mul_submatrix_eq_sum_det_submatrix`).
When the first block consists of standard unit columns at `ι : a → L` and `t : c → L` enumerates
the complementary rows, permuting the rows into block-triangular form evaluates the determinant
as `± (Z.submatrix t id).det` (`Matrix.det_fromCols_one_submatrix_eq_sign_smul_det_submatrix`).

## Main results

* `AlternatingMap.map_col_eq_sum_det_submatrix`: expansion of an alternating `k`-form on the
  columns of a matrix in terms of `k × k` minors.
* `Matrix.det_fromCols_mul_submatrix_eq_sum_det_submatrix`: block Laplace expansion of
  `((fromCols (M * X) Z).submatrix id e).det` along the first `k` columns.
* `Matrix.det_fromCols_one_submatrix_eq_sign_smul_det_submatrix`: exact sign formula for a
  block-column determinant whose first block consists of standard unit columns.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): `New.alternatingMap_eq_sum_minors`, `New.exists_alternatingMap_det_fromCols`,
  `New.det_fromCols_eq_sum_minors`, and `New.norm_det_fromCols_one_submatrix` in
  `src/Lib/General/LinearAlgebra/MinorProducts.lean` (used in
  `src/New/OneLift/ComparisonOperator/LineCoordinates.lean`), generalized here to arbitrary
  `R`-module codomains (`[AddCommMonoid M]`), arbitrary left factor `M : Matrix L N R`, arbitrary
  finite index type `a` in place of `Fin k`, and arbitrary commutative rings `R`.
-/

public section

open Matrix Finset

namespace AlternatingMap

/-- Expanding an alternating `k`-form `f` on the columns of `X : Matrix I (Fin k) R` expresses
`f (fun a ↦ X.col a)` as the sum over all `k`-element subsets `S` of `I` (enumerated in increasing
order) of the `k × k` minor of `X` on `S` acting on `f` evaluated at the corresponding standard
basis vectors. -/
theorem map_col_eq_sum_det_submatrix {I R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [Fintype I] [LinearOrder I] {k : ℕ}
    (f : (I → R) [⋀^Fin k]→ₗ[R] M) (X : Matrix I (Fin k) R) :
    f (fun a ↦ X.col a) = ∑ S : Set.powersetCard I k,
      (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id).det •
        f (fun a ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S a) 1) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  let φ : ⋀[R]^k (I → R) →ₗ[R] M := exteriorPower.alternatingMapLinearEquiv f
  let v : ⋀[R]^k (I → R) := exteriorPower.ιMulti R k fun a ↦ X.col a
  let B : Module.Basis (Set.powersetCard I k) R (⋀[R]^k (I → R)) :=
    (Pi.basisFun R I).exteriorPower k
  have hcoord (S : Set.powersetCard I k) :
      B.repr v S = (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      ← det_transpose (X.submatrix _ _)]
    congr 1
  have hval (S : Set.powersetCard I k) :
      φ (B S) = f (fun a ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S a) 1) := by
    simp [φ, B, exteriorPower.ιMulti_family, Function.comp_def]
  calc
    f (fun a ↦ X.col a) = φ v := (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f _).symm
    _ = φ (∑ S, B.repr v S • B S) := by rw [B.sum_repr]
    _ = ∑ S, B.repr v S • φ (B S) := by simp only [map_sum, map_smul]
    _ = _ := sum_congr rfl fun S _ ↦ by rw [hcoord S, hval S]

end AlternatingMap

namespace Matrix

/-- **Block Laplace expansion.** The determinant of a block-column matrix whose first `k` columns
are `M * X` expands as the sum over all `k`-element subsets `S` of `N` (enumerated in increasing
order) of the `k × k` minor of `X` on `S` times the determinant with the `k` columns of `M`
indexed by `S` in place of `M * X`. -/
theorem det_fromCols_mul_submatrix_eq_sum_det_submatrix {L N c R : Type*} [CommRing R] [Fintype L]
    [DecidableEq L] [Fintype N] [LinearOrder N] {k : ℕ}
    (e : L ≃ Fin k ⊕ c) (M : Matrix L N R) (X : Matrix N (Fin k) R) (Z : Matrix L c R) :
    ((fromCols (M * X) Z).submatrix id e).det =
      ∑ S : Set.powersetCard N k,
        (X.submatrix (Set.powersetCard.ofFinEmbEquiv.symm S) id).det *
          ((fromCols (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S)) Z).submatrix
            id e).det := by
  let f : (L → R) [⋀^Fin k]→ₗ[R] R :=
    (detRowAlternating.domDomCongr (e.trans (Equiv.sumComm (Fin k) c))).currySum
      (fun b ↦ Z.col b)
  have hf (Y : Matrix L (Fin k) R) :
      ((fromCols Y Z).submatrix id e).det = f (fun a ↦ Y.col a) := by
    have hrows : ((fromCols Y Z).submatrix id e)ᵀ =
        of fun a ↦
          Sum.elim (fun j ↦ Z.col j) (fun i ↦ Y.col i) ((e.trans (Equiv.sumComm _ _)) a) := by
      ext a b
      cases h : e a <;> simp [h]
    rw [← det_transpose, hrows, det.eq_def]
    simp only [f, AlternatingMap.currySum_apply, AlternatingMap.domDomCongr_apply,
      Function.comp_def]
    congr 1
  let F : (N → R) [⋀^Fin k]→ₗ[R] R := f.compLinearMap M.mulVecLin
  have hright (S : Set.powersetCard N k) :
      F (fun a ↦ Pi.single (Set.powersetCard.ofFinEmbEquiv.symm S a) 1) =
        f (fun a ↦ (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm S)).col a) := by
    refine congrArg f (funext fun a ↦ ?_)
    rw [mulVecLin_apply, mulVec_single_one]
    ext x
    simp only [col_apply, submatrix_apply, id_eq]
  rw [hf (M * X)]
  simp_rw [Matrix.col_mul_eq_mulVec_col]
  simpa only [F, AlternatingMap.compLinearMap_apply, Function.comp_def, mulVecLin_apply,
    smul_eq_mul, hright, ← hf] using F.map_col_eq_sum_det_submatrix X

/-- If `ι : a → L` and `t : c → L` together enumerate `L`, then the determinant of the
block-column matrix whose first block consists of the standard unit columns at `ι` and whose
remaining columns are `Z` equals the complementary minor `(Z.submatrix t id).det` up to the sign
of the row permutation `(Equiv.ofBijective _ h).symm.trans e.symm`. -/
theorem det_fromCols_one_submatrix_eq_sign_smul_det_submatrix {L a c R : Type*} [CommRing R]
    [Fintype L] [DecidableEq L] [Fintype c] [DecidableEq c]
    (e : L ≃ a ⊕ c) {ι : a → L} {t : c → L}
    (h : Function.Bijective (Sum.elim ι t)) (Z : Matrix L c R) :
    ((fromCols ((1 : Matrix L L R).submatrix id ι) Z).submatrix id e).det =
      Equiv.Perm.sign ((Equiv.ofBijective _ h).symm.trans e.symm) •
        (Z.submatrix t id).det := by
  classical
  have : Fintype a :=
    @Fintype.ofInjective _ (a ⊕ c) (Fintype.ofEquiv L e) Sum.inl Sum.inl_injective
  let ε : a ⊕ c ≃ L := Equiv.ofBijective _ h
  have hι : Function.Injective ι := fun i j hij ↦ Sum.inl_injective (h.injective hij)
  have hne (i : c) (j : a) : t i ≠ ι j := fun hij ↦ Sum.inr_ne_inl (h.injective hij)
  have hblock : (fromCols ((1 : Matrix L L R).submatrix id ι) Z).submatrix id e =
      ((fromBlocks 1 (Z.submatrix ι id) 0 (Z.submatrix t id)).submatrix e e).submatrix
        (ε.symm.trans e.symm) id := by
    ext x y
    obtain ⟨x, rfl⟩ := ε.surjective x
    simp only [submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    cases x <;> cases hy : e y <;> simp [ε, hy, Matrix.one_apply, hι.eq_iff, hne]
  rw [hblock, det_permute, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, one_mul,
    Units.smul_def, zsmul_eq_mul]

end Matrix
