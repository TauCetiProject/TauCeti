/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Mixed discriminants

The mixed discriminant of a family `A : n → Matrix n n R` of square matrices, one for each index,
is the sum over the permutations `σ` of `n` of the determinant of the matrix whose `i`-th row is
the `i`-th row of `A (σ i)`. It is the full polarization of the determinant: it is linear in each
matrix, symmetric, and takes the value `(#n)! * det A` at the constant family `A`. Many texts
divide by `(#n)!`; without the division it makes sense over every commutative ring, and it matches
the normalization of `TauCeti.mixedVolume`, which is `n!` times the volume on the diagonal.

By polarization the mixed discriminant is the alternating sum of the determinants of the sums of
subfamilies (`Matrix.mixedDiscriminant_eq_sum_neg_one_pow`). The mixed discriminant of rank one
matrices `u i (v i)ᵀ` is `det u * det v` (`Matrix.mixedDiscriminant_vecMulVec`), so the mixed
discriminant of positive semidefinite matrices is nonnegative
(`Matrix.mixedDiscriminant_nonneg`).

## Main definitions

* `Matrix.mixedDiscriminant n R`: the mixed discriminant, as a multilinear map.

## References

* A. D. Aleksandrov, *Zur Theorie der gemischten Volumina von konvexen Körpern IV: Die gemischten
  Diskriminanten und die gemischten Volumina*, Mat. Sbornik 3 (1938), 227–251.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014, §5.5.
-/

public section

open scoped ComplexOrder Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

variable (n R) in
/-- The multilinear map sending a family `A` of matrices to the determinant of the matrix whose
`i`-th row is the `i`-th row of `A i`. -/
private noncomputable def detRows : MultilinearMap (RingHom.id R) (fun _ : n => Matrix n n R) R :=
  detRowAlternating.toMultilinearMap.compLinearMap
    fun i => LinearMap.proj i ∘ₗ (ofLinearEquiv R).symm.toLinearMap

private theorem detRows_apply (A : n → Matrix n n R) :
    detRows n R A = det (of fun i => A i i) := by
  simp only [detRows, MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_ofLinearEquiv_symm,
    LinearMap.proj_apply, detRowAlternating_apply]
  refine congrArg det ?_
  ext i j
  simp only [of_apply, of_symm_apply]

variable (n R) in
/-- The mixed discriminant of a family `A : n → Matrix n n R`: the sum over the permutations `σ`
of `n` of the determinant of the matrix whose `i`-th row is the `i`-th row of `A (σ i)`. It is
`(#n)!` times the mixed discriminant of the texts that normalize it to be `det` on the diagonal. -/
noncomputable def mixedDiscriminant :
    MultilinearMap (RingHom.id R) (fun _ : n => Matrix n n R) R :=
  ∑ σ : Equiv.Perm n, (detRows n R).domDomCongr σ

/-- The defining formula for the mixed discriminant. -/
theorem mixedDiscriminant_apply (A : n → Matrix n n R) :
    mixedDiscriminant n R A = ∑ σ : Equiv.Perm n, det (of fun i => A (σ i) i) := by
  simp only [mixedDiscriminant, sum_apply, MultilinearMap.domDomCongr_apply, detRows_apply]

/-- The mixed discriminant is symmetric in its arguments. -/
theorem mixedDiscriminant_comp_perm (A : n → Matrix n n R) (τ : Equiv.Perm n) :
    mixedDiscriminant n R (A ∘ τ) = mixedDiscriminant n R A := by
  simp only [mixedDiscriminant_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => by simp

/-- On the diagonal the mixed discriminant is `(#n)!` times the determinant. -/
@[simp]
theorem mixedDiscriminant_const (A : Matrix n n R) :
    mixedDiscriminant n R (fun _ => A) = (Fintype.card n).factorial * A.det := by
  have h : (of fun i => A i) = A := by
    ext i j
    rw [of_apply]
  simp [mixedDiscriminant_apply, Fintype.card_perm, h]

/-- **Polarization of the determinant.** The mixed discriminant is the alternating sum of the
determinants of the sums of subfamilies. -/
theorem mixedDiscriminant_eq_sum_neg_one_pow (A : n → Matrix n n R) :
    mixedDiscriminant n R A =
      ∑ I : Finset n, (-1) ^ (Fintype.card n + #I) * det (∑ i ∈ I, A i) := by
  have h := (detRows n R).sum_neg_one_pow_card_smul_apply_sum_compl A
  simp only [detRows_apply] at h
  rw [mixedDiscriminant_apply]
  refine h.symm.trans (Fintype.sum_equiv (compl_involutive.toPerm _) _ _ fun S => ?_)
  have hS := S.card_le_univ
  rw [Function.Involutive.coe_toPerm, Finset.card_compl,
    show Fintype.card n + (Fintype.card n - #S) = #S + 2 * (Fintype.card n - #S) by omega,
    pow_add, pow_mul]
  have hrows : (of fun i => (∑ j ∈ Sᶜ, A j) i) = ∑ j ∈ Sᶜ, A j := by
    ext i j
    rw [of_apply]
  simp only [hrows, even_two, Even.neg_pow, one_pow, mul_one, smul_eq_mul]

/-- The mixed discriminant of the rank one matrices `u i (v i)ᵀ` is the product of the determinants
of the matrices with rows `u i` and `v i`. -/
theorem mixedDiscriminant_vecMulVec (u v : Matrix n n R) :
    mixedDiscriminant n R (fun i => vecMulVec (u i) (v i)) = u.det * v.det := by
  have h (σ : Equiv.Perm n) : det (of fun i => vecMulVec (u (σ i)) (v (σ i)) i) =
      (Equiv.Perm.sign σ * ∏ i, u (σ i) i) * v.det := by
    have hrows : (of fun i => vecMulVec (u (σ i)) (v (σ i)) i) =
        of fun i j => u (σ i) i * v.submatrix σ id i j := by
      ext i j
      simp [vecMulVec_apply]
    rw [hrows, det_mul_column, det_permute]
    ring
  rw [mixedDiscriminant_apply, Finset.sum_congr rfl fun σ _ => h σ, ← Finset.sum_mul,
    ← det_apply']

/-- The mixed discriminant of positive semidefinite matrices is nonnegative. -/
theorem mixedDiscriminant_nonneg {𝕜 : Type*} [RCLike 𝕜] {A : n → Matrix n n 𝕜}
    (hA : ∀ i, (A i).PosSemidef) :
    0 ≤ mixedDiscriminant n 𝕜 A := by
  choose m v hv using fun i => posSemidef_iff_eq_sum_vecMulVec.1 (hA i)
  rw [funext hv, MultilinearMap.map_sum]
  refine Finset.sum_nonneg fun w _ => ?_
  -- The rank one matrices contribute `det V * star (det V)`, where `V` has rows `v i (w i)`.
  set V : Matrix n n 𝕜 := of fun i => v i (w i)
  have h := mixedDiscriminant_vecMulVec V (V.map star)
  have hrow (i : n) : V i = v i (w i) := by
    ext j
    simp only [V, of_apply]
  have hrow_star (i : n) : V.map star i = star (v i (w i)) := by
    ext j
    simp only [V, Matrix.map_apply, of_apply, Pi.star_apply]
  simp only [hrow, hrow_star] at h
  rw [show (V.map star).det = star V.det by
    rw [← det_conjTranspose, Matrix.conjTranspose, transpose_map, det_transpose]] at h
  exact (mul_star_self_nonneg V.det).trans_eq h.symm

end Matrix
