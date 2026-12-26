/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearMap.Gram.Determinant

/-!
# Cross-discriminants of pairings

Let `B : M → N → R` be a bilinear pairing between two `R`-modules, and `u`, `v` families in `M`
and `N` indexed by the same finite type. Their **cross-discriminant** is the square
`det (B (u i) (v j)) ^ 2` of the determinant of the pairing matrix (`LinearMap.crossDiscr`).

Changing `u` and `v` by matrices `P` and `Q` multiplies the pairing determinant by
`det P * det Q`. Over `ℤ` a change of basis has determinant `±1`, so the cross-discriminant of a
pair of lattices does not depend on the two bases, although the determinant itself changes sign
under a change of basis on one side only; this is why the square is taken. Passing to sublattices
of indices `I` and `J` multiplies it by `I ^ 2 * J ^ 2`. For a bilinear form paired with itself,
the cross-discriminant of `v` and `v` is the square of the Gram determinant of `v`.

Masser and Wüstholz use the cross-discriminant of the composition pairing
`Hom(B, A) × Hom(A, B) → ℚ`, `(u, v) ↦ tr (u ∘ v)`, of two isogenous abelian varieties to bound
the degree of an isogeny between them, and it enters the regular discriminant of the endomorphism
ring of `A × B`.

## Main definitions

* `LinearMap.crossDiscr B u v`: the square of the determinant of the matrix `B (u i) (v j)`.

## Main results

* `LinearMap.crossDiscr_sum_smul`: replacing `u` and `v` by the combinations `∑ i, P i j • u i`
  and `∑ i, Q i j • v i` multiplies the cross-discriminant by `det P ^ 2 * det Q ^ 2`.
* `LinearMap.crossDiscr_eq_det_toMatrix_sq_mul`: the same formula, for families expressed in bases
  of `M` and `N`.
* `LinearMap.crossDiscr_flip`: the cross-discriminant is symmetric under exchanging the two sides.
* `LinearMap.BilinForm.crossDiscr_self`: for a bilinear form, the cross-discriminant of `v` with
  itself is the square of the Gram determinant of `v`.
* `LinearMap.crossDiscr_eq_crossDiscr`: over `ℤ`, any two pairs of bases have the same
  cross-discriminant.
* `LinearMap.crossDiscr_comp_eq_relIndex_sq_mul`: over `ℤ`, passing to sublattices of indices `I`
  and `J` multiplies the cross-discriminant by `I ^ 2 * J ^ 2`.

## References

* D. W. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math.
  IHÉS 81 (1995), §4, definition before Lemma 4.2.
-/

public section

open Matrix Module

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- The **cross-discriminant** of families `u` in `M` and `v` in `N`, indexed by the same finite
type, for a pairing `B : M → N → R`: the square of the determinant of the matrix `B (u i) (v j)`.
-/
def crossDiscr (B : M →ₗ[R] N →ₗ[R] R) (u : ι → M) (v : ι → N) : R :=
  (Matrix.of fun i j ↦ B (u i) (v j)).det ^ 2

theorem crossDiscr_def (B : M →ₗ[R] N →ₗ[R] R) (u : ι → M) (v : ι → N) :
    B.crossDiscr u v = (Matrix.of fun i j ↦ B (u i) (v j)).det ^ 2 :=
  (rfl)

/-- Exchanging the two sides of the pairing does not change the cross-discriminant. -/
@[simp]
theorem crossDiscr_flip (B : M →ₗ[R] N →ₗ[R] R) (u : ι → M) (v : ι → N) :
    B.flip.crossDiscr v u = B.crossDiscr u v := by
  rw [crossDiscr_def, crossDiscr_def, ← det_transpose]
  exact congrArg (· ^ 2) (congrArg det (Matrix.ext fun i j ↦ by simp))

/-- Reindexing both families by the same equivalence does not change their cross-discriminant. -/
@[simp]
theorem crossDiscr_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (B : M →ₗ[R] N →ₗ[R] R)
    (u : ι → M) (v : ι → N) (e : κ ≃ ι) :
    B.crossDiscr (u ∘ e) (v ∘ e) = B.crossDiscr u v := by
  rw [crossDiscr_def, crossDiscr_def, ← det_submatrix_equiv_self e]
  exact congrArg (· ^ 2) (congrArg det (Matrix.ext fun i j ↦ by simp))

/-- Scaling the pairing by `c` multiplies the cross-discriminant by `c ^ (2 * Fintype.card ι)`. -/
theorem crossDiscr_smul_left (c : R) (B : M →ₗ[R] N →ₗ[R] R) (u : ι → M) (v : ι → N) :
    (c • B).crossDiscr u v = c ^ (2 * Fintype.card ι) * B.crossDiscr u v := by
  rw [crossDiscr_def, crossDiscr_def, pow_mul', ← mul_pow, ← Matrix.det_smul]
  exact congrArg (· ^ 2) (congrArg det (Matrix.ext fun i j ↦ by simp))

/-- **The change of families formula.** Replacing `u` and `v` by the combinations
`∑ i, P i j • u i` and `∑ i, Q i j • v i` multiplies the cross-discriminant by
`det P ^ 2 * det Q ^ 2`. -/
theorem crossDiscr_sum_smul (B : M →ₗ[R] N →ₗ[R] R) (u : ι → M) (v : ι → N)
    (P Q : Matrix ι ι R) :
    B.crossDiscr (fun j ↦ ∑ i, P i j • u i) (fun j ↦ ∑ i, Q i j • v i) =
      P.det ^ 2 * Q.det ^ 2 * B.crossDiscr u v := by
  have hpair : (Matrix.of fun i j ↦ B (∑ k, P k i • u k) (∑ l, Q l j • v l)) =
      Pᵀ * (Matrix.of fun i j ↦ B (u i) (v j)) * Q := by
    ext i j
    simp only [of_apply, Matrix.mul_apply, transpose_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [crossDiscr_def, hpair, det_mul, det_mul, det_transpose, crossDiscr_def]
  ring

/-- For a bilinear form `B`, the cross-discriminant of a family `v` with itself is the square of
the Gram determinant of `v`. -/
@[simp]
theorem BilinForm.crossDiscr_self (B : LinearMap.BilinForm R M) (v : ι → M) :
    B.crossDiscr v v = B.gramDet v ^ 2 := by
  rw [crossDiscr_def, BilinForm.gramDet_def]

/-- The cross-discriminant of the bases `b` and `c` with the families expressed in them: the
change of families formula in terms of coordinate matrices. -/
theorem crossDiscr_eq_det_toMatrix_sq_mul (B : M →ₗ[R] N →ₗ[R] R) (b : Basis ι R M)
    (c : Basis ι R N) (u : ι → M) (v : ι → N) :
    B.crossDiscr u v = (b.toMatrix u).det ^ 2 * (c.toMatrix v).det ^ 2 * B.crossDiscr b c := by
  rw [← crossDiscr_sum_smul]
  simp only [Basis.sum_toMatrix_smul_self]

section Int

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- **The cross-discriminant of a pair of lattices does not depend on the bases**: any two pairs
of `ℤ`-bases of `M` and `N` have the same cross-discriminant. -/
theorem crossDiscr_eq_crossDiscr (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (b : Basis ι ℤ M) (c : Basis ι ℤ N)
    (b' : Basis ι' ℤ M) (c' : Basis ι' ℤ N) :
    B.crossDiscr b' c' = B.crossDiscr b c := by
  -- Transport `b'` and `c'` to the index type `ι`; reindexing does not change the
  -- cross-discriminant, and an integral change of basis has determinant `±1`.
  let e := b'.indexEquiv b
  have hb : (b'.reindex e : ι → M) = b' ∘ e.symm := by ext; simp
  have hc : (c'.reindex e : ι → N) = c' ∘ e.symm := by ext; simp
  rw [← crossDiscr_comp_equiv B b' c' e.symm, ← hb, ← hc,
    crossDiscr_eq_det_toMatrix_sq_mul B b c, ← b.det_apply, ← c.det_apply,
    Int.isUnit_sq (b.isUnit_det _), Int.isUnit_sq (c.isUnit_det _), one_mul, one_mul]

/-- The square of the index of a sublattice `P' ≤ P` is the square of the determinant of the
coordinates of a basis of `P'` in a basis of `P`. -/
private theorem relIndex_sq_eq_det_toMatrix_sq {E : Type*} [AddCommGroup E] {P' P : Submodule ℤ E}
    (h : P' ≤ P) (d' : Basis ι ℤ P') (d : Basis ι ℤ P) :
    (P'.toAddSubgroup.relIndex P.toAddSubgroup : ℤ) ^ 2 =
      (d.toMatrix (Submodule.inclusion h ∘ d')).det ^ 2 := by
  -- `P'` and `P` are the submodules `P'.toAddSubgroup.toIntSubmodule` and
  -- `P.toAddSubgroup.toIntSubmodule` up to definitional unfolding, so `d'` and `d` are bases of
  -- these. The family `fun i ↦ ⟨d' i, _⟩` in `AddSubgroup.relIndex_eq_natAbs_det` is
  -- `Submodule.inclusion h ∘ d'` by definition.
  have h' : P'.toAddSubgroup.relIndex P.toAddSubgroup =
      (d.toMatrix (Submodule.inclusion h ∘ d')).det.natAbs :=
    (AddSubgroup.relIndex_eq_natAbs_det _ _ h d' d).trans <|
      congrArg Int.natAbs (d.det_apply (Submodule.inclusion h ∘ d'))
  rw [h', Int.natCast_natAbs, sq_abs]

omit [DecidableEq ι] in
/-- A basis of a sublattice `P' ≤ P`, viewed in the ambient module, is the combination of a basis of
`P` given by its coordinate matrix. -/
private theorem subtype_comp_eq_sum_toMatrix_smul {E : Type*} [AddCommGroup E]
    {P' P : Submodule ℤ E} (h : P' ≤ P) (d' : Basis ι ℤ P') (d : Basis ι ℤ P) :
    P'.subtype ∘ d' =
      fun j ↦ ∑ i, d.toMatrix (Submodule.inclusion h ∘ d') i j • P.subtype (d i) := by
  ext j
  simp only [Function.comp_apply, ← map_smul, ← map_sum, d.sum_toMatrix_smul_self]
  simp only [Submodule.subtype_apply, Submodule.coe_inclusion]

/-- **The cross-discriminant of a pair of sublattices.** If `L' ≤ L` are lattices in `M` and
`N' ≤ N₀` lattices in `N`, all four with bases indexed by the same finite type, then the
cross-discriminant of the bases of `L'` and `N'` is `[L : L'] ^ 2 * [N₀ : N'] ^ 2` times that of
the bases of `L` and `N₀`. -/
theorem crossDiscr_comp_eq_relIndex_sq_mul (B : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {L' L : Submodule ℤ M}
    {N' N₀ : Submodule ℤ N} (hL : L' ≤ L) (hN : N' ≤ N₀) (b' : Basis ι ℤ L') (b : Basis ι ℤ L)
    (c' : Basis ι ℤ N') (c : Basis ι ℤ N₀) :
    B.crossDiscr (L'.subtype ∘ b') (N'.subtype ∘ c') =
      (L'.toAddSubgroup.relIndex L.toAddSubgroup : ℤ) ^ 2 *
        (N'.toAddSubgroup.relIndex N₀.toAddSubgroup : ℤ) ^ 2 *
        B.crossDiscr (L.subtype ∘ b) (N₀.subtype ∘ c) := by
  rw [subtype_comp_eq_sum_toMatrix_smul hL b' b, subtype_comp_eq_sum_toMatrix_smul hN c' c,
    crossDiscr_sum_smul, relIndex_sq_eq_det_toMatrix_sq hL b' b,
    relIndex_sq_eq_det_toMatrix_sq hN c' c]
  rfl

end Int

end LinearMap
