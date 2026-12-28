/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import Mathlib.Basic.Sign.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Grade-zero parts and their isotropic splittings

Let `A` be an invertible hermitian Gram matrix on a finite index set `ι` over a commutative star
ring `R`, equipped with integer weights `wt : ι → ℤ` such that `A` pairs
only opposite weights (`A a b ≠ 0 → wt a + wt b = 0`). A **grade-zero part**
(`TauCeti.GradeZeroPart A A₀ wt`) is a rational isometry `incl : Matrix ι ι₀ R` from an invertible
Gram matrix `A₀` onto the span of the basis vectors of weight zero, together with a labelling
`index : ι₀ ↪ ι` of the weight-zero indices.

Because `A` conjugates the projection onto positive weights to the projection onto negative
weights, both projections have the same characteristic polynomial, so over any nontrivial ring `R`
there are equally many basis indices of positive and negative weight
(`TauCeti.GradeZeroPart.card_pos_eq_card_neg`), and `A⁻¹` vanishes on pairs of
positive-weight indices (`TauCeti.GradeZeroPart.inv_apply_eq_zero_of_pos`). Consequently, the
positive-weight basis vectors form an isotropic frame `k` with dual frame `l = A⁻¹ k`, giving an
isotropic splitting `TauCeti.GradeZeroPart.splitting` of `A` over `A₀`.

When all weights `wt i` are even and `Y'` is a grading of an invertible hermitian Gram matrix `J'`
with definite part `X'` and an even-length string, the difference `wt r.1 - Y'.grade r.2` vanishes
only on `ι₀ × X'`, so `TauCeti.GradeZeroPart.hom` lifts `GradeZeroPart A A₀ wt` to a grade-zero
part of the map-space Gram matrix `A ⊗ₖ J'⁻¹ᵀ` over `A₀ ⊗ₖ 1_{X'}`.

## Main definitions

* `TauCeti.GradeZeroPart`: a weight-zero isometry onto the grade-zero subspace of a weighted
  Gram matrix.
* `TauCeti.GradeZeroPart.splitting`: the isotropic splitting of `A` over `A₀` along the
  positive-weight basis vectors.
* `TauCeti.GradeZeroPart.hom`: the induced grade-zero part of `A ⊗ₖ J'⁻¹ᵀ` over `A₀ ⊗ₖ 1_{X'}`
  for an even-string grading `Y'` of `J'`.

## Attribution

Adapted from `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting` and
`New.Seesaw.GradeZeroPart.hom` in `src/New/UpperBound/Seesaw/EdgePairEvaluation.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC; also in
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`). Here the
construction is formulated at the matrix level over a commutative star ring rather than for
framed hermitian spaces over a CM field.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace TauCeti

variable {R ι ι₀ : Type*} [CommRing R] [StarRing R] [Fintype ι] [DecidableEq ι]
  [Fintype ι₀] [DecidableEq ι₀]

/-- For integer weights `wt : ι → ℤ` on the basis of an invertible hermitian Gram matrix `A`,
pairing only opposite weights: an isometry `incl` from an invertible Gram matrix `A₀` onto the
span of the weight-zero basis vectors, with `index` labelling the weight-zero indices. -/
structure GradeZeroPart (A : Matrix ι ι R) (A₀ : Matrix ι₀ ι₀ R) (wt : ι → ℤ) where
  /-- An injection labelling the indices of weight zero by `ι₀`. -/
  index : ι₀ ↪ ι
  /-- The image of `index` is the set of indices of weight zero. -/
  mem_range_index (i : ι) : i ∈ Set.range index ↔ wt i = 0
  /-- The matrix of the inclusion of the weight-zero part. -/
  incl : Matrix ι ι₀ R
  /-- The inclusion has no component along basis vectors of nonzero weight. -/
  incl_eq_zero (a : ι) (b : ι₀) : wt a ≠ 0 → incl a b = 0
  /-- The ambient Gram matrix is hermitian. -/
  isHermitian : A.IsHermitian
  /-- The ambient Gram matrix is invertible. -/
  isUnit : IsUnit A
  /-- The core Gram matrix is invertible. -/
  isUnit_core : IsUnit A₀
  /-- The inclusion pulls `A` back to `A₀`. -/
  gram_incl : inclᴴ * A * incl = A₀
  /-- `A` pairs two basis vectors only if their weights sum to zero. -/
  grade_add_eq_zero (a b : ι) : A a b ≠ 0 → wt a + wt b = 0

namespace GradeZeroPart

variable {A : Matrix ι ι R} {A₀ : Matrix ι₀ ι₀ R} {wt : ι → ℤ}

/-- Two grade-zero parts with the same index injection and inclusion matrix are equal. -/
@[ext]
theorem ext {Z Z' : GradeZeroPart A A₀ wt} (hindex : Z.index = Z'.index)
    (hincl : Z.incl = Z'.incl) : Z = Z' := by
  cases Z
  cases Z'
  simp_all

/-- `A` vanishes at two indices whose weights do not sum to zero. -/
theorem apply_eq_zero_of_add_ne_zero (Z : GradeZeroPart A A₀ wt) {a b : ι}
    (hab : wt a + wt b ≠ 0) : A a b = 0 :=
  by_contra fun h ↦ hab (Z.grade_add_eq_zero a b h)

/-- `A` intertwines the diagonal projections onto positive and negative weights. -/
theorem proj_pos_mul (Z : GradeZeroPart A A₀ wt) :
    (diagonal fun i : ι ↦ if 0 < wt i then (1 : R) else 0) * A =
      A * diagonal fun i : ι ↦ if wt i < 0 then (1 : R) else 0 := by
  ext a b
  by_cases hab : wt a + wt b = 0
  · simp [show 0 < wt a ↔ wt b < 0 by omega]
  · simp [Z.apply_eq_zero_of_add_ne_zero hab]

/-- The inverse of `A` vanishes at two indices of positive weight. -/
theorem inv_apply_eq_zero_of_pos (Z : GradeZeroPart A A₀ wt) {a b : ι} (ha : 0 < wt a)
    (hb : 0 < wt b) : A⁻¹ a b = 0 := by
  set P : Matrix ι ι R := diagonal fun i : ι ↦ if 0 < wt i then 1 else 0
  set Q : Matrix ι ι R := diagonal fun i : ι ↦ if wt i < 0 then 1 else 0
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp Z.isUnit
  have hconj : A⁻¹ * P = Q * A⁻¹ := calc
    A⁻¹ * P = A⁻¹ * (P * A * A⁻¹) := by
      rw [Matrix.mul_assoc P, mul_nonsing_inv A hA, Matrix.mul_one]
    _ = Q * A⁻¹ := by
      rw [Z.proj_pos_mul, Matrix.mul_assoc A, ← Matrix.mul_assoc A⁻¹,
        nonsing_inv_mul A hA, Matrix.one_mul]
  simpa [P, Q, hb, ha.not_gt] using congrFun (congrFun hconj a) b

/-- Over any nontrivial ring, there are as many basis indices of positive weight as of negative
weight. -/
theorem card_pos_eq_card_neg [Nontrivial R] (Z : GradeZeroPart A A₀ wt) :
    Fintype.card {i : ι // 0 < wt i} = Fintype.card {i : ι // wt i < 0} := by
  set P : Matrix ι ι R := diagonal fun i : ι ↦ if 0 < wt i then 1 else 0
  set Q : Matrix ι ι R := diagonal fun i : ι ↦ if wt i < 0 then 1 else 0
  have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp Z.isUnit
  have hcp : P.charpoly = Q.charpoly := calc
    P.charpoly = (P * A * A⁻¹).charpoly := by
      rw [Matrix.mul_assoc, mul_nonsing_inv A hA, Matrix.mul_one]
    _ = Q.charpoly := by
      rw [Z.proj_pos_mul, Matrix.mul_assoc, Matrix.charpoly_mul_comm A, Matrix.mul_assoc,
        nonsing_inv_mul A hA, Matrix.mul_one]
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hmap := congrArg (Polynomial.map (Ideal.Quotient.mk 𝔪)) hcp
  have hdiag (p : ι → Prop) [DecidablePred p] :
      (diagonal fun i : ι ↦ if p i then (1 : R) else 0).charpoly.map (Ideal.Quotient.mk 𝔪) =
        (Polynomial.X - 1 : Polynomial (R ⧸ 𝔪)) ^ Fintype.card {i : ι // p i} *
          Polynomial.X ^ Fintype.card {i : ι // ¬ p i} := by
    rw [Matrix.charpoly_diagonal, Polynomial.map_prod, Fintype.card_subtype, Fintype.card_subtype,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
    congr 1
    · rw [Finset.prod_eq_pow_card]
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
    · rw [Finset.prod_eq_pow_card]
      intro i hi
      simp [(Finset.mem_filter.mp hi).2]
  rw [hdiag (fun i ↦ 0 < wt i), hdiag (fun i ↦ wt i < 0)] at hmap
  have hrm (a b : ℕ) :
      ((Polynomial.X - 1 : Polynomial (R ⧸ 𝔪)) ^ a * Polynomial.X ^ b).rootMultiplicity 1 = a := by
    have hne : ((Polynomial.X - 1 : Polynomial (R ⧸ 𝔪)) ^ a * Polynomial.X ^ b) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1))
        (pow_ne_zero _ Polynomial.X_ne_zero)
    rw [Polynomial.rootMultiplicity_mul hne, ← Polynomial.C_1,
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h ↦ by simp [Polynomial.IsRoot] at h),
      add_zero]
  simpa only [hrm] using congrArg (Polynomial.rootMultiplicity (1 : R ⧸ 𝔪)) hmap

/-- The **isotropic splitting** of `A` over its grade-zero part `A₀`: the isotropic frame `k`
consists of the positive-weight basis vectors, its dual frame is `l = A⁻¹ k`, and the core
embedding is `Z.incl`. -/
def splitting [Nontrivial R] (Z : GradeZeroPart A A₀ wt) :
    IsotropicSplitting A A₀ {i : ι // 0 < wt i} where
  k := (1 : Matrix ι ι R).submatrix id Subtype.val
  l := A⁻¹ * (1 : Matrix ι ι R).submatrix id Subtype.val
  ι := Z.incl
  isHermitian := Z.isHermitian
  isUnit_core := Z.isUnit_core
  gram_kk := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    exact Z.apply_eq_zero_of_add_ne_zero (by omega)
  gram_ll := by
    have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp Z.isUnit
    rw [conjTranspose_mul, Z.isHermitian.inv.eq, Matrix.mul_assoc _ A⁻¹,
      nonsing_inv_mul A hA, Matrix.mul_one, ← Matrix.mul_assoc]
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    exact Z.inv_apply_eq_zero_of_pos a.property b.property
  gram_lk := by
    have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp Z.isUnit
    rw [conjTranspose_mul, Z.isHermitian.inv.eq, Matrix.mul_assoc _ A⁻¹,
      nonsing_inv_mul A hA, Matrix.mul_one]
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff]
  gram_ιι := Z.gram_incl
  gram_ιk := by
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : wt x = 0
    · rw [Z.apply_eq_zero_of_add_ne_zero (by omega), mul_zero]
    · rw [Z.incl_eq_zero x a hx, star_zero, zero_mul]
  gram_ιl := by
    have hA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp Z.isUnit
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, mul_nonsing_inv A hA, Matrix.one_mul]
    ext a b
    simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply,
      Matrix.zero_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Z.incl_eq_zero b.val a b.property.ne', star_zero]
  card_eq := by
    have htotal : Fintype.card ι = Fintype.card {i : ι // wt i = 0} +
        (Fintype.card {i : ι // wt i < 0} + Fintype.card {i : ι // 0 < wt i}) := by
      have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (SignType.sign ∘ wt))
      simp only [Fintype.card_sigma, SignType.univ_eq, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true, Finset.sum_singleton,
        Function.comp_apply, sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff] at h
      omega
    have hzero : Fintype.card {i : ι // wt i = 0} = Fintype.card ι₀ := by
      simpa only [← Z.mem_range_index] using Fintype.card_range Z.index
    have hpos := Z.card_pos_eq_card_neg
    omega

@[simp]
theorem splitting_k [Nontrivial R] (Z : GradeZeroPart A A₀ wt) :
    Z.splitting.k = (1 : Matrix ι ι R).submatrix id Subtype.val :=
  (rfl)

@[simp]
theorem splitting_l [Nontrivial R] (Z : GradeZeroPart A A₀ wt) :
    Z.splitting.l = A⁻¹ * (1 : Matrix ι ι R).submatrix id Subtype.val :=
  (rfl)

@[simp]
theorem splitting_ι [Nontrivial R] (Z : GradeZeroPart A A₀ wt) : Z.splitting.ι = Z.incl :=
  (rfl)

/-- If `Z` is a grade-zero part of `A` over `A₀` with all weights even, and `Y'` is a grading of
an invertible hermitian Gram matrix `J'` with definite part `X'` and an even-length string, then
`A₀ ⊗ₖ 1_{X'}` is the grade-zero part of `A ⊗ₖ J'⁻¹ᵀ` for the weights
`r ↦ wt r.1 - Y'.grade r.2`. -/
def hom {ι' X' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype X'] [DecidableEq X']
    {J' : Matrix ι' ι' R} {s' : ℕ} {N c : R} (Z : GradeZeroPart A A₀ wt)
    (Y' : J'.Grading X' s' N c) (hJ' : J'.IsHermitian) (huJ' : IsUnit J')
    (hs' : Even s') (hw : ∀ i : ι, Even (wt i)) :
    GradeZeroPart (A ⊗ₖ J'⁻¹ᵀ) (A₀ ⊗ₖ (1 : Matrix X' X' R))
      fun r : ι × ι' ↦ wt r.1 - Y'.grade r.2 where
  index := Z.index.prodMap (Function.Embedding.inl.trans Y'.indexEquiv.symm.toEmbedding)
  mem_range_index r := by
    rcases r with ⟨i, j⟩
    constructor
    · rintro ⟨⟨a, x⟩, h⟩
      have h1 : Z.index a = i := congrArg Prod.fst h
      have h2 : Y'.indexEquiv.symm (.inl x) = j := congrArg Prod.snd h
      rw [← h1, ← h2, Y'.grade_symm_inl, sub_zero]
      exact (Z.mem_range_index _).mp ⟨a, rfl⟩
    · intro hsub
      rcases hj : Y'.indexEquiv j with x | b
      · have hj' : j = Y'.indexEquiv.symm (.inl x) := (Y'.indexEquiv.symm_apply_eq.mpr hj.symm).symm
        rw [hj', Y'.grade_symm_inl, sub_zero] at hsub
        obtain ⟨a, ha⟩ := (Z.mem_range_index i).mpr hsub
        exact ⟨(a, x), Prod.ext ha hj'.symm⟩
      · exfalso
        have hj' : j = Y'.indexEquiv.symm (.inr b) := (Y'.indexEquiv.symm_apply_eq.mpr hj.symm).symm
        rw [hj', Y'.grade_symm_inr] at hsub
        obtain ⟨k, hk⟩ := hs'
        obtain ⟨m, hm⟩ := hw i
        dsimp only at hsub
        have : (s' : ℤ) = (k : ℤ) + k := by exact_mod_cast hk
        omega
  incl := Z.incl ⊗ₖ ((1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl)
  incl_eq_zero r b hr := by
    rcases r with ⟨i, j⟩
    rcases b with ⟨a, x⟩
    simp only [kroneckerMap_apply, submatrix_apply, Matrix.one_apply]
    by_cases hj : Y'.indexEquiv j = Sum.inl x
    · have hj' : j = Y'.indexEquiv.symm (.inl x) := (Y'.indexEquiv.symm_apply_eq.mpr hj.symm).symm
      rw [hj', Y'.grade_symm_inl, sub_zero] at hr
      rw [Z.incl_eq_zero i a hr, zero_mul]
    · simp [hj]
  isHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, Z.isHermitian.eq, hJ'.inv.transpose.eq]
  isUnit := Matrix.IsUnit.kronecker Z.isUnit
    ((isUnit_transpose _).mpr (isUnit_nonsing_inv_iff.mpr huJ'))
  isUnit_core := Matrix.IsUnit.kronecker Z.isUnit_core isUnit_one
  gram_incl := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Z.gram_incl]
    congr 1
    have hinv : J'⁻¹ᵀ *
        ((1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl) =
        (1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl := by
      have hJ'Tdet : IsUnit J'ᵀ.det := by
        rw [det_transpose]
        exact (isUnit_iff_isUnit_det J').mp huJ'
      have hmul : J'ᵀ *
          ((1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl) =
          (1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl := by
        ext j x
        rw [Matrix.mul_apply, Fintype.sum_eq_single (Y'.indexEquiv.symm (.inl x))]
        · rcases hj : Y'.indexEquiv j with y | b <;>
            simp [Matrix.transpose_apply, Y'.gram_apply, hj, Matrix.one_apply, eq_comm]
        · intro k hk
          simp [show Y'.indexEquiv k ≠ Sum.inl x from
            fun h ↦ hk (Y'.indexEquiv.symm_apply_eq.mpr h.symm).symm]
      rw [transpose_nonsing_inv]
      conv_lhs => rw [← hmul]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hJ'Tdet, Matrix.one_mul]
    rw [Matrix.mul_assoc, hinv]
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_eq_single (Y'.indexEquiv.symm (.inl x))]
    · simp [Matrix.one_apply]
    · intro k hk
      simp [Matrix.one_apply, show Y'.indexEquiv k ≠ Sum.inl x from
        fun h ↦ hk (Y'.indexEquiv.symm_apply_eq.mpr h.symm).symm]
  grade_add_eq_zero r₁ r₂ hne := by
    simp only [kroneckerMap_apply, transpose_apply] at hne
    have h1 : A r₁.1 r₂.1 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : J'⁻¹ r₂.2 r₁.2 ≠ 0 := right_ne_zero_of_mul hne
    have hg1 := Z.grade_add_eq_zero r₁.1 r₂.1 h1
    have hg2 : Y'.grade r₂.2 + Y'.grade r₁.2 = 0 :=
      by_contra fun h ↦ h2 (Y'.inv_gram_apply_eq_zero_of_grade_add_ne_zero h)
    omega

@[simp]
theorem hom_index {ι' X' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype X'] [DecidableEq X']
    {J' : Matrix ι' ι' R} {s' : ℕ} {N c : R} (Z : GradeZeroPart A A₀ wt)
    (Y' : J'.Grading X' s' N c) (hJ' : J'.IsHermitian) (huJ' : IsUnit J')
    (hs' : Even s') (hw : ∀ i : ι, Even (wt i)) :
    (Z.hom Y' hJ' huJ' hs' hw).index =
      Z.index.prodMap (Function.Embedding.inl.trans Y'.indexEquiv.symm.toEmbedding) :=
  (rfl)

@[simp]
theorem hom_incl {ι' X' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype X'] [DecidableEq X']
    {J' : Matrix ι' ι' R} {s' : ℕ} {N c : R} (Z : GradeZeroPart A A₀ wt)
    (Y' : J'.Grading X' s' N c) (hJ' : J'.IsHermitian) (huJ' : IsUnit J')
    (hs' : Even s') (hw : ∀ i : ι, Even (wt i)) :
    (Z.hom Y' hJ' huJ' hs' hw).incl =
      Z.incl ⊗ₖ ((1 : Matrix (X' ⊕ Fin s') (X' ⊕ Fin s') R).submatrix Y'.indexEquiv Sum.inl) :=
  (rfl)

end GradeZeroPart

end TauCeti
