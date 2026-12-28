/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Cramer bases of matrix kernels

Let `A` be a matrix with columns indexed by `n`, and let `A_{P,Q}` be a square submatrix of `A`,
with rows `P` and columns `Q`, and determinant `δ`. For every column `j`, the *Cramer kernel
vector* `Matrix.cramerKerVec A P Q j` is `δ eⱼ - x`, where `x` is supported on the columns `Q` and
`x_Q = cramer A_{P,Q} A_{P,j}` is the Cramer solution of `A_{P,Q} x_Q = δ A_{P,j}`. It lies in the
kernel of the rows `P` of `A` over every commutative ring
(`Matrix.submatrix_mulVec_cramerKerVec`), it vanishes for `j` in `Q`, and away from `Q` it is
`δ eⱼ`. Like Cramer's rule (`RingHom.map_cramer`, in `TauCeti.LinearAlgebra.Matrix.Adjugate.Basic`),
the Cramer kernel vectors commute with ring homomorphisms applied to the entries
(`RingHom.map_cramerKerVec`).

Over a field, if `δ ≠ 0` and `A_{P,Q}` has size the rank of `A`, the rows `P` of `A` have the same
kernel as `A`, and the Cramer kernel vectors of the columns outside `Q` form a basis of the kernel
of `A` (`Matrix.linearIndependent_cramerKerVec`, `Matrix.span_cramerKerVec_eq_ker`); this uses
`Matrix.ker_mulVecLin_submatrix_eq_of_rank_eq` from `TauCeti.LinearAlgebra.Matrix.Rank`. Every
coordinate of a Cramer kernel vector is zero or, up to sign, a minor of `A` of the size of
`A_{P,Q}`, so an entrywise bound `M` on `A` bounds it by `r! Mʳ`, where `r` is that size
(`Matrix.abv_cramerKerVec_le`).

Consequently, the kernel over `ℚ` of an integer matrix of rank `r` whose entries have absolute
value at most `M` has a basis of integer vectors whose entries have absolute value at most `r! Mʳ`
(`Matrix.exists_int_basis_ker`). This bound is what makes kernels, and the linear algebra built
on them, effective over `ℚ`: it controls the heights of subspaces cut out by integer equations.

## Main definitions

* `Matrix.cramerKerVec`: the Cramer kernel vector of a column with respect to a square submatrix.

## Main results

* `Matrix.submatrix_mulVec_cramerKerVec`: the Cramer kernel vectors are killed by the rows `P`.
* `Matrix.cramerKerVec_apply_embedding_eq_neg_det`: for `j` outside `Q`, the coordinate at a column
  of `Q` is minus the determinant of `A_{P,Q}` with that column replaced by the column `j` of `A`.
* `Matrix.cramerKerVec_apply_eq_zero_or_eq_det_or_eq_neg_det` and
  `Matrix.det_dvd_cramerKerVec_apply`: every coordinate is zero, `δ`, or minus such a determinant,
  so `δ` divides every coordinate if it divides all these determinants.
* `Matrix.linearIndependent_cramerKerVec` and `Matrix.span_cramerKerVec_eq_ker`: the Cramer
  kernel vectors of the columns outside `Q` form a basis of the kernel of `A`.
* `Matrix.mulVec_cramerKerVec_eq_zero`: in that situation, every Cramer kernel vector lies in the
  kernel of `A`.
* `Matrix.abv_cramerKerVec_le`: the entries of a Cramer kernel vector are bounded by `r! Mʳ`.
* `Matrix.exists_int_basis_ker`: the kernel over `ℚ` of an integer matrix of rank `r` with entries
  at most `M` has a basis of integer vectors with entries at most `r! Mʳ`.

## References

* A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 3.
-/

public section

open Function

namespace Matrix

section CramerKerVec

variable {R S m n κ : Type*} [DecidableEq n] [Fintype κ] [DecidableEq κ]

section CommRing

variable [CommRing R]

/-- The *Cramer kernel vector* of the column `j` of `A` with respect to the square submatrix
`A_{P,Q}` of `A` on the rows `P` and the columns `Q`: the vector `δ eⱼ - x`, where
`δ = det A_{P,Q}` and `x` is supported on `Q`, with `x_Q = cramer A_{P,Q} A_{P,j}`. It lies in the
kernel of the rows `P` of `A` (`Matrix.submatrix_mulVec_cramerKerVec`). -/
noncomputable def cramerKerVec (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) (j : n) : n → R :=
  (A.submatrix P Q).det • Pi.single j 1 - extend Q (cramer (A.submatrix P Q) fun a ↦ A (P a) j) 0

/-- A Cramer kernel vector is killed by the rows `P` of `A`. -/
@[simp]
theorem submatrix_mulVec_cramerKerVec [Fintype n] (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n)
    (j : n) : A.submatrix P id *ᵥ A.cramerKerVec P Q j = 0 := by
  ext a
  simp [cramerKerVec, mulVec_sub, mulVec_smul, mulVec_extend_zero Q.injective, mulVec_cramer]

/-- Off the columns `Q`, the Cramer kernel vector of a column `j` outside `Q` is
`det A_{P,Q}` at `j`. -/
@[simp]
theorem cramerKerVec_apply_self (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) {j : n}
    (hj : j ∉ Set.range Q) : A.cramerKerVec P Q j j = (A.submatrix P Q).det := by
  simp [cramerKerVec, extend_apply' _ _ _ hj]

/-- Off the columns `Q`, the Cramer kernel vector of a column `j` vanishes away from `j`. -/
@[simp]
theorem cramerKerVec_apply_of_ne (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) (j : n) {k : n}
    (hk : k ∉ Set.range Q) (hkj : k ≠ j) : A.cramerKerVec P Q j k = 0 := by
  simp [cramerKerVec, extend_apply' _ _ _ hk, hkj]

/-- On the columns `Q`, the Cramer kernel vector of a column `j` outside `Q` is minus
`cramer A_{P,Q} A_{P,j}`, the Cramer solution of `A_{P,Q} x = δ A_{P,j}` with
`δ = det A_{P,Q}`. -/
@[simp]
theorem cramerKerVec_apply_embedding (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) {j : n}
    (hj : j ∉ Set.range Q) (a : κ) :
    A.cramerKerVec P Q j (Q a) = -cramer (A.submatrix P Q) (fun b ↦ A (P b) j) a := by
  have : Q a ≠ j := fun h ↦ hj ⟨a, h⟩
  simp [cramerKerVec, Q.injective.extend_apply, this]

/-- The Cramer kernel vector of a column in `Q` vanishes. -/
@[simp]
theorem cramerKerVec_embedding (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) (a : κ) :
    A.cramerKerVec P Q (Q a) = 0 := by
  rw [cramerKerVec, cramer_row_self (A.submatrix P Q) (fun b ↦ A (P b) (Q a)) a fun _ ↦ rfl,
    Q.injective.extend_single, sub_eq_zero]
  ext k
  simp [Pi.single_apply]

/-- For a column `j` outside `Q`, the coordinate at `Q a` of its Cramer kernel vector is minus the
determinant of `A_{P,Q}` with the column `Q a` replaced by the column `j` of `A`. -/
theorem cramerKerVec_apply_embedding_eq_neg_det (A : Matrix m n R) (P : κ → m) (Q : κ ↪ n) {j : n}
    (hj : j ∉ Set.range Q) (a : κ) :
    A.cramerKerVec P Q j (Q a) = -(A.submatrix P (update Q a j)).det := by
  rw [cramerKerVec_apply_embedding A P Q hj, cramer_apply, updateCol_submatrix_eq_submatrix_update]

/-- Every coordinate of the Cramer kernel vector of a column `j` is zero, the minor `det A_{P,Q}`,
or minus the determinant of `A_{P,Q}` with one of its columns replaced by the column `j` of `A`. -/
theorem cramerKerVec_apply_eq_zero_or_eq_det_or_eq_neg_det (A : Matrix m n R) (P : κ → m)
    (Q : κ ↪ n) (j k : n) :
    A.cramerKerVec P Q j k = 0 ∨ A.cramerKerVec P Q j k = (A.submatrix P Q).det ∨
      ∃ a, A.cramerKerVec P Q j k = -(A.submatrix P (update Q a j)).det := by
  obtain ⟨a, rfl⟩ | hj := em (j ∈ Set.range Q)
  · simp
  obtain ⟨a, rfl⟩ | hk := em (k ∈ Set.range Q)
  · exact .inr (.inr ⟨a, cramerKerVec_apply_embedding_eq_neg_det A P Q hj a⟩)
  by_cases hkj : k = j <;> simp [hkj, hj, hk]

/-- If `det A_{P,Q}` divides the determinant of `A_{P,Q}` with any one of its columns replaced by
the column `j` of `A`, then it divides every coordinate of the Cramer kernel vector of `j`. -/
theorem det_dvd_cramerKerVec_apply {A : Matrix m n R} {P : κ → m} {Q : κ ↪ n} {j : n}
    (h : ∀ a, (A.submatrix P Q).det ∣ (A.submatrix P (update Q a j)).det) (k : n) :
    (A.submatrix P Q).det ∣ A.cramerKerVec P Q j k := by
  rcases cramerKerVec_apply_eq_zero_or_eq_det_or_eq_neg_det A P Q j k with hk | hk | ⟨a, hk⟩ <;>
    simp [hk, h]

/-- For chosen rows `e` of `A`, the Cramer kernel vectors for `P` are those of `A` for `e ∘ P`. -/
@[simp]
theorem cramerKerVec_submatrix_id {l : Type*} (A : Matrix m n R) (e : l → m) (P : κ → l)
    (Q : κ ↪ n) (j : n) :
    (A.submatrix e id).cramerKerVec P Q j = A.cramerKerVec (e ∘ P) Q j := by
  simp [cramerKerVec, comp_def]

/-- The Cramer kernel vectors are compatible with ring homomorphisms applied to the entries,
coordinatewise. -/
theorem _root_.RingHom.map_cramerKerVec_apply [CommRing S] (f : R →+* S) (A : Matrix m n R)
    (P : κ → m) (Q : κ ↪ n) (j k : n) :
    f (A.cramerKerVec P Q j k) = (A.map f).cramerKerVec P Q j k := by
  have hdet : f (A.submatrix P Q).det = ((A.map f).submatrix P Q).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]
  by_cases hk : k ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hk
    simp [cramerKerVec, Q.injective.extend_apply, RingHom.map_cramer_apply, hdet, Pi.single_apply,
      apply_ite f, ← submatrix_map, comp_def]
  · simp [cramerKerVec, extend_apply' _ _ _ hk, Pi.single_apply, apply_ite f, hdet]

/-- The Cramer kernel vectors are compatible with ring homomorphisms applied to the entries. -/
theorem _root_.RingHom.map_cramerKerVec [CommRing S] (f : R →+* S) (A : Matrix m n R)
    (P : κ → m) (Q : κ ↪ n) (j : n) :
    f ∘ A.cramerKerVec P Q j = (A.map f).cramerKerVec P Q j :=
  funext (f.map_cramerKerVec_apply A P Q j)

section AbsoluteValue

variable [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

/-- If every entry of `A` has `abv` at most `M`, then every entry of a Cramer kernel vector has
`abv` at most `r! Mʳ`, where `r` is the size of the submatrix `A_{P,Q}`: each entry is, up to
sign, a minor of `A` of size `r`, or zero. -/
theorem abv_cramerKerVec_le {A : Matrix m n R} {abv : AbsoluteValue R S} {M : S}
    (hA : ∀ i j, abv (A i j) ≤ M) (P : κ → m) (Q : κ ↪ n) (j k : n) :
    abv (A.cramerKerVec P Q j k) ≤ (Fintype.card κ).factorial * M ^ Fintype.card κ := by
  have hpow : 0 ≤ M ^ Fintype.card κ := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a⟩⟩
    · simp
    · exact pow_nonneg ((abv.nonneg _).trans (hA (P a) (Q a))) _
  have hnonneg : 0 ≤ ((Fintype.card κ).factorial : S) * M ^ Fintype.card κ :=
    mul_nonneg (Nat.cast_nonneg _) hpow
  by_cases hj : j ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hj
    simpa using hnonneg
  by_cases hk : k ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hk
    -- The coordinate is minus a Cramer coordinate, a minor of `A` of size `r`.
    rw [cramerKerVec_apply_embedding A P Q hj, abv.map_neg]
    refine (abv_cramer_apply_le (fun _ _ ↦ hA _ _) (fun _ ↦ hA _ _) a).trans_eq ?_
    rw [← pow_succ, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨a⟩)]
  by_cases hkj : k = j
  · subst hkj
    rw [cramerKerVec_apply_self A P Q hj]
    simpa using abv_det_le_factorial_prod' (A.submatrix P Q) abv (b := fun _ ↦ M)
      fun _ _ ↦ hA _ _
  · simpa [cramerKerVec_apply_of_ne A P Q j hk hkj] using hnonneg

end AbsoluteValue

end CommRing

/-- Over a ring without zero divisors, the Cramer kernel vectors of the columns outside `Q` are
linearly independent as soon as `det A_{P,Q} ≠ 0`: away from `Q`, they are `det A_{P,Q}` times
the standard basis vectors. -/
theorem linearIndependent_cramerKerVec [CommRing R] [NoZeroDivisors R] {A : Matrix m n R}
    {P : κ → m} {Q : κ ↪ n} (hdet : (A.submatrix P Q).det ≠ 0) :
    LinearIndependent R fun j : {j // j ∉ Set.range Q} ↦ A.cramerKerVec P Q j := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
  -- Read off the coordinate `i`, where only the vector of `i` is nonzero.
  have h := congr_fun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ by
      rw [cramerKerVec_apply_of_ne A P Q j i.property fun h ↦ hji (Subtype.ext h.symm), mul_zero],
    cramerKerVec_apply_self A P Q i.property] at h
  exact (mul_eq_zero.mp h).resolve_right hdet

section Field

variable {K : Type*} [Field K] [Fintype n]

/-- **Cramer bases of kernels.** Over a field, if the square submatrix `A_{P,Q}` of `A` has size
the rank of `A` and nonzero determinant, then the Cramer kernel vectors of the columns outside
`Q` span the kernel of `A`. With `Matrix.linearIndependent_cramerKerVec`, they form a basis of
it. -/
theorem span_cramerKerVec_eq_ker {A : Matrix m n K} {P : κ → m} {Q : κ ↪ n}
    (hdet : (A.submatrix P Q).det ≠ 0) (hκ : Fintype.card κ = A.rank) :
    Submodule.span K (Set.range fun j : {j // j ∉ Set.range Q} ↦ A.cramerKerVec P Q j) =
      LinearMap.ker A.mulVecLin := by
  classical
  -- The rows `P` are independent, since their minor on the columns `Q` is nonzero.
  have hrows : LinearIndependent K (A.submatrix P id).row :=
    linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨Q, by simpa using hdet⟩
  have hrank : (A.submatrix P id).rank = A.rank := by
    rw [hrows.rank_matrix, hκ]
  rw [← ker_mulVecLin_submatrix_eq_of_rank_eq hrank]
  refine (ker_mulVecLin_eq_span_of_dotProduct_eq_zero ?_ (linearIndependent_cramerKerVec hdet)
    hrows fun j a ↦ ?_).symm
  · rw [Fintype.card_subtype_compl, Set.card_range_of_injective Q.injective]
    have := Fintype.card_le_of_embedding Q
    omega
  · rw [dotProduct_comm]
    exact congr_fun (A.submatrix_mulVec_cramerKerVec P Q j) a

/-- Over a field, if the square submatrix `A_{P,Q}` of `A` has size the rank of `A` and nonzero
determinant, then every Cramer kernel vector lies in the kernel of `A`. -/
@[simp]
theorem mulVec_cramerKerVec_eq_zero {A : Matrix m n K} {P : κ → m} {Q : κ ↪ n}
    (hdet : (A.submatrix P Q).det ≠ 0) (hκ : Fintype.card κ = A.rank) (j : n) :
    A *ᵥ A.cramerKerVec P Q j = 0 := by
  by_cases hj : j ∈ Set.range Q
  · obtain ⟨a, rfl⟩ := hj
    simp
  · rw [← mulVecLin_apply, ← LinearMap.mem_ker, ← span_cramerKerVec_eq_ker hdet hκ]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

end Field

end CramerKerVec

/-- **Integer bases of kernels.** The kernel over `ℚ` of an integer matrix `A` of rank `r` whose
entries have absolute value at most `M` has a basis of integer vectors whose entries have absolute
value at most `r! Mʳ`. The vectors are Cramer kernel vectors (`Matrix.cramerKerVec`) of a nonzero
`r × r` minor of `A`. -/
theorem exists_int_basis_ker {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℤ) {M : ℤ}
    (hA : ∀ i j, |A i j| ≤ M) :
    ∃ v : Fin (Fintype.card n - (A.map (Int.cast : ℤ → ℚ)).rank) → n → ℤ,
      LinearIndependent ℚ (fun a j ↦ (v a j : ℚ)) ∧
      Submodule.span ℚ (Set.range fun a j ↦ (v a j : ℚ)) =
        LinearMap.ker (A.map (Int.cast : ℤ → ℚ)).mulVecLin ∧
      ∀ a j, |v a j| ≤
        ((A.map (Int.cast : ℤ → ℚ)).rank.factorial : ℤ) * M ^ (A.map (Int.cast : ℤ → ℚ)).rank := by
  classical
  set B := A.map (Int.cast : ℤ → ℚ)
  set r := B.rank
  -- A nonzero `r × r` minor of `A` over `ℚ`, on rows `P` and columns `Q`.
  obtain ⟨P, Q, hPQ⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl r)
  have hcard : Fintype.card {j // j ∉ Set.range Q} = Fintype.card n - r := by
    rw [Fintype.card_subtype_compl, Set.card_range_of_injective Q.injective, Fintype.card_fin]
  let e : Fin (Fintype.card n - r) ≃ {j // j ∉ Set.range Q} := (Fintype.equivFinOfCardEq hcard).symm
  -- Casting the integer Cramer kernel vectors of `A` gives those of `B`.
  have hv : (fun a k ↦ (A.cramerKerVec P Q (e a) k : ℚ)) =
      (fun j : {j // j ∉ Set.range Q} ↦ B.cramerKerVec P Q j) ∘ e :=
    funext fun a ↦ (Int.castRingHom ℚ).map_cramerKerVec A P Q (e a)
  refine ⟨fun a ↦ A.cramerKerVec P Q (e a), ?_, ?_, fun a k ↦ ?_⟩
  · rw [hv]
    exact (linearIndependent_cramerKerVec hPQ).comp e e.injective
  · rw [hv, e.surjective.range_comp, span_cramerKerVec_eq_ker hPQ (Fintype.card_fin r)]
  · simpa using abv_cramerKerVec_le (abv := AbsoluteValue.abs) hA P Q (e a) k

end Matrix
