/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.Block
import TauCeti.Data.Rat.Cast.Order
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Positive definiteness of matrices

This file collects general criteria and transfer lemmas for `Matrix.PosDef` that are not yet in
Mathlib.

For an integer matrix, positive definiteness over `ℤ` is equivalent to positive definiteness after
casting its entries to `ℚ`, `ℝ`, `ℂ`, or any star-ordered field (`Matrix.posDef_map_intCast_iff`);
likewise a rational matrix is positive definite exactly when its cast to any star-ordered field is
(`Matrix.posDef_map_ratCast_iff`). On the algebraic side, a symmetric rational matrix is congruent
over `ℚ` to a diagonal one, and congruence by an invertible matrix and positivity of diagonal
entries both survive the cast.

The file also records structural criteria for `Matrix.PosDef`:
* on an empty index type, every matrix is vacuously positive definite (`Matrix.PosDef.of_isEmpty`),
  and reindexing along an equivalence preserves positive definiteness
  (`Matrix.posDef_submatrix_equiv`);
* a `1 × 1` matrix over a nontrivial star-ordered ring without zero divisors is positive definite
  exactly when its single entry is positive (`Matrix.posDef_fin_one_iff`);
* on at most two indices over a linearly ordered ring with trivial star, positive diagonal entries
  and positive order-two principal minors imply positive definiteness
  (`Matrix.IsSymm.posDef_of_card_le_two`);
* block-diagonal matrices (`Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff`,
  `Matrix.posDef_blockDiagonal'_iff`, `Matrix.posDef_blockDiagonal_iff`,
  `Matrix.posDef_iff_forall_fiber`) are positive definite exactly when their blocks are; for
  invertible `D`, `fromBlocks A B Bᴴ D` is positive definite exactly when the block diagonal
  matrix `fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D` is, the two being congruent for Hermitian `D`
  (`Matrix.posDef_fromBlocks_iff_posDef_fromBlocks_schur`); hence a Hermitian block matrix
  `fromBlocks A B Bᴴ D` with invertible positive definite `D` is positive definite exactly when
  its Schur complement `A - B * D⁻¹ * Bᴴ` is
  (`Matrix.posDef_fromBlocks₂₂_iff`), and that Schur complement of a positive definite block
  matrix is positive definite (`Matrix.PosDef.schur_complement₂₂`);
* `1 + A * Aᴴ` and `1 + A * A` (for Hermitian `A`) are positive definite over a star-ordered ring
  with a proper star, and the two identity defects `1 - Zᴴ * Z` and `1 - Z * Zᴴ` are positive
  definite simultaneously (`Matrix.posDef_one_sub_conjTranspose_mul_iff`);
* over a star ring with a translation-invariant order in which `star x * x > 0` for `x ≠ 0`
  (not necessarily the star order), `1` and `Aᴴ * A` for injective `A` are positive definite
  (`Matrix.PosDef.one_of_star_mul_self_pos`,
  `Matrix.PosDef.conjTranspose_mul_self_of_star_mul_self_pos`).

## Main results

* `Matrix.PosDef.of_isEmpty`: a matrix on an empty index type is positive definite.
* `Matrix.posDef_submatrix_equiv`: reindexing along an equivalence preserves positive
  definiteness.
* `Matrix.posDef_fin_one_iff`: a `1 × 1` matrix is positive definite exactly when its single
  entry is positive.
* `Matrix.IsSymm.posDef_of_card_le_two`: positive diagonal entries and order-two principal
  minors imply positive definiteness on at most two indices.
* `Matrix.posDef_one_add_mul_conjTranspose`: `1 + A Aᴴ` is positive definite over a star-ordered
  ring with a proper star.
* `Matrix.IsHermitian.posDef_one_add_mul_self`: `1 + A²` is positive definite for Hermitian `A`
  over such a ring.
* `Matrix.posDef_one_sub_conjTranspose_mul_iff`: `1 - Zᴴ * Z` and `1 - Z * Zᴴ` are positive
  definite simultaneously.
* `Matrix.posDef_fromBlocks_zero₁₂_zero₂₁_iff`: a block diagonal matrix is positive definite
  exactly when both diagonal blocks are.
* `Matrix.posDef_fromBlocks_iff_posDef_fromBlocks_schur`: for invertible `D`,
  `fromBlocks A B Bᴴ D` is positive definite exactly when the block diagonal matrix
  `fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D` (congruent to it for Hermitian `D`) is.
* `Matrix.posDef_fromBlocks₂₂_iff`: a block matrix whose lower diagonal block is invertible and
  positive definite is positive definite exactly when its Schur complement is.
* `Matrix.PosDef.schur_complement₂₂`: the Schur complement `A - B * D⁻¹ * Bᴴ` of a positive
  definite block matrix `fromBlocks A B Bᴴ D` is positive definite.
* `Matrix.PosDef.schur_complement₂₂_submatrix`: a principal submatrix of that Schur complement is
  positive definite when the corresponding principal submatrix of `fromBlocks A B Bᴴ D` is.
* `Matrix.posDef_blockDiagonal'_iff`, `Matrix.posDef_blockDiagonal_iff`: a block-diagonal matrix
  (with blocks of varying or uniform sizes) is positive definite exactly when its blocks are.
* `Matrix.posDef_iff_forall_fiber`: a matrix vanishing between distinct fibres of a map is positive
  definite exactly when its square block on every fibre is.
* `Matrix.PosDef.one_of_star_mul_self_pos` and
  `Matrix.PosDef.conjTranspose_mul_self_of_star_mul_self_pos`: `1`, and `Aᴴ * A` for an injective
  `A`, are positive definite over a star ring with a translation-invariant order in which
  `star x * x > 0` for `x ≠ 0`.
* `Matrix.posDef_map_ratCast_iff`: positive definiteness over `ℚ` agrees with positive definiteness
  after casting to any star-ordered field (such as `ℝ` or `ℂ`).
* `Matrix.posDef_map_intCast_iff`: positive definiteness over `ℤ` agrees with positive definiteness
  after casting to any star-ordered field (such as `ℚ`, `ℝ`, or `ℂ`).
* `Matrix.PosDef.star_mul_apply_mul_pos`: for positive definite `M` and `x ≠ 0`,
  `0 < star x * M i i * x`.
* `Matrix.PosDef.isUnit_det_submatrix`: principal submatrices along injective maps have unit
  determinant over a field.
* `Matrix.PosDef.inv_apply_eq_zero_iff_of_eq_or_eq`: on a two-index type, `Q⁻¹ i j = 0 ↔ Q i j = 0`.
* `Matrix.PosDef.trivialStar`: over a linearly ordered strict ring, a positive definite matrix on a
  nonempty index type forces the star to be trivial.
* `Matrix.PosDef.exists_sq_le_of_dotProduct_mulVec_le`: for a positive definite matrix `S`, the
  vectors `c` with `c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w` have uniformly bounded coordinates.
* `Matrix.PosDef.eq_of_eq_smul_of_trace_eq_trace_inv`: two positive definite scalar multiples
  with `Tr M = Tr M⁻¹` are equal.
* `Matrix.PosDef.dotProduct_mulVec_eq_zero_iff`: the quadratic form of a positive definite matrix
  vanishes only at `0`.
* `Matrix.PosDef.sum_dotProduct_mulVec_eq_zero_iff`: a finite sum of quadratic forms of positive
  definite matrices vanishes only when all the vectors do.
* `Matrix.PosDef.mul_mul_conjTranspose_same_eq_zero_iff`: for positive definite `S`, the
  congruence `M S Mᴴ` vanishes exactly when `M` does.
* `Matrix.PosDef.inv_add_conjTranspose_mul_inv_mul`: for positive definite `P` and positive
  semidefinite `R`, the information matrix `P⁻¹ + Cᴴ R⁻¹ C` is positive definite.
* `Matrix.PosSemidef.mul_mul_transpose_same`: over a ring with trivial star, a congruence
  `M S Mᵀ` of a positive semidefinite matrix is positive semidefinite.
-/

public section

open scoped Matrix

namespace Matrix

/-- **A matrix on an empty index type is vacuously positive definite.** This is what the
rank-zero members of the classical Cartan families `A 0`, `B 0`, `C 0` and `D 0` need. -/
theorem PosDef.of_isEmpty {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [IsEmpty n] (A : Matrix n n R) : A.PosDef :=
  ⟨Matrix.ext fun i _ ↦ isEmptyElim i,
    fun _ hx ↦ (hx (Finsupp.ext fun i ↦ isEmptyElim i)).elim⟩

/-- Reindexing a matrix along an equivalence does not change positive definiteness. -/
@[simp]
theorem posDef_submatrix_equiv {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (e : m ≃ n) : (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩

/-- A `1 × 1` matrix over a nontrivial star-ordered ring without zero divisors, such as `ℝ` or
`ℂ`, is positive definite exactly when its single entry is positive. -/
@[simp]
theorem posDef_fin_one_iff {R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [NoZeroDivisors R] [Nontrivial R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.PosDef ↔ 0 < M 0 0 := by
  have hdiag : M = diagonal ![M 0 0] := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, posDef_diagonal_iff]
  simp

/-- A symmetric matrix on at most two indices over a linearly ordered ring with
trivial star is positive definite if its diagonal entries and order-two principal minors are
positive. The minor condition is vacuous on an empty or singleton index type. -/
theorem IsSymm.posDef_of_card_le_two {n R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [Finite n] {M : Matrix n n R}
    (hM : M.IsSymm) (hn : Nat.card n ≤ 2) (hdiag : ∀ i, 0 < M i i)
    (hminor : ∀ i j, i ≠ j → 0 < M i i * M j j - M i j * M j i) : M.PosDef := by
  classical
  let : CommRing R := {
    ‹Ring R› with
    mul_comm := fun a b ↦ by simpa only [star_trivial] using star_mul a b }
  let := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) ?_
  intro x hx
  obtain ⟨i, hxi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  by_cases hpair : ∃ j, j ≠ i
  · obtain ⟨j, hji⟩ := hpair
    have hij := hji.symm
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial,
      Fintype.sum_eq_add_of_natCard_le_two hn hij]
    -- Multiplying by the first diagonal entry completes the square without division.
    have hquad :
        M i i * (x i * (M i i * x i + M i j * x j) +
          x j * (M j i * x i + M j j * x j)) =
        (M i i * x i + M i j * x j) ^ 2 +
          (M i i * M j j - M i j * M j i) * (x j) ^ 2 := by
      rw [hM.apply i j]
      ring
    apply (mul_pos_iff_of_pos_left (hdiag i)).mp
    rw [hquad]
    by_cases hxj : x j = 0
    · simpa only [hxj, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        sq_pos_of_ne_zero (mul_ne_zero (hdiag i).ne' hxi)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (hminor i j hij) (sq_pos_of_ne_zero hxj))
  · have hi (j : n) : j = i := not_not.mp fun hji ↦ hpair ⟨j, hji⟩
    let : Subsingleton n := ⟨fun j k ↦ (hi j).trans (hi k).symm⟩
    simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial,
      Fintype.sum_subsingleton _ i, mul_left_comm] using
      mul_pos (hdiag i) (mul_self_pos.mpr hxi)

/-- **`1 + A Aᴴ` is positive definite** for every matrix `A` over a star-ordered ring with a
proper star, such as `ℝ` or `ℂ`: it is the identity plus the positive semidefinite `A Aᴴ`. -/
theorem posDef_one_add_mul_conjTranspose {m n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [DecidableEq n]
    (A : Matrix n m R) : (1 + A * Aᴴ).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose A)

/-- **`1 + A²` is positive definite** for every Hermitian matrix `A` over a star-ordered ring with
a proper star, such as a real symmetric matrix: it is `1 + A Aᴴ`. -/
theorem IsHermitian.posDef_one_add_mul_self {n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) : (1 + A * A).PosDef := by
  simpa only [hA.eq] using posDef_one_add_mul_conjTranspose A

private theorem posDef_one_sub_conjTranspose_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsProperStar R] {Z : Matrix m n R}
    (hZ : (1 - Z * Zᴴ).PosDef) : (1 - Zᴴ * Z).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_one.sub (isHermitian_conjTranspose_mul_self Z)) fun y hy ↦ ?_
  have hid : star y ⬝ᵥ (1 - Zᴴ * Z) *ᵥ y =
      star ((1 - Zᴴ * Z) *ᵥ y) ⬝ᵥ ((1 - Zᴴ * Z) *ᵥ y) +
        star (Z *ᵥ y) ⬝ᵥ (1 - Z * Zᴴ) *ᵥ (Z *ᵥ y) := by
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, sub_dotProduct, star_sub, star_mulVec,
      dotProduct_mulVec, vecMul_vecMul, conjTranspose_mul, conjTranspose_conjTranspose,
      mulVec_mulVec, sub_vecMul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [hid]
  by_cases hZy : Z *ᵥ y = 0
  · have h1 : (1 - Zᴴ * Z) *ᵥ y = y := by
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hZy, mulVec_zero, sub_zero]
    rw [h1, hZy, mulVec_zero, dotProduct_zero, add_zero]
    simpa using PosDef.one.dotProduct_mulVec_pos hy
  · exact add_pos_of_nonneg_of_pos
      (by simp)
      (hZ.dotProduct_mulVec_pos hZy)

/-- The two identity defects of a rectangular matrix are positive definite simultaneously. -/
theorem posDef_one_sub_conjTranspose_mul_iff {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsProperStar R] (Z : Matrix m n R) :
    (1 - Zᴴ * Z).PosDef ↔ (1 - Z * Zᴴ).PosDef := by
  refine ⟨fun h ↦ ?_, posDef_one_sub_conjTranspose_mul⟩
  simpa only [conjTranspose_conjTranspose] using
    (posDef_one_sub_conjTranspose_mul (Z := Zᴴ)
      (by simpa only [conjTranspose_conjTranspose] using h))

section Block

/-- A block diagonal matrix `fromBlocks A 0 0 D` is positive definite if and only if both
diagonal blocks `A` and `D` are. -/
@[simp]
theorem posDef_fromBlocks_zero₁₂_zero₂₁_iff {m n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix m m R} {D : Matrix n n R} :
    (fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩,
    fun ⟨hA, hD⟩ ↦ ?_⟩
  -- Every finite principal submatrix sits inside the block diagonal matrix of two finite
  -- principal submatrices of `A` and `D`, where the quadratic form splits into two parts.
  refine (posDef_iff_submatrix_of_forall_finset
    (fun p : Finset m × Finset n ↦ Sum.map ((↑) : p.1 → m) ((↑) : p.2 → n))
    (fun p ↦ Sum.map_injective.2 ⟨Subtype.coe_injective, Subtype.coe_injective⟩)
    (fun t ↦ ⟨(t.toLeft, t.toRight), by rintro (_ | _) h <;> simp_all⟩)).2 fun p ↦ ?_
  simp only [fromBlocks_submatrix_sumMap, submatrix_zero, Pi.zero_apply]
  have hA' := posDef_iff_dotProduct_mulVec.1 (hA.submatrix (Subtype.coe_injective (p := (· ∈ p.1))))
  have hD' := posDef_iff_dotProduct_mulVec.1 (hD.submatrix (Subtype.coe_injective (p := (· ∈ p.2))))
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx ↦ ?_⟩
  · simp [IsHermitian, fromBlocks_conjTranspose, hA'.1.eq, hD'.1.eq]
  have hsplit : star x ⬝ᵥ (fromBlocks (A.submatrix (↑) (↑)) 0 0 (D.submatrix (↑) (↑)) *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A.submatrix (↑) (↑) *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (D.submatrix (↑) (↑) *ᵥ (x ∘ Sum.inr)) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hsplit]
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun hr ↦ hx <| funext fun
      | .inl i => congrFun hl i
      | .inr j => congrFun hr j
    exact add_pos_of_nonneg_of_pos (by simp [hl]) (hD'.2 hr)
  · exact add_pos_of_pos_of_nonneg (hA'.2 hl)
      ((hD.posSemidef.submatrix ((↑) : p.2 → n)).dotProduct_mulVec_nonneg _)

/-- The finite case of `Matrix.posDef_fromBlocks_iff_posDef_fromBlocks_schur`, where
`fromBlocks A B Bᴴ D = L * fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * Lᴴ` for the invertible
`L = fromBlocks 1 (B * D⁻¹) 0 1`. -/
private theorem posDef_fromBlocks_iff_posDef_fromBlocks_schur_of_finite {m n R : Type*}
    [Finite m] [Fintype n] [DecidableEq n] [CommRing R] [PartialOrder R] [StarRing R]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R} (hD : D.IsHermitian)
    [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D).PosDef := by
  classical
  have := Fintype.ofFinite m
  let L : Matrix (m ⊕ n) (m ⊕ n) R := fromBlocks 1 (B * ⅟D) 0 1
  have hL : IsUnit L := isUnit_fromBlocks_zero₂₁.2 ⟨isUnit_one, isUnit_one⟩
  have hDinvH : (⅟D)ᴴ = ⅟D := by
    rw [invOf_eq_nonsing_inv, conjTranspose_nonsing_inv, hD.eq]
  have hstarL : star L = fromBlocks 1 0 (⅟D * Bᴴ) 1 := by
    simp only [L, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_one,
      conjTranspose_zero, conjTranspose_mul, hDinvH]
  rw [fromBlocks_eq_of_invertible₂₂ A B Bᴴ D, ← hstarL,
    IsUnit.posDef_star_right_conjugate_iff hL, invOf_eq_nonsing_inv]

/-- For invertible `D`, `fromBlocks A B Bᴴ D` is positive definite exactly when the block diagonal
matrix `fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D` is. For Hermitian `D` the two are congruent: when `m`
is finite, `fromBlocks A B Bᴴ D = L * fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D * Lᴴ` for the invertible
`L = fromBlocks 1 (B * D⁻¹) 0 1`. Otherwise neither is positive definite, as both have `D` as a
principal block. -/
theorem posDef_fromBlocks_iff_posDef_fromBlocks_schur {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (fromBlocks (A - B * D⁻¹ * Bᴴ) 0 0 D).PosDef := by
  by_cases hD : D.IsHermitian
  swap
  -- if `D` is not Hermitian, neither side is positive definite, since `D` is a block of both
  · exact iff_of_false (fun h ↦ hD (show D.PosDef from h.submatrix Sum.inr_injective).isHermitian)
      (fun h ↦ hD (show D.PosDef from h.submatrix Sum.inr_injective).isHermitian)
  -- both sides are decided on the principal submatrices along `Sum.map (↑) id` for finite `s`
  have key := fun {M : Matrix (m ⊕ n) (m ⊕ n) R} ↦ posDef_iff_submatrix_of_forall_finset (M := M)
    (fun s : Finset m ↦ Sum.map (Subtype.val : s → m) id)
    (fun _ ↦ Sum.map_injective.2 ⟨Subtype.coe_injective, Function.injective_id⟩)
    (fun t ↦ ⟨t.toLeft, by rintro (_ | _) h <;> simp_all⟩)
  rw [key, key]
  refine forall_congr' fun s ↦ ?_
  simp only [fromBlocks_submatrix_sumMap, submatrix_sub, Pi.sub_apply, submatrix_zero,
    Pi.zero_apply, ← submatrix_mul_mul_submatrix B D⁻¹ Bᴴ, ← conjTranspose_submatrix,
    submatrix_id_id]
  exact posDef_fromBlocks_iff_posDef_fromBlocks_schur_of_finite _ _ hD

/-- A Hermitian block matrix `fromBlocks A B Bᴴ D` with `D` invertible and positive definite is
positive definite exactly when the Schur complement `A - B * D⁻¹ * Bᴴ` is. This is the positive
definite counterpart of `Matrix.PosDef.fromBlocks₂₂`. -/
theorem posDef_fromBlocks₂₂_iff {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (A : Matrix m m R) (B : Matrix m n R) {D : Matrix n n R} (hD : D.PosDef) [Invertible D] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (A - B * D⁻¹ * Bᴴ).PosDef := by
  rw [posDef_fromBlocks_iff_posDef_fromBlocks_schur, posDef_fromBlocks_zero₁₂_zero₂₁_iff,
    and_iff_left hD]

/-- **The Schur complement of a positive definite block matrix is positive definite**: if
`fromBlocks A B Bᴴ D` is positive definite, then so is `A - B * D⁻¹ * Bᴴ`. -/
theorem PosDef.schur_complement₂₂ {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [PartialOrder R] [StarRing R] {A : Matrix m m R} {B : Matrix m n R}
    {D : Matrix n n R} (h : (fromBlocks A B Bᴴ D).PosDef) : (A - B * D⁻¹ * Bᴴ).PosDef := by
  by_cases hD : IsUnit D.det
  swap
  -- if `D` is not invertible, then `D⁻¹ = 0`, and the Schur complement is the principal block `A`
  · rw [nonsing_inv_apply_not_isUnit D hD, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
    exact h.submatrix Sum.inl_injective
  have := invertibleOfIsUnitDet D hD
  -- otherwise the Schur complement is a principal block of a congruent block diagonal matrix
  rw [posDef_fromBlocks_iff_posDef_fromBlocks_schur] at h
  exact h.submatrix Sum.inl_injective

/-- The principal submatrix along `f` of the Schur complement `A - B * D⁻¹ * Bᴴ` is the Schur
complement of `D` in the principal submatrix of `fromBlocks A B Bᴴ D` along `Sum.map f id`, so it
is positive definite when that principal submatrix is. -/
theorem PosDef.schur_complement₂₂_submatrix {l m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R] {A : Matrix m m R}
    {B : Matrix m n R} {D : Matrix n n R} {f : l → m}
    (h : ((fromBlocks A B Bᴴ D).submatrix (Sum.map f id) (Sum.map f id)).PosDef) :
    ((A - B * D⁻¹ * Bᴴ).submatrix f f).PosDef := by
  rw [fromBlocks_submatrix_sumMap, submatrix_id_id, ← conjTranspose_submatrix] at h
  rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply, ← submatrix_mul_mul_submatrix B D⁻¹ Bᴴ f f,
    ← conjTranspose_submatrix]
  exact h.schur_complement₂₂

/-- The finite case of `Matrix.posDef_blockDiagonal'_iff`, where the quadratic form of a
block-diagonal matrix is the sum of the quadratic forms of its blocks. -/
private theorem posDef_blockDiagonal'_of_finite {R o : Type*} {m : o → Type*} [Ring R]
    [PartialOrder R] [StarRing R] [AddLeftMono R] [Finite o] [∀ k, Finite (m k)]
    [DecidableEq o] {M : ∀ k, Matrix (m k) (m k) R} (hM : ∀ k, (M k).PosDef) :
    (blockDiagonal' M).PosDef := by
  have := Fintype.ofFinite o
  have (k : o) : Fintype (m k) := Fintype.ofFinite (m k)
  have := IsOrderedAddMonoid.of_addLeftMono (α := R)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_blockDiagonal'_iff.2 fun k ↦ (hM k).isHermitian, fun x hx ↦ ?_⟩
  obtain ⟨⟨k, i⟩, hik⟩ := Function.ne_iff.1 hx
  have hstar (l : o) : (fun i ↦ (star x) ⟨l, i⟩) = star fun i ↦ x ⟨l, i⟩ :=
    funext fun i ↦ by simp only [Pi.star_apply]
  rw [dotProduct_blockDiagonal'_mulVec]
  simp only [hstar]
  exact Finset.sum_pos' (fun l _ ↦ (hM l).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨k, Finset.mem_univ _, (hM k).dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hik⟩)⟩

/-- **A block-diagonal matrix with blocks of varying sizes is positive definite exactly when each
of its blocks is.** There may be infinitely many blocks, each of any size: positive definiteness
is checked on the finitely many blocks met by each finite principal submatrix. -/
@[simp]
theorem posDef_blockDiagonal'_iff {R o : Type*} {m : o → Type*} [Ring R]
    [PartialOrder R] [StarRing R] [AddLeftMono R] [DecidableEq o]
    {M : ∀ k, Matrix (m k) (m k) R} :
    (blockDiagonal' M).PosDef ↔ ∀ k, (M k).PosDef := by
  classical
  refine ⟨fun h k ↦ ?_, fun hM ↦ ?_⟩
  · have hk : (blockDiagonal' M).submatrix (Sigma.mk k) (Sigma.mk k) = M k := by
      ext i j
      simp [blockDiagonal'_apply]
    exact hk ▸ h.submatrix sigma_mk_injective
  -- Restrict to the blocks met by a finite set `s` of indices, and to the indices of `s` in each.
  let κ (s : Finset (Σ k, m k)) : Type _ :=
    Σ k : s.image Sigma.fst, s.preimage (Sigma.mk k.val) sigma_mk_injective.injOn
  let f (s : Finset (Σ k, m k)) : κ s → Σ k, m k := Sigma.map Subtype.val fun _ ↦ Subtype.val
  have hf_inj (s : Finset (Σ k, m k)) : Function.Injective (f s) :=
    Subtype.val_injective.sigma_map (fun _ ↦ Subtype.val_injective)
  refine (posDef_iff_submatrix_of_forall_finset f hf_inj fun s ↦
    ⟨s, fun x hx ↦ ⟨⟨⟨x.1, Finset.mem_image_of_mem _ hx⟩, x.2, by simpa using hx⟩, rfl⟩⟩).2
    fun s ↦ ?_
  simp only [f, submatrix_blockDiagonal'_sigmaMap M Subtype.val_injective]
  exact posDef_blockDiagonal'_of_finite fun k ↦ (hM k.val).submatrix Subtype.val_injective

/-- **A block-diagonal matrix is positive definite exactly when each of its blocks is.** -/
@[simp]
theorem posDef_blockDiagonal_iff {R m o : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] [DecidableEq o] {M : o → Matrix m m R} :
    (blockDiagonal M).PosDef ↔ ∀ k, (M k).PosDef := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← posDef_blockDiagonal'_iff]
  let e : m × o ≃ Σ _ : o, m := (Equiv.prodComm m o).trans (Equiv.sigmaEquivProd o m).symm
  have he : ⇑e = Prod.toSigma ∘ Prod.swap := by
    funext ⟨_, _⟩
    rfl
  rw [← he]
  exact posDef_submatrix_equiv e

/-- **A matrix that is block diagonal along the fibres of a map is positive definite exactly when
each of its blocks is.** If `M i j = 0` whenever `b i ≠ b j`, then `M` is positive definite if and
only if its square block on every fibre `{i // b i = c}` is positive definite. -/
theorem posDef_iff_forall_fiber {R m ι : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {M : Matrix m m R} (b : m → ι)
    (hM : ∀ i j, b i ≠ b j → M i j = 0) :
    M.PosDef ↔ ∀ c, (M.submatrix (Subtype.val : {i // b i = c} → m) Subtype.val).PosDef := by
  classical
  conv_lhs => rw [← reindex_blockDiagonal'_toBlock_eq_iff.2 hM, reindex_apply]
  rw [posDef_submatrix_equiv, posDef_blockDiagonal'_iff]

end Block

section StarMulSelfPos

/-- **The identity matrix is positive definite** over a star ring with a translation-invariant
partial order in which `star x * x` is positive for every nonzero `x`. Unlike in
`Matrix.PosDef.one`, the order need not be the star order: `ℤ[X]` with the trivial star, ordered by
the sign of the leading coefficient, is an example. -/
theorem PosDef.one_of_star_mul_self_pos {n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] [DecidableEq n]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) : (1 : Matrix n n R).PosDef := by
  have := IsOrderedAddMonoid.of_addLeftMono (α := R)
  refine posDef_iff_submatrix_finset.mpr fun s ↦ ?_
  rw [submatrix_one _ Subtype.coe_injective]
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_one fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  rw [one_mulVec]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, h _ hi⟩
  obtain hj | hj := eq_or_ne (v j) 0
  · simp [hj]
  · exact (h _ hj).le

/-- **`Aᴴ * A` is positive definite for an injective `A`** over a star ring with a
translation-invariant partial order in which `star x * x` is positive for every nonzero `x`. This
generalizes `Matrix.PosDef.conjTranspose_mul_self`, whose order is the star order. -/
theorem PosDef.conjTranspose_mul_self_of_star_mul_self_pos {m n R : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [AddLeftMono R] [Fintype m] [Fintype n]
    (h : ∀ x : R, x ≠ 0 → 0 < star x * x) (A : Matrix m n R)
    (hA : Function.Injective A.mulVec) : (Aᴴ * A).PosDef := by
  classical
  simpa using (PosDef.one_of_star_mul_self_pos h).conjTranspose_mul_mul_same hA

end StarMulSelfPos

section Cast

/-- Clearing denominators: a nonzero rational vector on a finite index type is a nonzero integer
vector scaled by a common nonzero denominator. -/
private theorem exists_intCast_eq_mul_of_ne_zero {n : Type*} [Finite n] {x : n → ℚ} (hx : x ≠ 0) :
    ∃ (c : ℤ) (z : n → ℤ), c ≠ 0 ∧ z ≠ 0 ∧ ∀ i, (z i : ℚ) = (c : ℚ) * x i := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hc' : ∀ i, ∃ y : ℤ, (y : ℚ) = ((c : ℤ) : ℚ) * x i := fun i => by
    obtain ⟨y, hy⟩ := hc i
    exact ⟨y, by simpa [Algebra.smul_def] using hy⟩
  choose z hz using hc'
  have hc0 : ((c : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero c)
  have hzne : z ≠ 0 := by
    intro h
    refine hx (funext fun i ↦ ?_)
    have hi := hz i
    rw [h] at hi
    simpa [hc0] using hi.symm
  exact ⟨(c : ℤ), z, nonZeroDivisors.coe_ne_zero c, hzne, hz⟩

/-- The finite case of `Matrix.posDef_map_intCast_iff` for `ℚ`, where positive definiteness can be
tested against ordinary vectors. -/
private theorem posDef_map_intCast_rat_of_finite {n : Type*} [Finite n] {A : Matrix n n ℤ}
    (hA : A.PosDef) : (A.map (Int.cast : ℤ → ℚ)).PosDef := by
  classical
  have _i : Fintype n := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simpa using congrArg (fun m : ℤ ↦ (m : ℚ)) (hA.isHermitian.apply i j)
  -- Clear the denominators of `x`, producing a nonzero integer vector `z = c • x`.
  obtain ⟨c, z, hc0, hzne, hz⟩ := exists_intCast_eq_mul_of_ne_zero hx
  -- The two quadratic forms differ by the square of the common denominator.
  have key : ((star z ⬝ᵥ (A *ᵥ z) : ℤ) : ℚ) =
      (c : ℚ) ^ 2 * (star x ⬝ᵥ ((A.map (Int.cast : ℤ → ℚ)) *ᵥ x)) := by
    simp only [dot_mulVec_eq_sum_sum, star_trivial, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hz, hz, map_apply]
    ring
  have hpos : (0 : ℚ) < ((star z ⬝ᵥ (A *ᵥ z) : ℤ) : ℚ) := by
    exact_mod_cast hA.dotProduct_mulVec_pos hzne
  rw [key] at hpos
  have hsq : (0 : ℚ) < (c : ℚ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsq).mp hpos

/-- **A rational matrix is positive definite exactly when its cast to `ℝ` or `ℂ` is**, and more
generally its cast to any star-ordered field `K`. -/
theorem posDef_map_ratCast_iff {n K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] {A : Matrix n n ℚ} :
    (A.map (Rat.cast : ℚ → K)).PosDef ↔ A.PosDef := by
  have aux {m : Type _} [Fintype m] [DecidableEq m] (B : Matrix m m ℚ) :
      (B.map (Rat.cast : ℚ → K)).PosDef ↔ B.PosDef := by
    by_cases hB : B.IsSymm
    · obtain ⟨P, d, hP, hPBP⟩ := hB.exists_isUnit_transpose_mul_mul_eq_diagonal
      have hP' : IsUnit (P.map (Rat.cast : ℚ → K)) := hP.map (Rat.castHom K).mapMatrix
      -- The congruence `Pᵀ * B * P = diagonal d` survives the cast.
      have hPBP' : star (P.map (Rat.cast : ℚ → K)) * B.map Rat.cast * P.map Rat.cast =
          diagonal fun i ↦ (d i : K) := by
        have h := congrArg (Rat.castHom K).mapMatrix hPBP
        simp only [map_mul, RingHom.mapMatrix_apply, Rat.coe_castHom] at h
        have hstar : star (P.map (Rat.cast : ℚ → K)) = Pᵀ.map (Rat.cast : ℚ → K) := by
          ext i j
          simp [star_ratCast]
        rw [hstar, h, diagonal_map Rat.cast_zero]
      rw [← IsUnit.posDef_star_left_conjugate_iff hP,
        ← IsUnit.posDef_star_left_conjugate_iff hP', hPBP',
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        hPBP, posDef_diagonal_iff, posDef_diagonal_iff]
      simp
    · -- Since `Rat.cast` is injective and fixes `star`, Hermitian over `K` means symmetric.
      refine iff_of_false (fun h ↦ hB ?_) (fun h ↦ hB ?_)
      · ext i j
        simpa [star_ratCast] using h.isHermitian.apply i j
      · ext i j
        simpa using h.isHermitian.apply i j
  rw [posDef_iff_submatrix_finset, posDef_iff_submatrix_finset]
  refine forall_congr' fun s ↦ ?_
  classical
  rw [submatrix_map]
  exact aux _

/-- **An integer matrix is positive definite over `ℤ` exactly when its cast to any star-ordered
field `K` (such as `ℚ`, `ℝ`, or `ℂ`) is positive definite.** -/
theorem posDef_map_intCast_iff {n K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] {A : Matrix n n ℤ} :
    (A.map (Int.cast : ℤ → K)).PosDef ↔ A.PosDef := by
  have hcomp : A.map (Int.cast : ℤ → K) = (A.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → K) := by
    ext i j
    simp
  rw [hcomp, posDef_map_ratCast_iff]
  refine ⟨fun hA ↦ ⟨?_, fun x hx ↦ ?_⟩, fun hA ↦ ?_⟩
  · ext i j
    have h := hA.isHermitian.apply i j
    simp only [map_apply, star_trivial, Int.cast_inj] at h
    simp [h]
  · have hy : x.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero ≠ 0 := by
      rw [← Finsupp.mapRange_zero (f := (Int.cast : ℤ → ℚ)) (hf := Int.cast_zero)]
      exact (Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective).ne hx
    have h := hA.2 hy
    rw [Finsupp.sum_mapRange_index fun i ↦ by simp] at h
    simp only [Finsupp.sum_mapRange_index, star_trivial, map_apply, mul_zero, implies_true] at h
    exact_mod_cast h
  · rw [posDef_iff_submatrix_finset]
    intro s
    rw [submatrix_map]
    exact posDef_map_intCast_rat_of_finite (hA.submatrix Subtype.coe_injective)

end Cast

end Matrix

namespace Matrix.PosDef

/-- For a positive definite matrix `M`, every diagonal entry satisfies `0 < star x * M i i * x`
for every nonzero scalar `x`. -/
theorem star_mul_apply_mul_pos {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (hM : M.PosDef) {x : R} (hx : x ≠ 0) (i : n) :
    0 < star x * M i i * x := by
  classical
  simpa [Finsupp.sum_single_index] using
    hM.2 (x := Finsupp.single i x) (Finsupp.single_ne_zero.mpr hx)

/-- The principal block of a positive definite matrix along an injective map is invertible. -/
theorem isUnit_det_submatrix {ι m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    [PartialOrder K] [StarRing K] {M : Matrix ι ι K} (hM : M.PosDef) {e : m → ι}
    (he : Function.Injective e) : IsUnit (M.submatrix e e).det :=
  (isUnit_iff_isUnit_det _).mp (hM.submatrix he).isUnit

/-- On an index type covered by two indices, an entry of the inverse of a positive definite
matrix vanishes exactly when the corresponding entry does. This also covers coinciding indices,
when both diagonal entries are positive. -/
theorem inv_apply_eq_zero_iff_of_eq_or_eq {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [PartialOrder K] [StarRing K] {Q : Matrix ι ι K} (hQ : Q.PosDef)
    (i j : ι) (hι : ∀ k, k = i ∨ k = j) : Q⁻¹ i j = 0 ↔ Q i j = 0 := by
  by_cases hij : i = j
  · subst j
    exact iff_of_false hQ.inv.diag_pos.ne' hQ.diag_pos.ne'
  have hrow : Q i i * Q⁻¹ i j + Q i j * Q⁻¹ j j = 0 := by
    have h := congrArg (fun M : Matrix ι ι K ↦ M i j)
      (mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit))
    rw [Matrix.mul_apply, Finset.sum_eq_add i j hij (fun k _ hk ↦ ?_)
      (by simp) (by simp), one_apply_ne hij] at h
    · exact h
    · exact False.elim ((hι k).elim hk.1 hk.2)
  constructor
  · intro h0
    rw [h0, mul_zero, zero_add] at hrow
    exact (mul_eq_zero.1 hrow).resolve_right hQ.inv.diag_pos.ne'
  · intro h0
    rw [h0, zero_mul, add_zero] at hrow
    exact (mul_eq_zero.1 hrow).resolve_left hQ.diag_pos.ne'

section TrivialStar

variable {B K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]

/-- **A positive definite matrix on a nonempty index type forces the star of `K` to be trivial.**
This supplies the `TrivialStar K` instance, so that the ordinary quadratic-form results over a
linearly ordered ring apply to such a matrix. -/
theorem trivialStar [Nonempty B] {S : Matrix B B K} (hS : S.PosDef) : TrivialStar K := by
  -- If `s ≠ star s`, the vector supported at one index with entry `t = s - star s` has
  -- `star t = -t`, giving a negative quadratic form and contradicting positive definiteness.
  obtain ⟨k₀⟩ := ‹Nonempty B›
  exact ⟨fun s ↦ by
    by_contra hne
    set t : K := s - star s
    have ht : t ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hst : star t = -t := by simp [t]
    have h := hS.star_mul_apply_mul_pos ht k₀
    rw [hst, neg_mul, neg_mul] at h
    have hpos : 0 < S k₀ k₀ := hS.diag_pos
    have hprod : 0 < t * S k₀ k₀ * t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hnt : 0 < -t := neg_pos.mpr hlt
        simpa [neg_mul, mul_neg] using mul_pos (mul_pos hnt hpos) hnt
      · exact mul_pos (mul_pos hgt hpos) hgt
    exact lt_asymm h (neg_lt_zero.mpr hprod)⟩

end TrivialStar

variable {B K : Type*} [Fintype B] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [StarRing K]

/-- **A positive definite quadratic inequality bounds every coordinate.** For a positive definite
matrix `S` and a linear functional `w`, the vectors `c` with `c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w` have squared
coordinates bounded independently of `c`. -/
theorem exists_sq_le_of_dotProduct_mulVec_le {S : Matrix B B K} (hS : S.PosDef) (w : B → K) :
    ∃ M : K, ∀ c : B → K, c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w → ∀ k, c k ^ 2 ≤ M := by
  classical
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨0, fun _ _ k ↦ isEmptyElim k⟩
  have := hS.trivialStar
  set F : LinearMap.BilinForm K (B → K) := Matrix.toBilin' S
  have hFapply : ∀ u v : B → K, F u v = u ⬝ᵥ S *ᵥ v := fun u v ↦ Matrix.toBilin'_apply' S u v
  have hnonneg : ∀ u : B → K, 0 ≤ F u u := fun u ↦ by
    simpa [hFapply] using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hsymmB : F.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hS.isHermitian.isSymm
  have hsymm : LinearMap.IsSymm F := LinearMap.BilinForm.isSymm_iff.mp hsymmB
  have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hS.isUnit
  obtain ⟨z, hz⟩ := hsurj w
  choose u hu using fun k : B ↦ hsurj (Pi.single k 1)
  refine ⟨F z z * ∑ k, F (u k) (u k), fun c hc k ↦ ?_⟩
  have hle : F c c ≤ F c z := by rwa [hFapply, hFapply, hz]
  calc c k ^ 2 = F c (u k) ^ 2 := by rw [hFapply, hu, dotProduct_single_one]
    _ ≤ F z z * F (u k) (u k) := F.apply_sq_le_mul_of_apply_le_apply hnonneg hsymm hle _
    _ ≤ F z z * ∑ k, F (u k) (u k) := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hnonneg (u j)) (Finset.mem_univ k)) (hnonneg z)

/-- If two positive definite matrices satisfy `F = c • G` and both are normalized by
`Tr M = Tr M⁻¹`, then `F = G`. -/
theorem eq_of_eq_smul_of_trace_eq_trace_inv {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {F G : Matrix n n R} {c : R} (hF : F.PosDef) (hG : G.PosDef) (hFG : F = c • G)
    (htrF : F.trace = F⁻¹.trace) (htrG : G.trace = G⁻¹.trace) :
    F = G := by
  have := IsOrderedAddMonoid.of_addLeftMono (α := R)
  rcases isEmpty_or_nonempty n with _ | hne
  · exact Subsingleton.elim F G
  have ⟨i₀⟩ := hne
  nontriviality R
  have hdet_unit {M : Matrix n n R} (hM : M.PosDef) (htr : M.trace = M⁻¹.trace) : IsUnit M.det :=
    by_contra fun h ↦
      hM.trace_pos.ne' (by rwa [nonsing_inv_apply_not_isUnit _ h, trace_zero] at htr)
  -- Stage 1: `c` is a unit via determinants.
  obtain ⟨u, rfl⟩ : IsUnit c :=
    (isUnit_pow_iff (Fintype.card_ne_zero (α := n))).mp <| isUnit_of_mul_isUnit_left <|
      by rw [← Matrix.det_smul, ← hFG]; exact hdet_unit hF htrF
  have hFinv : F⁻¹ = u⁻¹ • G⁻¹ := by
    rw [hFG, ← Units.smul_def, G.inv_smul' u (hdet_unit hG htrG)]
  have hu_tr : ((u : R) ^ 2 - 1) * G.trace = 0 := by
    have h1 : (u : R) * G.trace = (u⁻¹ : Rˣ) * G.trace := by
      calc (u : R) * G.trace = F.trace := by simp [hFG, Matrix.trace_smul]
        _ = (u⁻¹ : Rˣ) * G.trace := by
          simp [htrF, hFinv, Matrix.trace_smul, Units.smul_def, htrG]
    linear_combination (u : R) * h1 + G.trace * Units.mul_inv u
  -- Stage 2: `u ^ 2 = 1` via the trace normalization.
  have husq : (u : R) ^ 2 = 1 := by
    by_contra hne
    set a : R := (u : R) ^ 2 - 1
    have hzero : ∑ i : n, star a * G i i * a = 0 := by
      calc ∑ i : n, star a * G i i * a = ∑ i : n, star a * (a * G i i) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = star a * (a * G.trace) := by simp only [Matrix.trace, diag_apply, Finset.mul_sum]
        _ = 0 := by rw [hu_tr, mul_zero]
    exact (Finset.sum_pos (fun i _ ↦ hG.star_mul_apply_mul_pos (sub_ne_zero.mpr hne) i)
      Finset.univ_nonempty).ne' hzero
  -- Stage 3: `u = 1` via positivity of a single diagonal entry.
  have hu1 : (u : R) = 1 := by
    by_contra hne
    set e : R := (u : R) - 1
    have he : e ≠ 0 := sub_ne_zero.mpr hne
    have hneg : star e * F i₀ i₀ * e = -(star e * G i₀ i₀ * e) := by
      rw [hFG, Matrix.smul_apply, smul_eq_mul]
      calc star e * ((u : R) * G i₀ i₀) * e
          = star e * G i₀ i₀ * ((u : R) ^ 2 - (u : R)) := by simp only [e]; ring
        _ = -(star e * G i₀ i₀ * e) := by rw [husq]; simp only [e]; ring
    exact lt_asymm (hF.star_mul_apply_mul_pos he i₀)
      (hneg ▸ neg_lt_zero.mpr (hG.star_mul_apply_mul_pos he i₀))
  rw [hFG, hu1, one_smul]

section MulMulConjTranspose

variable {m n R : Type*} [Fintype n] [Ring R] [PartialOrder R] [StarRing R]

/-- The quadratic form `star w ⬝ᵥ S *ᵥ w` of a positive definite matrix `S` vanishes only at
`w = 0`. -/
theorem dotProduct_mulVec_eq_zero_iff {S : Matrix n n R} (hS : S.PosDef) {w : n → R} :
    star w ⬝ᵥ S *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ by simp [h]⟩
  exact (hS.dotProduct_mulVec_pos hw).ne' h

/-- A finite sum of quadratic forms `star (w j) ⬝ᵥ C j *ᵥ w j` of positive definite matrices, of
possibly varying sizes, vanishes only when every vector `w j` does. -/
theorem sum_dotProduct_mulVec_eq_zero_iff {κ : Type*} {ι : κ → Type*} [∀ j, Fintype (ι j)]
    [AddLeftMono R] {s : Finset κ} {C : ∀ j, Matrix (ι j) (ι j) R} (hC : ∀ j ∈ s, (C j).PosDef)
    {w : ∀ j, ι j → R} : ∑ j ∈ s, star (w j) ⬝ᵥ C j *ᵥ w j = 0 ↔ ∀ j ∈ s, w j = 0 := by
  have := IsOrderedAddMonoid.of_addLeftMono (α := R)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
    (hC j hj).posSemidef.dotProduct_mulVec_nonneg (w j)]
  exact forall₂_congr fun j hj ↦ (hC j hj).dotProduct_mulVec_eq_zero_iff

/-- A congruence `M S Mᴴ` of a positive definite matrix `S` vanishes only when `M` does: the
diagonal entry in row `i` is the quadratic form of `S` at the conjugate of the `i`-th row. -/
theorem mul_mul_conjTranspose_same_eq_zero_iff {S : Matrix n n R} (hS : S.PosDef)
    {M : Matrix m n R} : M * S * Mᴴ = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i j
  have hdiag : star (star (M i)) ⬝ᵥ S *ᵥ star (M i) = 0 := by
    have hrow : (Mᴴ)ᵀ i = star (M i) := by ext; simp
    simpa [mul_mul_apply, hrow] using congr_fun (congr_fun h i) i
  have hi : M i = 0 := star_eq_zero.mp (hS.dotProduct_mulVec_eq_zero_iff.mp hdiag)
  exact congr_fun hi j

end MulMulConjTranspose

/-- If `P` is positive definite and `R` positive semidefinite, the information matrix
`P⁻¹ + Cᴴ R⁻¹ C` is positive definite. -/
theorem inv_add_conjTranspose_mul_inv_mul {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Field K] [PartialOrder K] [StarRing K] [AddLeftMono K]
    {P : Matrix n n K} (hP : P.PosDef) {R : Matrix m m K} (hR : R.PosSemidef)
    (C : Matrix m n K) : (P⁻¹ + Cᴴ * R⁻¹ * C).PosDef :=
  hP.inv.add_posSemidef (hR.inv.conjTranspose_mul_mul_same C)

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- Over a ring with trivial star, a congruence `M S Mᵀ` of a positive semidefinite matrix `S` is
positive semidefinite: this is `Matrix.PosSemidef.mul_mul_conjTranspose_same` with `Mᴴ = Mᵀ`. -/
theorem mul_mul_transpose_same {m n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [StarRing R] [TrivialStar R] {S : Matrix n n R} (hS : S.PosSemidef) (M : Matrix m n R) :
    (M * S * Mᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M

end Matrix.PosSemidef
