/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# `LDLᴴ` factorizations of positive-semidefinite matrices

Let `K` be a field with a partial order and a star ring structure making it a star-ordered ring,
for instance `ℚ` or `ℝ`. This file proves that every positive-semidefinite matrix `M` over `K`
indexed by a finite linear order factors as `M = L * diagonal d * Lᴴ` with `L` lower
unitriangular and `0 ≤ d` (`Matrix.PosSemidef.exists_LDL`), and conversely that every such
product is positive semidefinite (`Matrix.posSemidef_iff_exists_LDL`). When the star is trivial,
as over `ℚ` and `ℝ`, `Lᴴ` is the transpose `Lᵀ` (`Matrix.conjTranspose_eq_transpose_of_trivial`).

The factors are built over `K` itself, by symmetric Gaussian elimination: if the pivot `M 0 0`
is nonzero, the first column of `L` is the first column of `M` divided by the pivot, and the
remaining factors come from the Schur complement of the pivot. A zero pivot of a
positive-semidefinite matrix has a zero column below it, since the corresponding unit vector is a
null vector of its quadratic form (`Matrix.PosSemidef.dotProduct_mulVec_zero_iff`), so then the
first column of `L` is the first unit vector and the Schur complement is the lower-right block
itself. In particular a positive-semidefinite matrix with rational entries has a factorization
with rational `L` and `d`, which is an exact certificate of its semidefiniteness.

Mathlib's `LDL.lower_conj_diag` gives such a factorization for positive-definite matrices over
`ℝ` or `ℂ`, where every pivot is positive. Here pivots may vanish, and the coefficients are an
arbitrary star-ordered field.

Since a factorization over `K` is carried to one over `R` by a monotone ring homomorphism
`K →+* R` that commutes with the stars, such homomorphisms preserve positive semidefiniteness
(`Matrix.PosSemidef.map`). In particular a rational positive-semidefinite matrix stays positive
semidefinite in every linearly ordered star-ordered field, such as `ℝ`
(`Matrix.PosSemidef.map_ratCast`). Conversely, the quadratic form of a rational matrix at a
rational vector is the cast of its quadratic form over such a field, so the cast also reflects
positive semidefiniteness (`Matrix.posSemidef_map_ratCast_iff`); more generally so does every
star-commuting ring homomorphism that reflects the order (`Matrix.posSemidef_map_iff`).

## Main results

* `Matrix.PosSemidef.exists_LDL`: every positive-semidefinite matrix is `L * diagonal d * Lᴴ`
  with `L` lower unitriangular and `0 ≤ d`.
* `Matrix.posSemidef_iff_exists_LDL`: positive semidefiniteness is equivalent to the existence of
  such a factorization.
* `Matrix.PosSemidef.map`, `Matrix.PosSemidef.map_ratCast`: monotone star-preserving ring
  homomorphisms, and in particular casts from `ℚ`, preserve positive semidefiniteness.
* `Matrix.posSemidef_map_iff`, `Matrix.posSemidef_map_ratCast_iff`: star-commuting ring
  homomorphisms that reflect the order, and in particular casts from `ℚ`, also reflect positive
  semidefiniteness.
-/

public section

namespace Matrix

open OrderDual

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] [StarOrderedRing K]

omit [PartialOrder K] [StarOrderedRing K] in
/-- In a Hermitian matrix indexed by `Fin (n + 1)`, multipliers `l` of the first column,
`M 0 0 * l i = M i.succ 0`, also give the first row. -/
private theorem IsHermitian.apply_zero_succ {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hM : M.IsHermitian) {l : Fin n → K} (hal : ∀ i, M 0 0 * l i = M i.succ 0) (j : Fin n) :
    M 0 j.succ = M 0 0 * star (l j) := by
  rw [← hM.apply 0 0, ← star_mul', hal, hM.apply]

omit [StarOrderedRing K] in
/-- The Schur complement of the pivot `M 0 0` in a positive-semidefinite matrix indexed by
`Fin (n + 1)` is positive semidefinite, for multipliers `l` with `M 0 0 * l i = M i.succ 0`. -/
private theorem PosSemidef.schur_posSemidef {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hM : M.PosSemidef) {l : Fin n → K} (hal : ∀ i, M 0 0 * l i = M i.succ 0) :
    (of fun i j : Fin n ↦ M i.succ j.succ - M 0 0 * l i * star (l j)).PosSemidef := by
  -- Split off the pivot as a `Unit` block and take the generalized Schur complement with the
  -- pseudo-inverse `(M 0 0)⁻¹`, which is valid even when the pivot vanishes.
  have hrow := hM.isHermitian.apply_zero_succ hal
  have hblocks : M.submatrix (Sum.elim (fun _ : Unit ↦ 0) Fin.succ)
      (Sum.elim (fun _ : Unit ↦ 0) Fin.succ) = fromBlocks (of fun _ _ ↦ M 0 0)
        (of fun _ (j : Fin n) ↦ M 0 j.succ) (of fun _ (j : Fin n) ↦ M 0 j.succ)ᴴ
        (of fun i j : Fin n ↦ M i.succ j.succ) := by
    ext (_ | i) (_ | j) <;> simp [hM.isHermitian.apply]
  have hS := (hblocks ▸ hM.submatrix _).schur_complement₁₁
    (P := of fun _ _ : Unit ↦ (M 0 0)⁻¹) (by ext; simp [star_inv₀, hM.isHermitian.apply])
    (by
      ext
      simp only [Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit, of_apply,
        Finset.sum_const, Finset.card_singleton, one_smul]
      simpa only [inv_inv] using mul_inv_mul_cancel (M 0 0)⁻¹)
  convert hS using 1
  ext i j
  simp only [of_apply, hrow, Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique,
    PUnit.default_eq_unit, conjTranspose_apply, star_mul', hM.isHermitian.apply 0 0, star_star,
    Finset.sum_const, Finset.card_singleton, one_smul, sub_right_inj]
  linear_combination -(l i * star (l j)) * mul_inv_mul_cancel (M 0 0)

omit [PartialOrder K] [StarOrderedRing K] in
/-- A factorization of a Hermitian matrix indexed by `Fin (n + 1)`, assembled from multipliers
`l` with `M 0 0 * l i = M i.succ 0` and a factorization of the Schur complement of the pivot
`M 0 0`. -/
private theorem IsHermitian.eq_mul_diagonal_mul_conjTranspose_of_schur {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hM : M.IsHermitian) {l : Fin n → K}
    (hal : ∀ i, M 0 0 * l i = M i.succ 0) {L : Matrix (Fin n) (Fin n) K} {d : Fin n → K}
    (hS : (of fun i j ↦ M i.succ j.succ - M 0 0 * l i * star (l j)) = L * diagonal d * Lᴴ) :
    M = of (Fin.cons (Fin.cons 1 0) fun i ↦ Fin.cons (l i) (L i)) *
      diagonal (Fin.cons (M 0 0) d) *
      (of (Fin.cons (Fin.cons 1 0) fun i ↦ Fin.cons (l i) (L i)))ᴴ := by
  have hrow := hM.apply_zero_succ hal
  have hS' : ∀ i j : Fin n, M i.succ j.succ =
      M 0 0 * l i * star (l j) + ∑ k, L i k * d k * star (L j k) := fun i j ↦ by
    have := congrFun₂ hS i j
    rw [of_apply, Matrix.mul_apply] at this
    simp only [mul_diagonal, conjTranspose_apply] at this
    rw [← this]; ring
  ext i j
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp only [of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, star_one, star_zero,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hrow, ← hal,
      hS']
  all_goals ring

/-- The `LDLᴴ` factorization for matrices indexed by `Fin n`, by induction on `n`. -/
private theorem PosSemidef.exists_LDL_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    (hM : M.PosSemidef) :
    ∃ (L : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ 0 ≤ d ∧ M = L * diagonal d * Lᴴ := by
  induction n with
  | zero => exact ⟨1, 0, fun i ↦ i.elim0, fun i ↦ i.elim0, le_rfl, Subsingleton.elim _ _⟩
  | succ n ih =>
    -- Divide the first column by the pivot. When the pivot vanishes, the first unit vector is a
    -- null vector of the quadratic form, hence of `M`, so the first column vanishes too.
    have hal : ∀ i : Fin n, M 0 0 * (M i.succ 0 / M 0 0) = M i.succ 0 := fun i ↦ by
      by_cases ha : M 0 0 = 0
      · have h := (hM.dotProduct_mulVec_zero_iff (x := Pi.single 0 1)).1 (by
          simpa [mulVec_single_one] using ha)
        simpa [ha, mulVec_single_one] using (congrFun h i.succ).symm
      · exact mul_div_cancel₀ _ ha
    obtain ⟨L, d, hL, hL1, hd, hLd⟩ := ih (hM.schur_posSemidef hal)
    refine ⟨_, _, ?_, ?_, ?_, hM.isHermitian.eq_mul_diagonal_mul_conjTranspose_of_schur hal hLd⟩
    · intro i j hij
      rw [toDual_lt_toDual] at hij
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd hij (lt_irrefl _)
      · simp
      · exact absurd hij (Fin.succ_pos _).not_gt
      · simpa using hL (toDual_lt_toDual.2 (Fin.succ_lt_succ_iff.1 hij))
    · intro i
      induction i using Fin.cases
      · simp
      · simpa using hL1 _
    · intro i
      induction i using Fin.cases
      · simpa using hM.diag_nonneg
      · simpa using hd _

/-- **`LDLᴴ` factorization of a positive-semidefinite matrix.** A positive-semidefinite matrix
over a star-ordered field, indexed by a finite linear order, factors as `L * diagonal d * Lᴴ`
with `L` lower unitriangular and `0 ≤ d`. The factors have entries in the same field, so a
rational positive-semidefinite matrix has a rational factorization. -/
theorem PosSemidef.exists_LDL {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι K}
    (hM : M.PosSemidef) :
    ∃ (L : Matrix ι ι K) (d : ι → K),
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ 0 ≤ d ∧ M = L * diagonal d * Lᴴ := by
  -- Transport the factorization along the increasing bijection with `Fin (card ι)`.
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  obtain ⟨L, d, hL, hL1, hd, hLd⟩ := (hM.submatrix e).exists_LDL_fin
  refine ⟨L.submatrix e.symm e.symm, d ∘ e.symm, fun i j hij ↦ hL ?_, fun i ↦ hL1 _,
    fun i ↦ hd _, ?_⟩
  · simpa using hij
  · have h : M = (M.submatrix e e).submatrix e.symm e.symm := by ext i j; simp
    -- Reindexing commutes with products, diagonal matrices and conjugate transposes.
    rw [h, hLd]
    simp [← submatrix_mul_equiv _ _ _ e.symm.toEquiv, submatrix_diagonal _ _ e.symm.injective,
      conjTranspose_submatrix]

/-- A matrix over a star-ordered field, indexed by a finite linear order, is positive
semidefinite if and only if it factors as `L * diagonal d * Lᴴ` with `L` lower unitriangular and
`0 ≤ d`. -/
theorem posSemidef_iff_exists_LDL {ι : Type*} [Fintype ι] [LinearOrder ι] {M : Matrix ι ι K} :
    M.PosSemidef ↔ ∃ (L : Matrix ι ι K) (d : ι → K),
      L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ 0 ≤ d ∧ M = L * diagonal d * Lᴴ := by
  refine ⟨PosSemidef.exists_LDL, ?_⟩
  rintro ⟨L, d, -, -, hd, rfl⟩
  exact (PosSemidef.diagonal hd).mul_mul_conjTranspose_same L

/-- A monotone ring homomorphism that commutes with the stars maps positive-semidefinite matrices
over a star-ordered field to positive-semidefinite matrices. -/
theorem PosSemidef.map {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] {M : Matrix n n K} (hM : M.PosSemidef) (f : K →+* R) (hf : Monotone f)
    (hstar : Function.Semiconj f star star) : (M.map f).PosSemidef := by
  classical
  refine posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  -- Reindex each finite principal submatrix by `Fin`, where it has an `LDLᴴ` factorization.
  let e := (Fintype.equivFin s).symm
  rw [← posSemidef_submatrix_equiv e, submatrix_submatrix, submatrix_map]
  obtain ⟨L, d, -, -, hd, hLd⟩ := (hM.submatrix ((↑) ∘ e)).exists_LDL
  rw [hLd, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero f), conjTranspose_map _ hstar]
  exact (PosSemidef.diagonal fun i ↦ by simpa using hf (hd i)).mul_mul_conjTranspose_same _

/-- The cast of a positive-semidefinite rational matrix to a linearly ordered star-ordered field,
such as `ℝ`, is positive semidefinite. -/
theorem PosSemidef.map_ratCast {n F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [StarRing F] [StarOrderedRing F] {M : Matrix n n ℚ} (hM : M.PosSemidef) :
    (M.map ((↑) : ℚ → F)).PosSemidef :=
  hM.map (Rat.castHom F) Rat.cast_mono fun x ↦ by simp [star_trivial]

/-- A ring homomorphism that commutes with the stars and both preserves and reflects the order
maps a matrix over a star-ordered field to a positive-semidefinite matrix if and only if the
matrix is positive semidefinite. -/
theorem posSemidef_map_iff {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] {M : Matrix n n K} {f : K →+* R} (hf : ∀ {a b}, f a ≤ f b ↔ a ≤ b)
    (hstar : Function.Semiconj f star star) : (M.map f).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun hM ↦ posSemidef_iff_submatrix_finset.2 fun s ↦ ?_,
    fun hM ↦ hM.map f (fun _ _ ↦ hf.2) hstar⟩
  -- On each finite principal submatrix, `f` carries the quadratic form over `K` to the one over
  -- `R`, and reflects its sign.
  have hs := posSemidef_iff_submatrix_finset.1 hM s
  rw [submatrix_map, posSemidef_iff_dotProduct_mulVec] at hs
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨(isHermitian_map_iff hstar
    fun a b h ↦ le_antisymm (hf.1 h.le) (hf.1 h.ge)).1 hs.1, fun x ↦ ?_⟩
  have := hs.2 (f ∘ x)
  rw [← hf, map_zero, f.map_dotProduct]
  convert this using 2
  · exact funext fun i ↦ hstar (x i)
  · exact funext (f.map_mulVec _ x)

/-- A rational matrix is positive semidefinite if and only if its cast to a linearly ordered
star-ordered field, such as `ℝ`, is positive semidefinite. -/
@[simp]
theorem posSemidef_map_ratCast_iff {n F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]
    [StarRing F] [StarOrderedRing F] {M : Matrix n n ℚ} :
    (M.map ((↑) : ℚ → F)).PosSemidef ↔ M.PosSemidef :=
  posSemidef_map_iff (f := Rat.castHom F) Rat.cast_le fun x ↦ by simp [star_trivial]

end Matrix
