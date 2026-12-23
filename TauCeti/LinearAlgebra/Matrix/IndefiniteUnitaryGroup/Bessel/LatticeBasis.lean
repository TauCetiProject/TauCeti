/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic

/-!
# The lattice basis of the split form

The space `V = (ϱ hyperbolic planes) ⊕ X₀ ⊕ Ez`, with `X₀ = R^κ`, has the standard basis
`e_a, x_i, z, e*_a`, in which the Gram matrix is `splitGram ϱ (middleGram N)`. Given a unit `π`
with `N = π (star π)` and an index `k₀ : κ`, the lattice basis replaces `x_{k₀}` by
`x_{k₀}/(star π) + z/N`. This file gives the change-of-basis matrix and the Gram matrix in the
lattice basis.

## Main definitions

* `TauCeti.latticeMiddleGram`: the Gram matrix of `X₀ ⊕ Ez` in the lattice basis.
* `TauCeti.middleInclusionMatrix`: the lattice-basis coordinates of the `x_i`.
* `TauCeti.besselLatticeBasis`: the change-of-basis matrix whose columns are the lattice basis.

## Main statements

* `TauCeti.coe_besselLatticeBasis`, `TauCeti.coe_besselLatticeBasis_inv`: its matrix and the
  matrix of its inverse, as block matrices.
* `TauCeti.conjTranspose_besselLatticeBasis_mul_splitGram_mul`: the change of basis carries the
  standard Gram matrix to `splitGram ϱ (latticeMiddleGram N)`.
* `TauCeti.latticeMiddleGram_def` and the entry lemmas `TauCeti.latticeMiddleGram_inl_inl`, ...:
  the Gram matrix in the lattice basis, entry by entry; `TauCeti.isUnit_latticeMiddleGram`: it is
  invertible, and `TauCeti.splitGram_latticeMiddleGram_apply_mem`: its entries lie in every
  subalgebra.
* `TauCeti.conjTranspose_middleInclusionMatrix_mul_latticeMiddleGram_mul`: the `x_i` are
  orthonormal in lattice coordinates.
* `TauCeti.besselLatticeBasis_mem_blockTriangularGroup`,
  `TauCeti.besselLatticeBasis_mem_columnRowFixingSubgroup`: the change of basis is block
  triangular for the levels and fixes the basis vectors outside `X₀`.

## References

* Adapted from `New.besselLatticeBasis` and `New.gram_besselLatticeBasis` in `grh-lean` (revision
  `72fead1`, `grh/src/New/Spanning/Bessel/Basic.lean`, Apache 2.0, Copyright 2026 Anthropic PBC).
  The source's `New.Filling.scaleAt κ k₀ a` is Mathlib's `Matrix.diagonal (Pi.mulSingle k₀ a)`.
-/

public section

open Matrix

namespace TauCeti

section LatticeGram

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The Gram matrix of `X₀ ⊕ Ez` in the lattice basis `x_i` (`i ≠ k₀`), `x'_{k₀}`, `z`, where
`x'_{k₀} = x_{k₀}/(star π) + z/N` and `N = π (star π)`: the `x_i` have square `1`, `x'_{k₀}` is
isotropic and pairs with `z` to `-1`, and `z` has square `-N`. -/
def latticeMiddleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  let c : Matrix κ Unit R := Matrix.of fun i _ ↦ if i = k₀ then -1 else 0
  Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (0 : R))) c cᵀ (Matrix.of fun _ _ ↦ -N)

/-- `latticeMiddleGram` as a block matrix. -/
theorem latticeMiddleGram_def (N : R) :
    latticeMiddleGram κ k₀ N =
      Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (0 : R)))
        (Matrix.of fun i _ ↦ if i = k₀ then -1 else 0)
        (Matrix.of fun _ j ↦ if j = k₀ then -1 else 0) (Matrix.of fun _ _ ↦ -N) := by
  ext (i | _) (j | _) <;> simp [latticeMiddleGram]

@[simp]
theorem latticeMiddleGram_inl_inl (N : R) (i j : κ) :
    latticeMiddleGram κ k₀ N (.inl i) (.inl j) = if i = j ∧ i ≠ k₀ then 1 else 0 := by
  by_cases hij : i = j <;> by_cases hi : i = k₀ <;>
    simp [latticeMiddleGram, Matrix.diagonal_apply, Pi.mulSingle_apply, hij, hi]

@[simp]
theorem latticeMiddleGram_inl_inr (N : R) (i : κ) (u : Unit) :
    latticeMiddleGram κ k₀ N (.inl i) (.inr u) = if i = k₀ then -1 else 0 := by
  simp [latticeMiddleGram]

@[simp]
theorem latticeMiddleGram_inr_inl (N : R) (u : Unit) (j : κ) :
    latticeMiddleGram κ k₀ N (.inr u) (.inl j) = if j = k₀ then -1 else 0 := by
  simp [latticeMiddleGram]

@[simp]
theorem latticeMiddleGram_inr_inr (N : R) (u v : Unit) :
    latticeMiddleGram κ k₀ N (.inr u) (.inr v) = -N := by
  simp [latticeMiddleGram]

end LatticeGram

section BlockHelpers

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- A block matrix whose lower-right block is a `2 × 2` block matrix with lower-right entry
`1` multiplies as its lower-right blocks do. -/
private theorem fromBlocks_one_mul_eq_one (ϱ : ℕ) {X Y : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    (hXY : X * Y = 1) :
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks X 0 0 1) *
        Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks Y 0 0 1) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) := by
  simp [Matrix.fromBlocks_multiply, hXY]

/-- The product of two block matrices built from diagonal `Pi.mulSingle` blocks is `1` when the
diagonal entries are inverse and the lower-left entries cancel. -/
private theorem fromBlocks_diagonal_mulSingle_mul_eq_one {a a' c c' : R} (ha : a * a' = 1)
    (hc : c * a' + c' = 0) :
    Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ a)) 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then c else 0)
        (1 : Matrix Unit Unit R) *
      Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ a')) 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then c' else 0)
        (1 : Matrix Unit Unit R) = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Pi.mulSingle_apply, Matrix.diagonal_apply, Matrix.one_apply] <;> grind

end BlockHelpers

section InclusionMatrix

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R] [StarRing R]

/-- The matrix of the inclusion `X₀ → X₀ ⊕ Ez` in the lattice basis: its column `i` holds the
lattice-basis coordinates of `x_i`. For `i ≠ k₀` this is `x_i`; for `k₀` it is
`(star π) x'_{k₀} - z/π`, where `x'_{k₀} = x_{k₀}/(star π) + z/N` with `N = π (star π)`. -/
def middleInclusionMatrix (p : Rˣ) : Matrix (κ ⊕ Unit) κ R :=
  Matrix.fromRows (Matrix.diagonal (Pi.mulSingle k₀ (star (p : R))))
    (Matrix.of fun _ j ↦ if j = k₀ then -((p⁻¹ : Rˣ) : R) else 0)

@[simp]
theorem middleInclusionMatrix_inl (p : Rˣ) (i j : κ) :
    middleInclusionMatrix κ k₀ p (.inl i) j =
      if i = j then (if i = k₀ then star (p : R) else 1) else 0 := by
  by_cases hij : i = j <;> simp [middleInclusionMatrix, Pi.mulSingle_apply, hij]

@[simp]
theorem middleInclusionMatrix_inr (p : Rˣ) (u : Unit) (j : κ) :
    middleInclusionMatrix κ k₀ p (.inr u) j = if j = k₀ then -((p⁻¹ : Rˣ) : R) else 0 := by
  simp [middleInclusionMatrix]

/-- The lattice-basis coordinates of the standard basis `x_i, z` of `X₀ ⊕ Ez`, as a block matrix:
the middle block of the inverse of `besselLatticeBasis`. -/
private theorem fromCols_middleInclusionMatrix (p : Rˣ) :
    Matrix.fromCols (middleInclusionMatrix κ k₀ p) (Matrix.fromRows 0 (1 : Matrix Unit Unit R)) =
      Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star (p : R)))) 0
        (Matrix.of fun (_ : Unit) (j : κ) ↦ if j = k₀ then -((p⁻¹ : Rˣ) : R) else 0)
        (1 : Matrix Unit Unit R) := by
  ext (i | i) (j | j) <;> simp [middleInclusionMatrix]

end InclusionMatrix

section LatticeBasis

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R] [StarRing R]

/-- The invertible matrix whose columns are the lattice basis: `e_a`, `x_i` for `i ≠ k₀`,
`x_{k₀}/(star π) + z/N`, `z`, `e*_a`. -/
def besselLatticeBasis (ϱ : ℕ) (p : Rˣ) : GL (BesselIndex ϱ κ) R where
  val :=
    Matrix.fromBlocks 1 0 0
      (Matrix.fromBlocks
        (Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)))) 0
          (Matrix.of fun _ j ↦ if j = k₀ then (((p * star p)⁻¹ : Rˣ) : R) else 0) 1)
        0 0 1)
  inv := Matrix.fromBlocks 1 0 0
    (Matrix.fromBlocks
      (Matrix.fromCols (middleInclusionMatrix κ k₀ p) (Matrix.fromRows 0 1)) 0 0 1)
  val_inv := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one κ ϱ (fromBlocks_diagonal_mulSingle_mul_eq_one κ k₀ ?_ ?_)
    · simp [← star_mul]
    · simp [mul_right_comm _ ((p⁻¹ : Rˣ) : R), ← star_mul]
  inv_val := by
    rw [fromCols_middleInclusionMatrix]
    refine fromBlocks_one_mul_eq_one κ ϱ (fromBlocks_diagonal_mulSingle_mul_eq_one κ k₀ ?_ ?_)
    · simp [← star_mul]
    · simp [mul_comm (star ((p⁻¹ : Rˣ) : R))]

/-- The matrix of `besselLatticeBasis`: the identity outside `X₀ ⊕ Ez`, and on `X₀ ⊕ Ez` the
columns `x_i` for `i ≠ k₀`, `x_{k₀}/(star π) + z/N` and `z`. -/
@[simp]
theorem coe_besselLatticeBasis (ϱ : ℕ) (p : Rˣ) :
    ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks
          (Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)))) 0
            (Matrix.of fun _ j ↦ if j = k₀ then (((p * star p)⁻¹ : Rˣ) : R) else 0) 1)
          0 0 1) :=
  (rfl)

/-- The matrix of the inverse of `besselLatticeBasis`: on `X₀ ⊕ Ez` its columns are the
lattice-basis coordinates `middleInclusionMatrix` of the `x_i`, and `z`. It is not a `simp`
lemma, since `simp` rewrites the inverse of a unit to the matrix inverse
(`Matrix.coe_units_inv`). -/
theorem coe_besselLatticeBasis_inv (ϱ : ℕ) (p : Rˣ) :
    (((besselLatticeBasis κ k₀ ϱ p)⁻¹ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks
          (Matrix.fromCols (middleInclusionMatrix κ k₀ p) (Matrix.fromRows 0 1)) 0 0 1) :=
  (rfl)

/-- The `x_i` are orthonormal for the Gram matrix in the lattice basis: in lattice coordinates
`middleInclusionMatrix`, the form on `X₀` is the identity. -/
theorem conjTranspose_middleInclusionMatrix_mul_latticeMiddleGram_mul (p : Rˣ) (N : R)
    (hN : (p : R) * star (p : R) = N) :
    (middleInclusionMatrix κ k₀ p)ᴴ * latticeMiddleGram κ k₀ N * middleInclusionMatrix κ k₀ p =
      1 := by
  subst hN
  have hp : (p : R) * ((p⁻¹ : Rˣ) : R) = 1 := Units.mul_inv p
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
    latticeMiddleGram_inl_inl, latticeMiddleGram_inl_inr, latticeMiddleGram_inr_inl,
    latticeMiddleGram_inr_inr, middleInclusionMatrix_inl, middleInclusionMatrix_inr,
    Finset.univ_unique, Finset.sum_singleton, apply_ite star, star_zero, star_one, star_neg,
    star_star, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> by_cases hij : i = j <;>
    simp [hi, hj, hij, Matrix.one_apply] <;> grind

/-- Conjugating the hyperbolic block form by a block-diagonal matrix with middle block
`A` conjugates its middle block by `A`. -/
private theorem fromBlocks_conjTranspose_hyperbolicForm_mul {κ : Type*} [Fintype κ]
    {R : Type*} [CommRing R] [StarRing R] (ϱ : ℕ)
    {A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R} (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R) :
    ((Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R))ᴴ *
        Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
          (Matrix.fromBlocks T 0 0 0) *
        (Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks A 0 0 1) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 0 (Matrix.fromCols 0 1) (Matrix.fromRows 0 1)
        (Matrix.fromBlocks (Aᴴ * T * A) 0 0 0) := by
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromBlocks_mul_fromRows]

/-- The change of basis to the lattice basis intertwines the standard and lattice Gram
matrices. -/
theorem conjTranspose_besselLatticeBasis_mul_splitGram_mul (ϱ : ℕ) (p : Rˣ) (N : R)
    (hN : (p : R) * star (p : R) = N) :
    ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)ᴴ *
        splitGram ϱ (middleGram N) *
      ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      splitGram ϱ (latticeMiddleGram κ k₀ N) := by
  subst hN
  let A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)))) 0
      (Matrix.of fun _ j ↦ if j = k₀ then (((p * star p)⁻¹ : Rˣ) : R) else 0) 1
  have h_mid : Aᴴ * middleGram ((p : R) * star (p : R)) * A =
      latticeMiddleGram κ k₀ ((p : R) * star (p : R)) := by
    ext (i | i) (j | j) <;>
      simp [A, latticeMiddleGram, Pi.mulSingle_apply, Matrix.fromBlocks_conjTranspose,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
        Function.swap] <;>
      grind [star_star, star_mul, star_one, star_zero, Units.mul_inv, Units.inv_mul]
  -- `splitGram ϱ` is the abbreviation `hyperbolicGram (Fin ϱ)`
  rw [coe_besselLatticeBasis, splitGram, splitGram, hyperbolicGram_eq_fromBlocks,
    fromBlocks_conjTranspose_hyperbolicForm_mul, h_mid, hyperbolicGram_eq_fromBlocks]

/-- The lattice basis is block upper triangular for the levels of the split form: it only mixes
the middle basis vectors, which all have the level `ϱ`. -/
theorem besselLatticeBasis_mem_blockTriangularGroup (ϱ : ℕ) (p : Rˣ) :
    besselLatticeBasis κ k₀ ϱ p ∈ blockTriangularGroup R (splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit)) := by
  rw [mem_blockTriangularGroup_iff]
  rintro (a | m | a) (b | m' | b) h <;>
    simp_all [coe_besselLatticeBasis, Matrix.one_apply, Fin.ext_iff] <;> omega

/-- The lattice basis fixes the basis vectors `e_a`, `z` and `e*_a`, those of floor at most `ϱ`:
it only changes the basis vectors of `X₀`. -/
theorem besselLatticeBasis_mem_columnRowFixingSubgroup (ϱ : ℕ) (p : Rˣ) :
    besselLatticeBasis κ k₀ ϱ p ∈
      columnRowFixingSubgroup R {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ := by
  rw [mem_columnRowFixingSubgroup_iff]
  refine ⟨?_, by simp⟩
  rintro (b | (m | u) | b) hj (a | (m' | u') | a) <;>
    simp_all [coe_besselLatticeBasis, Matrix.one_apply]

end LatticeBasis

section LatticeGramEntries

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The entries of the Gram matrix in the lattice basis lie in every subalgebra: they are `0`,
`±1` and `-N`. -/
theorem splitGram_latticeMiddleGram_apply_mem {S : Type*} [CommRing S] [Algebra S R]
    (A : Subalgebra S R) (ϱ N : ℕ) (i j : BesselIndex ϱ κ) :
    splitGram ϱ (latticeMiddleGram κ k₀ (N : R)) i j ∈ A := by
  rcases i with a | (m | u) | a <;> rcases j with b | (m' | u') | b <;>
    simp [latticeMiddleGram, Pi.mulSingle_apply, Matrix.one_apply, Matrix.diagonal_apply,
      apply_ite, zero_mem, one_mem, natCast_mem]

end LatticeGramEntries

section LatticeGramUnit

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The middle Gram matrix in the lattice basis is invertible: on `x_{k₀}, z` it is
`!![0, -1; -1, -N]`, with inverse `!![N, -1; -1, 0]`, and it is `1` on the other `x_i`. -/
theorem isUnit_latticeMiddleGram (N : R) : IsUnit (latticeMiddleGram κ k₀ N) := by
  let c : Matrix κ Unit R := Matrix.of fun i _ ↦ if i = k₀ then -1 else 0
  let L' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (Matrix.diagonal (Function.update 1 k₀ N)) c cᵀ 0
  refine ⟨⟨latticeMiddleGram κ k₀ N, L', ?_, ?_⟩, rfl⟩
  · ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> by_cases hij : i = j <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Pi.mulSingle_apply, Fintype.sum_sum_type]
    · by_cases hi : i = k₀ <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply,
          Matrix.diagonal_apply, Pi.mulSingle_apply, Fintype.sum_sum_type]
    · by_cases hj : j = k₀ <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply,
          Matrix.diagonal_apply, Fintype.sum_sum_type]
    · simp [L', c, latticeMiddleGram, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]
  · ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> by_cases hij : i = j <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Function.update_apply, Fintype.sum_sum_type]
    · by_cases hi : i = k₀ <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply,
          Matrix.diagonal_apply, Function.update_apply, Fintype.sum_sum_type]
    · by_cases hj : j = k₀ <;>
        simp_all [L', c, latticeMiddleGram, Matrix.mul_apply,
          Matrix.diagonal_apply, Fintype.sum_sum_type]
    · simp [L', c, latticeMiddleGram, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]

end LatticeGramUnit

end TauCeti
