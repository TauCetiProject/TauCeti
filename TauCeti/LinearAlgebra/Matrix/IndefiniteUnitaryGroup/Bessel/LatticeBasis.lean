/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SplitGram
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The lattice change of basis for the split Bessel frame

Let `R` be a ring with involution, `ϱ` a natural number and `X` a type with a distinguished index
`k₀`. On the split Bessel space `R^(BesselIndex ϱ X)` the standard middle block is
`middleGram N = diag(1_X, -N)`, pairing the positive vectors `xᵢ` (`i ∈ X`) by the identity and the
negative line `z` by `-N`. When `R` is commutative and `N = p * star p` for a unit `p`, the single
vector `v = x_{k₀} / star p + z / N` replaces `x_{k₀}`: its change-of-basis matrix
`besselLatticeBasis p k₀` carries the standard split form to `splitGram ϱ (latticeMiddleGram N k₀)`.

`besselLatticeBasis p k₀` is the identity on the hyperbolic summands and modifies only the middle
block, replacing the column of `x_{k₀}`. The middle Gram matrix in the new basis,
`latticeMiddleGram N k₀`, has diagonal `1` on the `xᵢ` with `i ≠ k₀`, `0` at `v`, `-N` at `z` and
the cross entries `-1` between `v` and `z`.

This is a change of basis intended for writing the finite-adelic unitary group of filling data in a
lattice-adapted basis. It parallels the diagonal `TauCeti.besselFrameDilation` of
`TauCeti/LinearAlgebra/Matrix/IndefiniteUnitaryGroup/Bessel/FrameDilation.lean`.

## Main definitions

* `TauCeti.latticeMiddleGram`: the middle Gram matrix `diag(1, -N)` written in the lattice basis.
* `TauCeti.besselLatticeBasis`: the change of basis to the lattice basis, an element of `GL`.

## Main results

* `TauCeti.isHermitian_latticeMiddleGram`: `latticeMiddleGram N k₀` is hermitian when `star N = N`.
* `TauCeti.coe_besselLatticeBasis`, `TauCeti.coe_besselLatticeBasis_inv`: block-matrix formulas for
  `besselLatticeBasis p k₀` and its inverse.
* `TauCeti.gram_besselLatticeBasis`: conjugating the standard split form by
  `besselLatticeBasis p k₀` gives the split form with middle block `latticeMiddleGram N k₀`, when
  `N = p * star p`.

## References

The definitions are adapted from the Lean project grh-lean, also called riemann-hypothesis
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/Bessel/Basic.lean` (declarations `New.latticeMiddleGram`,
`New.besselLatticeBasis` and `New.gram_besselLatticeBasis`).
-/

public section

open Matrix

namespace TauCeti

section LatticeMiddleGram

variable {R : Type*} [Zero R] [One R] [Neg R] {X : Type*} [DecidableEq X]

/-- The middle Gram matrix `diag(1_X, -N)` written in the lattice basis in which `x_{k₀}` is
replaced by `v = x_{k₀} / star p + z / N` (with `N = p * star p`): diagonal `1` at the `xᵢ` with
`i ≠ k₀`, `0` at `v`, `-N` at `z`, and the entries `-1` at `(v, z)` and `(z, v)`. -/
def latticeMiddleGram (N : R) (k₀ : X) : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
  fromBlocks (diagonal fun j ↦ if j = k₀ then 0 else 1)
    (of fun i (_ : Unit) ↦ if i = k₀ then -1 else 0)
    (of fun (_ : Unit) j ↦ if j = k₀ then -1 else 0) (of fun _ _ ↦ -N)

/-- The lattice middle Gram matrix written as a block matrix over `X ⊕ Unit`. -/
theorem latticeMiddleGram_eq_fromBlocks (N : R) (k₀ : X) :
    latticeMiddleGram N k₀ =
      fromBlocks (diagonal fun j ↦ if j = k₀ then 0 else 1)
        (of fun i (_ : Unit) ↦ if i = k₀ then -1 else 0)
        (of fun (_ : Unit) j ↦ if j = k₀ then -1 else 0) (of fun _ _ ↦ -N) :=
  (rfl)

@[simp] lemma latticeMiddleGram_inl_inl (N : R) (k₀ i j : X) :
    latticeMiddleGram N k₀ (.inl i) (.inl j) =
      diagonal (fun l ↦ if l = k₀ then (0 : R) else 1) i j := (rfl)

@[simp] lemma latticeMiddleGram_inl_inr (N : R) (k₀ i : X) (u : Unit) :
    latticeMiddleGram N k₀ (.inl i) (.inr u) = if i = k₀ then -1 else 0 := (rfl)

@[simp] lemma latticeMiddleGram_inr_inl (N : R) (k₀ : X) (u : Unit) (j : X) :
    latticeMiddleGram N k₀ (.inr u) (.inl j) = if j = k₀ then -1 else 0 := (rfl)

@[simp] lemma latticeMiddleGram_inr_inr (N : R) (k₀ : X) (u v : Unit) :
    latticeMiddleGram N k₀ (.inr u) (.inr v) = -N := (rfl)

end LatticeMiddleGram

/-- The lattice middle Gram matrix is hermitian when `N` is self-adjoint. -/
theorem isHermitian_latticeMiddleGram {R : Type*} [Ring R] [StarRing R] {X : Type*}
    [DecidableEq X] {N : R} (hN : star N = N) (k₀ : X) :
    (latticeMiddleGram N k₀).IsHermitian := by
  ext (i | u) (j | v) <;> simp [Matrix.diagonal_apply, apply_ite star, hN]
  grind

section Ring

variable {R : Type*} [Ring R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- The invertible change-of-basis matrix whose columns are the lattice basis (the hyperbolic
vectors `eₐ`, `eₐ*`; the `xᵢ` with `i ≠ k₀`; the vector `v = x_{k₀} / star p + z / (p * star p)`;
and `z`). It is the identity on the hyperbolic summands and replaces the column of `x_{k₀}`. -/
def besselLatticeBasis (p : Rˣ) (k₀ : X) : GL (BesselIndex r X) R :=
  fromBlocksGL (1, fromBlocksGL
    (fromBlocksGL (GeneralLinearGroup.diagonal (Pi.mulSingle k₀ (star p⁻¹)), 1) *
      lowerBlockGL (of fun (_ : Unit) j ↦ if j = k₀ then (↑(p * star p)⁻¹ : R) else 0), 1))

/-- The matrix of `besselLatticeBasis p k₀`: the identity on the hyperbolic summands, with the
block lower-triangular lattice middle block on the central indices. -/
theorem coe_besselLatticeBasis (p : Rˣ) (k₀ : X) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      fromBlocks 1 0 0
        (fromBlocks
          (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
            (of fun (_ : Unit) j ↦ if j = k₀ then (↑(p * star p)⁻¹ : R) else 0) 1)
          0 0 1) := by
  simp only [besselLatticeBasis, coe_fromBlocksGL, Units.val_mul, Units.val_one, coe_lowerBlockGL,
    GeneralLinearGroup.coe_diagonal_apply, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
  congr 4
  ext j
  by_cases hj : j = k₀ <;> simp [hj]

end Ring

section CommRing

variable {R : Type*} [CommRing R] [StarRing R] {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- The matrix of `(besselLatticeBasis p k₀)⁻¹`: the identity on the hyperbolic summands, with
diagonal scale `star p` and cross entry `-p⁻¹` at the column of `k₀`. -/
theorem coe_besselLatticeBasis_inv (p : Rˣ) (k₀ : X) :
    (↑(besselLatticeBasis (r := r) p k₀)⁻¹ : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      fromBlocks 1 0 0
        (fromBlocks
          (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p : R) else 1) 0
            (of fun (_ : Unit) j ↦ if j = k₀ then -(↑p⁻¹ : R) else 0) 1)
          0 0 1) := by
  simp only [besselLatticeBasis, ← map_inv, Prod.inv_mk, inv_one, _root_.mul_inv_rev,
    coe_fromBlocksGL, Units.val_mul, Units.val_one, lowerBlockGL_inv, coe_lowerBlockGL,
    GeneralLinearGroup.coe_diagonal_apply, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.one_mul, add_zero, zero_add]
  congr 2
  refine fromBlocks_inj.2 ⟨?_, rfl, ?_, rfl⟩
  · congr 1
    ext j
    by_cases hj : j = k₀ <;> simp [hj]
  · ext ⟨⟩ j
    by_cases hj : j = k₀
    · subst hj
      simp [Matrix.mul_diagonal]
      grind [star_mul, Units.mul_inv, star_one]
    · simp [Matrix.mul_diagonal, hj]

/-- Conjugating the standard split form `splitGram ϱ (middleGram N)` by the lattice change of basis
`besselLatticeBasis p k₀` yields the split form with middle block `latticeMiddleGram N k₀`, provided
`N = p * star p`. -/
theorem gram_besselLatticeBasis (p : Rˣ) (k₀ : X) (N : R) (hN : (p : R) * star ↑p = N) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R)ᴴ *
        splitGram r (middleGram (κ := X) N) *
        (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      splitGram r (latticeMiddleGram N k₀) := by
  subst hN
  have h_norm : (p : R) * star ↑p * (↑(p * star p)⁻¹ : R) = 1 := Units.mul_inv (p * star p)
  have h_mid :
      (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
          (of fun (_ : Unit) j ↦ if j = k₀ then (↑(p * star p)⁻¹ : R) else 0) 1)ᴴ *
        middleGram (κ := X) ((p : R) * star ↑p) *
        fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
          (of fun (_ : Unit) j ↦ if j = k₀ then (↑(p * star p)⁻¹ : R) else 0) 1 =
      latticeMiddleGram ((p : R) * star ↑p) k₀ := by
    have h_inv : (↑(p * star p)⁻¹ : R) = ↑p⁻¹ * star (↑p⁻¹ : R) := by
      simp [_root_.mul_inv_rev, Units.coe_star_inv, mul_comm]
    ext (i | i) (j | j) <;>
      simp [middleGram_eq_fromBlocks, diagonal, fromBlocks_conjTranspose, fromBlocks_multiply,
        Matrix.mul_apply] <;>
      grind [star_star, star_mul, star_one, star_zero]
  rw [coe_besselLatticeBasis]
  simp only [splitGram, hyperbolicGram_eq_fromBlocks, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, fromCols_mul_fromBlocks,
    fromBlocks_mul_fromRows, ← h_mid]

end CommRing

end TauCeti
