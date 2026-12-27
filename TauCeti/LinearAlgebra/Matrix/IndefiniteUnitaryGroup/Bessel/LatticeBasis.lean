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
negative line `z` by `-N`. When `N = star p * p` for a unit `p`, the single vector
`v = x_{k₀} * star p⁻¹ + z * N⁻¹` replaces `x_{k₀}`: its change-of-basis matrix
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

* `TauCeti.map_latticeMiddleGram`: `(latticeMiddleGram N k₀).map f = latticeMiddleGram (f N) k₀`
  for a ring homomorphism `f`.
* `TauCeti.isHermitian_latticeMiddleGram`: `latticeMiddleGram N k₀` is hermitian when `star N = N`.
* `TauCeti.isUnit_latticeMiddleGram`, `TauCeti.det_latticeMiddleGram`: `latticeMiddleGram N k₀` is
  invertible for every `N`, with determinant `-1`.
* `TauCeti.coe_besselLatticeBasis`, `TauCeti.coe_besselLatticeBasis_inv`: block-matrix formulas for
  `besselLatticeBasis p k₀` and its inverse.
* `TauCeti.gram_besselLatticeBasis`: conjugating the standard split form by
  `besselLatticeBasis p k₀` gives the split form with middle block `latticeMiddleGram N k₀`, when
  `N = star p * p`.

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
replaced by `v = x_{k₀} * star p⁻¹ + z * N⁻¹` (with `N = star p * p`): diagonal `1` at the `xᵢ`
with `i ≠ k₀`, `0` at `v`, `-N` at `z`, and the entries `-1` at `(v, z)` and `(z, v)`. -/
def latticeMiddleGram (N : R) (k₀ : X) : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
  fromBlocks (diagonal fun j ↦ if j = k₀ then 0 else 1)
    (single k₀ () (-1)) (single () k₀ (-1)) (of fun _ _ ↦ -N)

/-- The lattice middle Gram matrix written as a block matrix over `X ⊕ Unit`. -/
theorem latticeMiddleGram_eq_fromBlocks (N : R) (k₀ : X) :
    latticeMiddleGram N k₀ =
      fromBlocks (diagonal fun j ↦ if j = k₀ then 0 else 1)
        (single k₀ () (-1)) (single () k₀ (-1)) (of fun _ _ ↦ -N) :=
  (rfl)

@[simp] lemma latticeMiddleGram_inl_inl (N : R) (k₀ i j : X) :
    latticeMiddleGram N k₀ (.inl i) (.inl j) =
      diagonal (fun l ↦ if l = k₀ then (0 : R) else 1) i j := (rfl)

@[simp] lemma latticeMiddleGram_inl_inr (N : R) (k₀ i : X) (u : Unit) :
    latticeMiddleGram N k₀ (.inl i) (.inr u) = if i = k₀ then -1 else 0 := by
  simp [latticeMiddleGram, single_apply, eq_comm]

@[simp] lemma latticeMiddleGram_inr_inl (N : R) (k₀ : X) (u : Unit) (j : X) :
    latticeMiddleGram N k₀ (.inr u) (.inl j) = if j = k₀ then -1 else 0 := by
  simp [latticeMiddleGram, single_apply, eq_comm]

@[simp] lemma latticeMiddleGram_inr_inr (N : R) (k₀ : X) (u v : Unit) :
    latticeMiddleGram N k₀ (.inr u) (.inr v) = -N := (rfl)

end LatticeMiddleGram

/-- Mapping `latticeMiddleGram N k₀` entrywise along a ring map gives
`latticeMiddleGram (f N) k₀`. -/
@[simp]
theorem map_latticeMiddleGram {R S : Type*} [NonAssocRing R] [NonAssocRing S] {X : Type*}
    [DecidableEq X] (f : R →+* S) (N : R) (k₀ : X) :
    (latticeMiddleGram N k₀).map f = latticeMiddleGram (f N) k₀ := by
  ext (i | u) (j | v) <;> simp [Matrix.diagonal_apply, apply_ite f]

/-- The lattice middle Gram matrix is hermitian when `N` is self-adjoint. -/
theorem isHermitian_latticeMiddleGram {R : Type*} [NonAssocRing R] [StarRing R] {X : Type*}
    [DecidableEq X] {N : R} (hN : star N = N) (k₀ : X) :
    (latticeMiddleGram N k₀).IsHermitian := by
  rw [IsHermitian, latticeMiddleGram, fromBlocks_conjTranspose, conjTranspose_single,
    conjTranspose_single, star_neg, star_one]
  congr 1
  · ext i j
    simp [Matrix.diagonal_apply, apply_ite star]
    grind
  · ext ⟨⟩ ⟨⟩
    simp [hN]

/-- The lattice middle Gram matrix is invertible for every `N`, with inverse obtained by replacing
the `(k₀, k₀)` entry with `N` and the `(z, z)` entry with `0`. -/
theorem isUnit_latticeMiddleGram {R : Type*} [Ring R] {X : Type*} [Fintype X] [DecidableEq X]
    (N : R) (k₀ : X) : IsUnit (latticeMiddleGram N k₀) := by
  let inv : Matrix (X ⊕ Unit) (X ⊕ Unit) R :=
    fromBlocks (diagonal fun j ↦ if j = k₀ then N else 1)
      (single k₀ () (-1)) (single () k₀ (-1)) 0
  refine ⟨⟨latticeMiddleGram N k₀, inv, ?_, ?_⟩, rfl⟩
  · ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [inv, latticeMiddleGram, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply,
        single_apply, Matrix.one_apply] <;>
      grind
  · ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [inv, latticeMiddleGram, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply,
        single_apply, Matrix.one_apply] <;>
      grind

/-- The determinant of `latticeMiddleGram N k₀` is `-1`. -/
@[simp]
theorem det_latticeMiddleGram {R : Type*} [CommRing R] {X : Type*} [Fintype X] [DecidableEq X]
    (N : R) (k₀ : X) : (latticeMiddleGram N k₀).det = -1 := by
  let σ : Equiv.Perm (X ⊕ Unit) := Equiv.swap (.inl k₀) (.inr ())
  have hsub : (latticeMiddleGram N k₀).submatrix σ id =
      fromBlocks (diagonal fun j ↦ if j = k₀ then (-1 : R) else 1)
        (single k₀ () (-N)) 0 (of fun _ _ ↦ -1) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;>
        simp [σ, Equiv.swap_apply_def, hi, hj, Ne.symm, Matrix.diagonal_apply]
    · by_cases hi : i = k₀ <;>
        simp [σ, Equiv.swap_apply_def, hi, Ne.symm]
    · by_cases hj : j = k₀ <;>
        simp [σ, hj, Matrix.diagonal_apply]
    · simp [σ]
  have hdet : ((latticeMiddleGram N k₀).submatrix σ id).det = 1 := by
    rw [hsub, det_fromBlocks_zero₂₁, det_diagonal, det_unique]
    simp
  have hperm := det_permute σ (latticeMiddleGram N k₀)
  rw [hdet, Equiv.Perm.sign_swap (by simp)] at hperm
  simpa using congrArg (- ·) hperm.symm

section Ring

variable {R : Type*} [Ring R] [StarMul R] {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}

/-- The invertible change-of-basis matrix whose columns are the lattice basis (the hyperbolic
vectors `eₐ`, `eₐ*`; the `xᵢ` with `i ≠ k₀`; the vector
`v = x_{k₀} * star p⁻¹ + z * (star p * p)⁻¹`; and `z`). It is the identity on the hyperbolic
summands and replaces the column of `x_{k₀}`. -/
def besselLatticeBasis (p : Rˣ) (k₀ : X) : GL (BesselIndex r X) R :=
  fromBlocksGL (1, fromBlocksGL
    (fromBlocksGL (GeneralLinearGroup.diagonal (Pi.mulSingle k₀ (star p⁻¹)), 1) *
      lowerBlockGL (single () k₀ (↑(star p * p)⁻¹ : R)), 1))

/-- The matrix of `besselLatticeBasis p k₀`: the identity on the hyperbolic summands, with the
block lower-triangular lattice middle block on the central indices. -/
theorem coe_besselLatticeBasis (p : Rˣ) (k₀ : X) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      fromBlocks 1 0 0
        (fromBlocks
          (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
            (single () k₀ (↑(star p * p)⁻¹ : R)) 1)
          0 0 1) := by
  simp only [besselLatticeBasis, coe_fromBlocksGL, Units.val_mul, Units.val_one, coe_lowerBlockGL,
    GeneralLinearGroup.coe_diagonal_apply, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
  congr 4
  ext j
  by_cases hj : j = k₀ <;> simp [hj]

/-- The matrix of `(besselLatticeBasis p k₀)⁻¹`: the identity on the hyperbolic summands, with
diagonal scale `star p` and cross entry `-p⁻¹` at the column of `k₀`. -/
theorem coe_besselLatticeBasis_inv (p : Rˣ) (k₀ : X) :
    (↑(besselLatticeBasis (r := r) p k₀)⁻¹ : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      fromBlocks 1 0 0
        (fromBlocks
          (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p : R) else 1) 0
            (single () k₀ (-(↑p⁻¹ : R))) 1)
          0 0 1) := by
  simp only [besselLatticeBasis, ← map_inv, Prod.inv_mk, inv_one, _root_.mul_inv_rev,
    coe_fromBlocksGL, Units.val_mul, Units.val_one, lowerBlockGL_inv, coe_lowerBlockGL,
    GeneralLinearGroup.coe_diagonal_apply, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.one_mul, add_zero, zero_add, ← single_neg]
  congr 2
  refine fromBlocks_inj.2 ⟨?_, rfl, ?_, rfl⟩
  · congr 1
    ext j
    by_cases hj : j = k₀ <;> simp [hj]
  · ext ⟨⟩ j
    by_cases hj : j = k₀
    · subst hj
      simp [Matrix.mul_diagonal, Units.coe_star_inv, mul_assoc, ← star_mul]
    · simp [Matrix.mul_diagonal, hj, Ne.symm hj]

/-- Conjugating the standard split form `splitGram ϱ (middleGram N)` by the lattice change of basis
`besselLatticeBasis p k₀` yields the split form with middle block `latticeMiddleGram N k₀`, provided
`N = star p * p`. -/
theorem gram_besselLatticeBasis (p : Rˣ) (k₀ : X) (N : R) (hN : star (p : R) * p = N) :
    (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R)ᴴ *
        splitGram r (middleGram (κ := X) N) *
        (↑(besselLatticeBasis (r := r) p k₀) : Matrix (BesselIndex r X) (BesselIndex r X) R) =
      splitGram r (latticeMiddleGram N k₀) := by
  subst hN
  have hstar0 : star (0 : R) = 0 := by
    calc star (0 : R) = star (0 * star (0 : R)) := by rw [zero_mul]
      _ = star (star (0 : R)) * star 0 := star_mul _ _
      _ = 0 := by rw [star_star, zero_mul]
  have h_mid :
      (fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
          (single () k₀ (↑(star p * p)⁻¹ : R)) 1)ᴴ *
        middleGram (κ := X) (star (p : R) * p) *
        fromBlocks (diagonal fun j ↦ if j = k₀ then star (↑p⁻¹ : R) else 1) 0
          (single () k₀ (↑(star p * p)⁻¹ : R)) 1 =
      latticeMiddleGram (star (p : R) * p) k₀ := by
    have h_inv : (↑(star p * p)⁻¹ : R) = ↑p⁻¹ * star (↑p⁻¹ : R) := by
      simp [_root_.mul_inv_rev, Units.coe_star_inv]
    have h_mul : star (p : R) * p * (↑(star p * p)⁻¹ : R) = 1 := Units.mul_inv (star p * p)
    have h_mul' : (↑(star p * p)⁻¹ : R) * (star (p : R) * p) = 1 := Units.inv_mul (star p * p)
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [middleGram_eq_fromBlocks, diagonal, fromBlocks_conjTranspose, fromBlocks_multiply,
        Matrix.mul_apply, single_apply, hstar0] <;>
      grind [star_star, star_one, star_mul]
  have h0₁ : (0 : Matrix (Fin r) ((X ⊕ Unit) ⊕ Fin r) R)ᴴ = 0 := by ext; simp [hstar0]
  have h0₂ : (0 : Matrix ((X ⊕ Unit) ⊕ Fin r) (Fin r) R)ᴴ = 0 := by ext; simp [hstar0]
  have h0₃ : (0 : Matrix (X ⊕ Unit) (Fin r) R)ᴴ = 0 := by ext; simp [hstar0]
  have h0₄ : (0 : Matrix (Fin r) (X ⊕ Unit) R)ᴴ = 0 := by ext; simp [hstar0]
  have h1r : (1 : Matrix (Fin r) (Fin r) R)ᴴ = 1 := by
    ext i j; simp [Matrix.one_apply, apply_ite star, hstar0, eq_comm]
  rw [coe_besselLatticeBasis]
  simp only [splitGram, hyperbolicGram_eq_fromBlocks, fromBlocks_conjTranspose, h1r, h0₁, h0₂,
    h0₃, h0₄, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
    Matrix.one_mul, add_zero, zero_add, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, ← h_mid]

end Ring

end TauCeti
