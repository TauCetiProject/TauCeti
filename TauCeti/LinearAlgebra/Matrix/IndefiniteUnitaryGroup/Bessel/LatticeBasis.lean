/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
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
* `TauCeti.besselLatticeBasis`: the change-of-basis matrix whose columns are the lattice basis.

## Main statements

* `TauCeti.coe_besselLatticeBasis`: its matrix as a block matrix. The change of basis only mixes
  the basis vectors of `X₀`; it is a dilation at `x_{k₀}` composed with a transvection into `z`.
* `TauCeti.conjTranspose_besselLatticeBasis_mul_splitGram_mul`: the change of basis carries the
  standard Gram matrix to `splitGram ϱ (latticeMiddleGram N)`.
* `TauCeti.latticeMiddleGram_def` and the entry lemmas `TauCeti.latticeMiddleGram_inl_inl`, …:
  the Gram matrix in the lattice basis, entry by entry; `TauCeti.isUnit_latticeMiddleGram`: it is
  invertible.
* `TauCeti.isHermitian_latticeMiddleGram`: the Gram matrix in the lattice basis is hermitian when
  `star N = N`; `TauCeti.map_latticeMiddleGram`: a ring map `f` carries it to the Gram matrix for
  `f N`.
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

/-- Mapping `latticeMiddleGram κ k₀ N` entrywise along a ring map replaces `N` by its image. -/
@[simp]
theorem map_latticeMiddleGram {S : Type*} [CommRing S] (f : R →+* S) (N : R) :
    (latticeMiddleGram κ k₀ N).map f = latticeMiddleGram κ k₀ (f N) := by
  ext (i | u) (j | v) <;> simp [apply_ite f]

/-- The Gram matrix in the lattice basis is hermitian when `N` is self-adjoint, as `N = π (star π)`
is. -/
theorem isHermitian_latticeMiddleGram [StarRing R] {N : R} (hN : star N = N) :
    (latticeMiddleGram κ k₀ N).IsHermitian := by
  ext (i | u) (j | v) <;> simp [apply_ite star, hN]
  -- the entries at `i, j : κ`, where the two conditions differ by `i = j`
  grind

end LatticeGram

section LatticeGramUnit

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The middle Gram matrix in the lattice basis is invertible: on `x'_{k₀}, z`, where
`x'_{k₀} = x_{k₀}/(star π) + z/N`, it is `!![0, -1; -1, -N]`, with inverse `!![N, -1; -1, 0]`,
and it is `1` on the `x_i` with `i ≠ k₀`. -/
theorem isUnit_latticeMiddleGram (N : R) : IsUnit (latticeMiddleGram κ k₀ N) := by
  let c : Matrix κ Unit R := Matrix.of fun i _ ↦ if i = k₀ then -1 else 0
  let L' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (Matrix.diagonal (Function.update 1 k₀ N)) c cᵀ 0
  refine IsUnit.of_mul_eq_one L' ?_
  ext (i | ⟨⟩) (j | ⟨⟩)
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

end LatticeGramUnit

section LatticeBasis

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R] [StarRing R]

/-- The invertible matrix whose columns are the lattice basis: `e_a`, `x_i` for `i ≠ k₀`,
`x_{k₀}/(star π) + z/N`, `z`, `e*_a`. It is the dilation of `x_{k₀}` by `star π⁻¹` followed by the
transvection adding `π⁻¹` times the `x_{k₀}` coordinate to the `z` coordinate. -/
def besselLatticeBasis (ϱ : ℕ) (p : Rˣ) : GL (BesselIndex ϱ κ) R :=
  transvectionUnit
      (show BesselIndex.z ϱ κ ≠ (Sum.inr (Sum.inl (Sum.inl k₀)) : BesselIndex ϱ κ) by
        simp [BesselIndex.z])
      ((p⁻¹ : Rˣ) : R) *
    GeneralLinearGroup.diagonal (Pi.mulSingle (Sum.inr (Sum.inl (Sum.inl k₀))) (star p⁻¹))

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
          0 0 1) := by
  have hq : ((p⁻¹ : Rˣ) : R) * star ((p⁻¹ : Rˣ) : R) = ((p * star p)⁻¹ : Rˣ) := by
    rw [← Units.coe_star, ← Units.val_mul, star_inv, _root_.mul_inv_rev, mul_comm]
  rw [besselLatticeBasis, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    GeneralLinearGroup.coe_diagonal_apply]
  ext i j
  rw [Matrix.mul_diagonal]
  rcases i with a | (m | u) | a <;> rcases j with b | (n | v) | b <;>
    simp [Matrix.single_apply, Matrix.one_apply, Pi.mulSingle_apply, BesselIndex.z,
      Units.val_one, apply_ite (fun w : Rˣ ↦ (w : R)), hq,
      Matrix.diagonal_apply] <;>
    grind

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
  rw [coe_besselLatticeBasis, conjTranspose_fromBlocks_mul_splitGram_mul_fromBlocks, h_mid]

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

end TauCeti
