/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The lattice basis of the split form

The space `V = (ϱ hyperbolic planes) ⊕ X₀ ⊕ Ez`, with `X₀ = R^κ`, has the standard basis
`e_a, x_i, z, e*_a`, in which the Gram matrix is `splitGram ϱ (middleGram N)`. Given a unit `π`
with `N = (star π) π` and an index `k₀ : κ`, the lattice basis replaces `x_{k₀}` by
`x_{k₀}/(star π) + z/N`. This file gives the change-of-basis matrix and the Gram matrix in the
lattice basis.

The purpose of the lattice basis is to fix the integral structure on `V`. Over the finite adeles,
its integral span is the lattice whose stabiliser in the unitary group of `V` is the compact open
subgroup used in the Bessel construction, and the level subgroups are the kernels of reduction in
these coordinates. The new vector is isotropic and pairs with `z` to `-1`, so the Gram matrix
`latticeMiddleGram` is invertible over every ring containing `N`, whereas `middleGram N` is
invertible only where `N` is. It is therefore the form that the integral points preserve and that
can be reduced modulo a prime dividing `N`.

## Main definitions

* `TauCeti.latticeMiddleGram`: the Gram matrix of `X₀ ⊕ Ez` in the lattice basis.
* `TauCeti.besselLatticeBasis`: the change-of-basis matrix whose columns are the lattice basis.

## Main statements

* `TauCeti.besselLatticeBasis_def`, `TauCeti.coe_besselLatticeBasis`: its factorization in `GL` and
  its matrix as a block matrix. The change of basis mixes `x_{k₀}` with `z` and fixes every other
  basis vector; it is a dilation at `x_{k₀}` composed with a transvection into `z`.
  `TauCeti.coe_besselLatticeBasis_inv`: the block matrix of its inverse.
* `TauCeti.conjTranspose_besselLatticeBasis_mul_splitGram_mul`: the change of basis carries the
  standard Gram matrix to `splitGram ϱ (latticeMiddleGram κ k₀ N)`.
* `TauCeti.latticeMiddleGram_def` and the entry lemmas `TauCeti.latticeMiddleGram_inl_inl`, …:
  the Gram matrix in the lattice basis, entry by entry; `TauCeti.isUnit_latticeMiddleGram`,
  `TauCeti.det_latticeMiddleGram`: it is invertible, with determinant `-1`.
* `TauCeti.isHermitian_latticeMiddleGram`: the Gram matrix in the lattice basis is hermitian when
  `star N = N`; `TauCeti.map_latticeMiddleGram`: an additive map `f` preserving `1` carries it to
  the Gram matrix for `f N`; `TauCeti.latticeMiddleGram_mem_matrix`: its entries lie in any subring
  containing `N`.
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

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*} [Zero R] [One R] [Neg R]

/-- The Gram matrix of `X₀ ⊕ Ez` in the lattice basis `x_i` (`i ≠ k₀`), `x'_{k₀}`, `z`, where
`x'_{k₀} = x_{k₀}/(star π) + z/N` and `N = (star π) π`: the `x_i` have square `1`, `x'_{k₀}` is
isotropic and pairs with `z` to `-1`, and `z` has square `-N`. -/
def latticeMiddleGram (N : R) : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
  let c : Matrix κ Unit R := Matrix.single k₀ () (-1)
  Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (0 : R))) c cᵀ (Matrix.of fun _ _ ↦ -N)

/-- `latticeMiddleGram` as a block matrix. -/
theorem latticeMiddleGram_def (N : R) :
    latticeMiddleGram κ k₀ N =
      Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (0 : R)))
        (Matrix.single k₀ () (-1))
        (Matrix.single () k₀ (-1)) (Matrix.of fun _ _ ↦ -N) := by
  simp [latticeMiddleGram, Matrix.transpose_single]

@[simp]
theorem latticeMiddleGram_inl_inl (N : R) (i j : κ) :
    latticeMiddleGram κ k₀ N (.inl i) (.inl j) = if i = j ∧ i ≠ k₀ then 1 else 0 := by
  by_cases hij : i = j <;> by_cases hi : i = k₀ <;>
    simp [latticeMiddleGram, Matrix.diagonal_apply, Pi.mulSingle_apply, hij, hi]

@[simp]
theorem latticeMiddleGram_inl_inr (N : R) (i : κ) (u : Unit) :
    latticeMiddleGram κ k₀ N (.inl i) (.inr u) = if i = k₀ then -1 else 0 := by
  simp [latticeMiddleGram, Matrix.single_apply, eq_comm]

@[simp]
theorem latticeMiddleGram_inr_inl (N : R) (u : Unit) (j : κ) :
    latticeMiddleGram κ k₀ N (.inr u) (.inl j) = if j = k₀ then -1 else 0 := by
  simp [latticeMiddleGram, Matrix.single_apply, eq_comm]

@[simp]
theorem latticeMiddleGram_inr_inr (N : R) (u v : Unit) :
    latticeMiddleGram κ k₀ N (.inr u) (.inr v) = -N := by
  simp [latticeMiddleGram]

end LatticeGram

section LatticeGramRing

variable (κ : Type*) [DecidableEq κ] (k₀ : κ) {R : Type*}

/-- Mapping `latticeMiddleGram κ k₀ N` entrywise along an additive map preserving `1` replaces `N`
by its image. -/
@[simp]
theorem map_latticeMiddleGram [AddGroup R] [One R] {S F : Type*} [SubtractionMonoid S]
    [One S] [FunLike F R S] [AddMonoidHomClass F R S] [OneHomClass F R S] (f : F) (N : R) :
    (latticeMiddleGram κ k₀ N).map f = latticeMiddleGram κ k₀ (f N) := by
  ext (i | u) (j | v) <;> simp [apply_ite f]

/-- The Gram matrix in the lattice basis is hermitian when `N` is self-adjoint, as `N = (star π) π`
is. -/
theorem isHermitian_latticeMiddleGram [NonAssocRing R] [StarRing R] {N : R} (hN : star N = N) :
    (latticeMiddleGram κ k₀ N).IsHermitian := by
  ext (i | u) (j | v) <;> simp [apply_ite star, hN]
  -- the entries at `i, j : κ`, where the two conditions differ by `i = j`
  grind

/-- The Gram matrix in the lattice basis has entries in any subring containing `N`. -/
theorem latticeMiddleGram_mem_matrix [Fintype κ] [NonAssocRing R] {𝒪 : Subring R} {N : R}
    (hN : N ∈ 𝒪) : latticeMiddleGram κ k₀ N ∈ 𝒪.matrix := by
  refine Subring.mem_matrix.2 ?_
  rintro (i | ⟨⟩) (j | ⟨⟩) <;>
    simp [apply_ite (· ∈ 𝒪), 𝒪.zero_mem, 𝒪.one_mem, 𝒪.neg_mem, hN]

/-- The middle Gram matrix in the lattice basis is invertible: on `x'_{k₀}, z`, where
`x'_{k₀} = x_{k₀}/(star π) + z/N`, it is `!![0, -1; -1, -N]`, with inverse `!![N, -1; -1, 0]`,
and it is `1` on the `x_i` with `i ≠ k₀`. -/
theorem isUnit_latticeMiddleGram [Fintype κ] [Ring R] (N : R) :
    IsUnit (latticeMiddleGram κ k₀ N) := by
  let L' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ N))
      (Matrix.single k₀ () (-1)) (Matrix.single () k₀ (-1)) 0
  have hdiag : (fun i ↦ (Pi.mulSingle k₀ (0 : R) : κ → R) i * (Pi.mulSingle k₀ N : κ → R) i) =
      Pi.mulSingle k₀ 0 := by
    simpa [Pi.mul_def] using (Pi.mulSingle_mul (f := fun _ : κ ↦ R) k₀ 0 N).symm
  have hdiag' : (fun i ↦ (Pi.mulSingle k₀ N : κ → R) i * (Pi.mulSingle k₀ (0 : R) : κ → R) i) =
      Pi.mulSingle k₀ 0 := by
    simpa [Pi.mul_def] using (Pi.mulSingle_mul (f := fun _ : κ ↦ R) k₀ N 0).symm
  have h1 : Matrix.diagonal (Pi.mulSingle k₀ (0 : R)) + Matrix.single k₀ k₀ (1 : R) = 1 := by
    rw [← Matrix.diagonal_single, Matrix.diagonal_add, Matrix.diagonal_eq_one]
    simpa [Pi.mulSingle, Pi.single, Pi.add_def] using
      (Function.update_add (1 : κ → R) 0 k₀ 0 1).symm
  have hN : (Matrix.of fun (_ _ : Unit) ↦ -N) = Matrix.diagonal (fun _ : Unit ↦ -N) := by
    ext ⟨⟩ ⟨⟩; simp
  have h2 : Matrix.single () () (1 : R) = (1 : Matrix Unit Unit R) := by
    ext ⟨⟩ ⟨⟩; simp
  refine ⟨⟨latticeMiddleGram κ k₀ N, L', ?_, ?_⟩, rfl⟩
  · rw [latticeMiddleGram_def, hN, fromBlocks_multiply]
    simp [diagonal_mul_single, single_mul_diagonal, single_mul_single_same, hdiag, h1, h2,
      ← single_add, fromBlocks_one]
  · rw [latticeMiddleGram_def, hN, fromBlocks_multiply]
    simp [diagonal_mul_single, single_mul_diagonal, single_mul_single_same, hdiag', h1, h2,
      ← single_add, fromBlocks_one]

/-- The determinant of `latticeMiddleGram κ k₀ N` is `-1`. -/
@[simp]
theorem det_latticeMiddleGram [Fintype κ] [CommRing R] (N : R) :
    (latticeMiddleGram κ k₀ N).det = -1 := by
  let σ : Equiv.Perm (κ ⊕ Unit) := Equiv.swap (.inl k₀) (.inr ())
  have hsub : (latticeMiddleGram κ k₀ N).submatrix σ id =
      fromBlocks (diagonal fun j ↦ if j = k₀ then (-1 : R) else 1)
        (single k₀ () (-N)) 0 (of fun _ _ ↦ -1) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;>
        simp [σ, Equiv.swap_apply_def, hi, hj, Ne.symm, Matrix.diagonal_apply]
    · by_cases hi : i = k₀ <;>
        simp [σ, Equiv.swap_apply_def, hi, Ne.symm]
    · by_cases hj : j = k₀ <;>
        simp [σ, hj, eq_comm]
    · simp [σ]
  have hdet : ((latticeMiddleGram κ k₀ N).submatrix σ id).det = 1 := by
    rw [hsub, det_fromBlocks_zero₂₁, det_diagonal, det_unique]
    simp
  have hperm := det_permute σ (latticeMiddleGram κ k₀ N)
  rw [hdet, Equiv.Perm.sign_swap (by simp)] at hperm
  simpa using congrArg (- ·) hperm.symm

end LatticeGramRing

section LatticeBasis

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [Ring R] [StarMul R]

/-- The invertible matrix whose columns are the lattice basis attached to the unit `p`: `e_a`,
`x_i` for `i ≠ k₀`, the vector with `x_{k₀}` coordinate `star p⁻¹` and `z` coordinate
`p⁻¹ * star p⁻¹`, then `z` and `e*_a`. As `p⁻¹ * star p⁻¹` is the inverse of `N = star p * p`, the
changed vector is `x_{k₀}/(star p) + z/N`. The matrix is the dilation of `x_{k₀}` by `star p⁻¹`
followed by the transvection adding `p⁻¹` times the `x_{k₀}` coordinate to the `z` coordinate. -/
def besselLatticeBasis (ϱ : ℕ) (p : Rˣ) : GL (BesselIndex ϱ κ) R :=
  transvectionUnit
      (show BesselIndex.z ϱ κ ≠ (Sum.inr (Sum.inl (Sum.inl k₀)) : BesselIndex ϱ κ) by
        simp [BesselIndex.z])
      ((p⁻¹ : Rˣ) : R) *
    GeneralLinearGroup.diagonal (Pi.mulSingle (Sum.inr (Sum.inl (Sum.inl k₀))) (star p⁻¹))

/-- `besselLatticeBasis` as a product of a transvection and a diagonal matrix in `GL`. -/
theorem besselLatticeBasis_def (ϱ : ℕ) (p : Rˣ) :
    besselLatticeBasis κ k₀ ϱ p =
      transvectionUnit
          (show BesselIndex.z ϱ κ ≠ (Sum.inr (Sum.inl (Sum.inl k₀)) : BesselIndex ϱ κ) by
            simp [BesselIndex.z])
          ((p⁻¹ : Rˣ) : R) *
        GeneralLinearGroup.diagonal (Pi.mulSingle (Sum.inr (Sum.inl (Sum.inl k₀))) (star p⁻¹)) :=
  (rfl)

/-- The matrix of `besselLatticeBasis`: the identity outside `X₀ ⊕ Ez`, and on `X₀ ⊕ Ez` the
columns `x_i` for `i ≠ k₀`, the vector with `x_{k₀}` coordinate `star p⁻¹` and `z` coordinate
`p⁻¹ * star p⁻¹`, and `z`. -/
@[simp]
theorem coe_besselLatticeBasis (ϱ : ℕ) (p : Rˣ) :
    ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks
          (Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)))) 0
            (Matrix.single () k₀ (((p⁻¹ : Rˣ) : R) * star ((p⁻¹ : Rˣ) : R))) 1)
          0 0 1) := by
  rw [besselLatticeBasis, Units.val_mul, coe_transvectionUnit_eq_one_add_single,
    GeneralLinearGroup.coe_diagonal_apply]
  ext i j
  rw [Matrix.mul_diagonal]
  rcases i with a | (m | u) | a <;> rcases j with b | (n | v) | b <;>
    simp [Matrix.single_apply, Matrix.one_apply, Pi.mulSingle_apply, BesselIndex.z,
      Units.val_one, apply_ite (fun w : Rˣ ↦ (w : R)), Matrix.diagonal_apply] <;>
    grind

/-- The matrix of `(besselLatticeBasis κ k₀ ϱ p)⁻¹`: the identity outside `X₀ ⊕ Ez`, and on
`X₀ ⊕ Ez` the columns `x_i` for `i ≠ k₀`, the vector with `x_{k₀}` coordinate `star p` and `z`
coordinate `-p⁻¹`, and `z`. -/
theorem coe_besselLatticeBasis_inv (ϱ : ℕ) (p : Rˣ) :
    (((besselLatticeBasis κ k₀ ϱ p)⁻¹ : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      Matrix.fromBlocks 1 0 0
        (Matrix.fromBlocks
          (Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star (p : R)))) 0
            (Matrix.single () k₀ (-((p⁻¹ : Rˣ) : R))) 1)
          0 0 1) := by
  have hstar : star ((p⁻¹ : Rˣ) : R) * star (p : R) = 1 := by
    simpa using (star p).inv_mul
  have hdiag : (fun i ↦ (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)) : κ → R) i *
      (Pi.mulSingle k₀ (star (p : R)) : κ → R) i) = 1 := by
    ext i
    by_cases hi : i = k₀ <;> simp [hi, hstar]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [coe_besselLatticeBasis]
  simp [fromBlocks_multiply, single_mul_diagonal, mul_assoc, hstar, hdiag, ← single_add,
    fromBlocks_one]

/-- The lattice basis fixes the basis vectors `e_a`, `z` and `e*_a`, those of floor at most `ϱ`:
it only changes the basis vectors of `X₀`. -/
theorem besselLatticeBasis_mem_columnRowFixingSubgroup (ϱ : ℕ) (p : Rˣ) :
    besselLatticeBasis κ k₀ ϱ p ∈
      columnRowFixingSubgroup R {j : BesselIndex ϱ κ | besselFloor j < ϱ + 1} ∅ := by
  rw [mem_columnRowFixingSubgroup_iff]
  refine ⟨?_, by simp⟩
  rintro (b | (m | u) | b) hj (a | (m' | u') | a) <;>
    simp_all [coe_besselLatticeBasis, Matrix.one_apply]

/-- The change of basis to the lattice basis intertwines the standard and lattice Gram matrices,
for `N = star p * p`. The order of the factors matters when `R` is not commutative. -/
theorem conjTranspose_besselLatticeBasis_mul_splitGram_mul (ϱ : ℕ) (p : Rˣ) (N : R)
    (hN : star (p : R) * (p : R) = N) :
    ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)ᴴ *
        splitGram ϱ (middleGram N) *
      ((besselLatticeBasis κ k₀ ϱ p : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) =
      splitGram ϱ (latticeMiddleGram κ k₀ N) := by
  -- `p⁻¹ * star p⁻¹`, the `z` coordinate of the changed vector, is the inverse of `N`
  have hmul : N * (((p⁻¹ : Rˣ) : R) * star ((p⁻¹ : Rˣ) : R)) = 1 := by
    simpa [← hN] using (star p * p).mul_inv
  have hinv : ((p⁻¹ : Rˣ) : R) * star ((p⁻¹ : Rˣ) : R) * N = 1 := by
    simpa [← hN] using (star p * p).inv_mul
  let A : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R :=
    Matrix.fromBlocks (Matrix.diagonal (Pi.mulSingle k₀ (star ((p⁻¹ : Rˣ) : R)))) 0
      (Matrix.single () k₀ (((p⁻¹ : Rˣ) : R) * star ((p⁻¹ : Rˣ) : R))) 1
  have h_mid : Aᴴ * middleGram N * A = latticeMiddleGram κ k₀ N := by
    ext (i | i) (j | j) <;>
      simp [A, Pi.mulSingle_apply, Matrix.fromBlocks_conjTranspose, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.single_apply, apply_ite star, hmul,
        hinv] <;>
      grind
  rw [coe_besselLatticeBasis, conjTranspose_fromBlocks_mul_hyperbolicGram_mul_fromBlocks, h_mid]

end LatticeBasis

section LatticeBasisComm

variable (κ : Type*) [Fintype κ] [DecidableEq κ] (k₀ : κ) {R : Type*} [CommRing R]

/-- The lattice basis is block upper triangular for the levels of the split form: it only mixes
the middle basis vectors, which all have the level `ϱ`. -/
theorem besselLatticeBasis_mem_blockTriangularGroup [StarMul R] (ϱ : ℕ) (p : Rˣ) :
    besselLatticeBasis κ k₀ ϱ p ∈ blockTriangularGroup R (splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit)) := by
  rw [mem_blockTriangularGroup_iff, besselLatticeBasis, Units.val_mul, coe_transvectionUnit,
    GeneralLinearGroup.coe_diagonal_apply]
  have hle : splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit) (BesselIndex.z ϱ κ) ≤
      splitLevel (ϱ := ϱ) (μ := κ ⊕ Unit) (Sum.inr (Sum.inl (Sum.inl k₀))) := by
    simp [BesselIndex.z]
  exact (Matrix.blockTriangular_transvection hle _).mul (Matrix.blockTriangular_diagonal _)

end LatticeBasisComm

end TauCeti
