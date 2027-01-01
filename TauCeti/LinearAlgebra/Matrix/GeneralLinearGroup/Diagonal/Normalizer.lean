/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# The normalizer of the diagonal torus

Over a commutative semiring with cancellation by nonzero elements and at least two units, an
invertible matrix normalizes the diagonal torus exactly when it is monomial: it is a diagonal
matrix followed by a permutation matrix. The permutation is unique, and multiplication of
monomial matrices multiplies these permutations. Consequently the quotient of the normalizer by
the diagonal torus is canonically the symmetric group. In dimensions zero and one, the quotient
is trivial over any semiring, without cancellation or nontrivial-unit assumptions.

This is the group-of-points calculation behind the Weyl group of the diagonal maximal torus in
`GL_n`.  It complements `TauCeti.SplitTorus.coordinatePermMulEquivWeylGroup`, which identifies the
Weyl group of the corresponding coordinate root datum with the same permutation group.

## Main declarations

* `TauCeti.permutationGL`: the permutation-matrix embedding in `GL`.
* `TauCeti.coe_permutationGL_inv_mul_mul_permutationGL_apply`: conjugation by a permutation matrix
  relabels both matrix indices.
* `TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply` and
  `TauCeti.coe_permutationGL_mul_diagGL_inv_mul_mul_apply_self`: entry and diagonal formulas for
  conjugation by `permutationGL σ * GeneralLinearGroup.diagonal t`.
* `TauCeti.coe_diagGL_mul_permutationGL_mul_mul_inv_apply`: the entry formula for conjugation of an
  arbitrary square matrix by `GeneralLinearGroup.diagonal d * permutationGL σ`.
* `TauCeti.permutationGL_mul_mul_inv`: conjugation by a permutation matrix is reindexing along
  the permutation, `Equiv.reindexGL`.
* `TauCeti.permutationGL_swap_inv`, `TauCeti.permutationGL_swap_mul_self`, and
  `TauCeti.permutationGL_swap_self`: the permutation matrix of a transposition is its own inverse,
  squares to `1`, and equals `1` when both indices coincide.
* `TauCeti.permutationGL_swap_mul_diagGL_mul_permutationGL_swap`: in size two, conjugation by the
  swap exchanges the two diagonal entries.
* `TauCeti.map_permutationGL`: a ring homomorphism maps permutation matrices to permutation
  matrices.
* `TauCeti.doubleCoset_diagGL_comp_perm`: permuting the diagonal entries of a diagonal matrix
  preserves its double coset for the image of `GL ι R → GL ι S`.
* `TauCeti.det_permutationGL`: the determinant of a permutation matrix is the sign of the
  permutation.
* `TauCeti.det_diagGL_mul_permutationGL`: the determinant of a monomial matrix.
* `TauCeti.vecMul_permutationGL_mul_diagGL`: the row action of a permutation matrix times a
  diagonal matrix permutes and rescales the coordinates.
* `TauCeti.diagGL_mul_permutationGL`, `TauCeti.permutationGL_mul_diagGL`,
  `TauCeti.permutationGL_mul_diagGL_mulSingle`, and
  `TauCeti.permutationGL_addRight_neg_inv_mul_diagGL_mul_permutationGL_addRight_inv_mul_diagGL`:
  moving a permutation matrix past a diagonal one, in either direction, relabels the diagonal
  entries, and composing cyclic-shift monomial matrices multiplies their diagonal factors.
* `TauCeti.diagGL_mul_permutationGL_injective` and `TauCeti.diagGL_mul_permutationGL_inj`: over a
  nontrivial semiring both factors of a monomial matrix
  `GeneralLinearGroup.diagonal d * permutationGL σ` are
  determined by the product; `TauCeti.permutationGL_mul_diagGL_inj` is the same statement for
  `permutationGL σ * GeneralLinearGroup.diagonal v`.
* `TauCeti.permutationGL_mem_diagonalTorus_iff`: over a nontrivial semiring a permutation matrix
  is diagonal only for the trivial permutation.
* `TauCeti.permutationGL_mem_normalizer_range_diagonal`, `TauCeti.permutationGL_mem_normalizer`:
  permutation matrices normalize the group of diagonal matrices.
* `TauCeti.exists_eq_diagGL_mul_permutationGL_of_forall_ne`: an invertible matrix whose
  conjugation keeps a coordinate-separating family of diagonal matrices diagonal is monomial.
* `TauCeti.mem_normalizer_diagonalTorus_iff_exists`: normalizing matrices are precisely products
  of a diagonal matrix and a permutation matrix.
* `TauCeti.diagonalNormalizerPerm`: the permutation homomorphism from the normalizer.
* `TauCeti.diagonalNormalizer_mul_diagGL_mul_inv`: conjugation by a normalizer element relabels
  diagonal coordinates by its coordinate permutation.
* `TauCeti.diagonalNormalizerQuotientMulEquivPerm`: the normalizer quotient is the symmetric
  group.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 19.7 and Section 21.1.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), Sections 16.1 and 26.3.
-/

public section

open Matrix

namespace TauCeti

universe u

noncomputable section

variable {k : Type u} {n : ℕ}

section Permutation

variable [Semiring k]

/-- A permutation as an invertible matrix.  The inverse in the matrix entry is what makes this a
homomorphism with Mathlib's convention for multiplication in `Equiv.Perm`. -/
def permutationGL {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Equiv.Perm ι →* GL ι k :=
  (Matrix.permMatrixHom (R := k)).toHomUnits

/-- The matrix underlying `permutationGL σ` is the permutation matrix of `σ⁻¹`. -/
@[simp]
theorem permutationGL_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (permutationGL (k := k) σ : Matrix ι ι k) = σ⁻¹.permMatrix k :=
  by
    rw [permutationGL, MonoidHom.coe_toHomUnits]
    rfl

/-- Left multiplication by `permutationGL σ` permutes the rows: row `i` of `permutationGL σ * M`
is row `σ⁻¹ i` of `M`. -/
theorem coe_permutationGL_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix ι κ k) : (permutationGL (k := k) σ : Matrix ι ι k) * M = M.submatrix ⇑σ⁻¹ id := by
  rw [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul]

/-- Right multiplication by `permutationGL σ` permutes the columns: column `j` of
`M * permutationGL σ` is column `σ j` of `M`. -/
theorem mul_coe_permutationGL {ι κ : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (M : Matrix κ ι k) : M * (permutationGL (k := k) σ : Matrix ι ι k) = M.submatrix id ⇑σ := by
  rw [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Equiv.Perm.inv_def,
    Equiv.symm_symm]

/-- The conjugate transpose of `permutationGL σ` is `permutationGL σ⁻¹`. -/
theorem conjTranspose_coe_permutationGL [StarRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    (permutationGL (k := k) σ : Matrix ι ι k)ᴴ = permutationGL (k := k) σ⁻¹ := by
  rw [permutationGL_coe, permutationGL_coe, conjTranspose_permMatrix]

/-- Right multiplication by `permutationGL σ` permutes the columns: the `(i, j)` entry of
`g * permutationGL σ` is the `(i, σ j)` entry of `g`. -/
@[simp]
theorem coe_mul_permutationGL_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (g : GL ι k)
    (σ : Equiv.Perm ι) (i j : ι) :
    ((g * permutationGL (k := k) σ : GL ι k) : Matrix ι ι k) i j =
      (g : Matrix ι ι k) i (σ j) := by
  rw [Units.val_mul, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

/-- Conjugation by `permutationGL σ` relabels both indices: the `(i, j)` entry of
`(permutationGL σ)⁻¹ * g * permutationGL σ` is the `(σ i, σ j)` entry of `g`. -/
theorem coe_permutationGL_inv_mul_mul_permutationGL_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (g : GL ι k) (i j : ι) :
    (((permutationGL (k := k) σ)⁻¹ * g * permutationGL (k := k) σ : GL ι k) :
        Matrix ι ι k) i j = (g : Matrix ι ι k) (σ i) (σ j) := by
  rw [coe_mul_permutationGL_apply, ← map_inv, Units.val_mul, permutationGL_coe, inv_inv,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id]

/-- Conjugating an arbitrary square matrix by the monomial matrix
`GeneralLinearGroup.diagonal d * permutationGL σ` permutes and rescales its entries by
`(i, j) ↦ d i * x (σ⁻¹ i) (σ⁻¹ j) * (d j)⁻¹`. -/
theorem coe_diagGL_mul_permutationGL_mul_mul_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → kˣ) (σ : Equiv.Perm ι) (x : Matrix ι ι k) (i j : ι) :
    ((GeneralLinearGroup.diagonal d * permutationGL (k := k) σ : GL ι k).val * x *
        (GeneralLinearGroup.diagonal d * permutationGL (k := k) σ)⁻¹.val) i j =
      (d i : k) * x (σ⁻¹ i) (σ⁻¹ j) * ((d j)⁻¹ : kˣ) := by
  have h : (GeneralLinearGroup.diagonal d * permutationGL (k := k) σ).val * x *
      (GeneralLinearGroup.diagonal d * permutationGL (k := k) σ)⁻¹.val =
      (GeneralLinearGroup.diagonal d).val * ((permutationGL (k := k) σ).val * x *
        (permutationGL (k := k) σ)⁻¹.val) * (GeneralLinearGroup.diagonal d)⁻¹.val := by
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
  rw [h, coe_diagGL_mul_mul_inv_apply, ← map_inv, permutationGL_coe, permutationGL_coe,
    Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  simp [Equiv.Perm.inv_def]

/-- Conjugating `g : GL ι k` by `permutationGL σ * GeneralLinearGroup.diagonal t` rescales and
permutes its entries by
`(i, j) ↦ (t i)⁻¹ * g (σ i) (σ j) * t j`. -/
theorem coe_permutationGL_mul_diagGL_inv_mul_mul_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (t : ι → kˣ) (g : GL ι k) (i j : ι) :
    (((permutationGL (k := k) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
        (permutationGL (k := k) σ * GeneralLinearGroup.diagonal t) : GL ι k) : Matrix ι ι k) i j =
      ((t i)⁻¹ : kˣ) * (g : Matrix ι ι k) (σ i) (σ j) * (t j : kˣ) := by
  have h : (permutationGL (k := k) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
      (permutationGL (k := k) σ * GeneralLinearGroup.diagonal t) =
      (GeneralLinearGroup.diagonal t)⁻¹ * ((permutationGL (k := k) σ)⁻¹ * g *
          permutationGL (k := k) σ) * GeneralLinearGroup.diagonal t := by
    simp [mul_assoc]
  rw [h, diagGL_inv_mul_mul_apply, coe_permutationGL_inv_mul_mul_permutationGL_apply]

/-- Conjugating `g : GL ι R` by `permutationGL σ * GeneralLinearGroup.diagonal t` permutes its
diagonal entries by
`σ`. -/
theorem coe_permutationGL_mul_diagGL_inv_mul_mul_apply_self {R : Type*}
    [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (t : ι → Rˣ)
    (g : GL ι R) (i : ι) :
    (((permutationGL (k := R) σ * GeneralLinearGroup.diagonal t)⁻¹ * g *
        (permutationGL (k := R) σ * GeneralLinearGroup.diagonal t) : GL ι R) : Matrix ι ι R) i i =
      (g : Matrix ι ι R) (σ i) (σ i) := by
  rw [coe_permutationGL_mul_diagGL_inv_mul_mul_apply, mul_right_comm, Units.inv_mul,
    one_mul]

/-- Conjugation by `permutationGL σ` reindexes both matrix indices along `σ`. -/
theorem permutationGL_mul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (g : GL ι k) :
    permutationGL (k := k) σ * g * (permutationGL (k := k) σ)⁻¹ = σ.reindexGL k g := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [coe_mul_permutationGL_apply, Units.val_mul, permutationGL_coe, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, Equiv.coe_reindexGL]
  simp [Equiv.Perm.inv_def]

/-- The permutation matrix of a transposition is its own inverse. -/
@[simp]
theorem permutationGL_swap_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} :
    (permutationGL (k := k) (Equiv.swap a b))⁻¹ = permutationGL (k := k) (Equiv.swap a b) := by
  rw [← map_inv, Equiv.swap_inv]

/-- The permutation matrix of a transposition squares to the identity. -/
@[simp]
theorem permutationGL_swap_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} :
    permutationGL (k := k) (Equiv.swap a b) * permutationGL (k := k) (Equiv.swap a b) = 1 := by
  rw [← map_mul, Equiv.swap_mul_self, map_one]

/-- The permutation matrix of a trivial transposition `Equiv.swap a a` is the identity. -/
theorem permutationGL_swap_self {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι} :
    permutationGL (k := k) (Equiv.swap a a) = 1 := by
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, map_one]

/-- Moving a permutation matrix past a diagonal one relabels the diagonal entries. -/
theorem diagGL_mul_permutationGL {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (t : ι → kˣ) :
    GeneralLinearGroup.diagonal t * permutationGL (k := k) σ =
      permutationGL (k := k) σ * GeneralLinearGroup.diagonal fun i ↦ t (σ i) := by
  rw [mul_diagGL_of_coe_eq_permMatrix _ σ⁻¹ (permutationGL_coe σ)]
  congr 2
  funext i
  simp

/-- Moving a diagonal matrix past a permutation matrix relabels the diagonal entries. -/
theorem permutationGL_mul_diagGL {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (d : ι → kˣ) :
    permutationGL (k := k) σ * GeneralLinearGroup.diagonal d =
        GeneralLinearGroup.diagonal (fun i ↦ d (σ⁻¹ i)) * permutationGL (k := k) σ :=
  mul_diagGL_of_coe_eq_permMatrix _ σ⁻¹ (permutationGL_coe σ) d

/-- The row action of a permutation matrix times a diagonal matrix: the coordinates of `v` are
permuted and multiplied by the diagonal entries. -/
theorem vecMul_permutationGL_mul_diagGL {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : Equiv.Perm ι) (d : ι → Rˣ) (v : ι → R) :
    v ᵥ* ((permutationGL (k := R) σ * GeneralLinearGroup.diagonal d : GL ι R) : Matrix ι ι R) =
      fun i ↦ v (σ i) * (d i : R) := by
  rw [Units.val_mul, permutationGL_coe, GeneralLinearGroup.coe_diagonal_apply,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_permMatrix]
  funext i
  rw [Matrix.vecMul_diagonal, Function.comp_apply, Equiv.Perm.inv_symm]

/-- Moving a single-coordinate diagonal matrix past a permutation matrix shifts its active index
from `i` to `σ i`. -/
theorem permutationGL_mul_diagGL_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (i : ι) (x : kˣ) :
    permutationGL (k := k) σ * GeneralLinearGroup.diagonal (Pi.mulSingle i x) =
      GeneralLinearGroup.diagonal (Pi.mulSingle (σ i) x) * permutationGL (k := k) σ := by
  rw [permutationGL_mul_diagGL]
  congr 2
  exact Pi.mulSingle_comp_equiv σ.symm i x

/-- Conjugating a diagonal matrix by a permutation matrix relabels its diagonal entries. -/
@[simp]
theorem permutationGL_mul_diagGL_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (t : ι → kˣ) :
    permutationGL (k := k) σ * GeneralLinearGroup.diagonal t * (permutationGL (k := k) σ)⁻¹ =
      GeneralLinearGroup.diagonal (fun i ↦ t (σ⁻¹ i)) := by
  rw [permutationGL_mul_diagGL, mul_inv_cancel_right]

/-- Conjugating a diagonal matrix of size two by the permutation matrix of the swap exchanges its
two entries. -/
@[simp]
theorem permutationGL_swap_mul_diagGL_mul_permutationGL_swap (a b : kˣ) :
    permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1) * GeneralLinearGroup.diagonal ![a, b] *
        permutationGL (k := k) (Equiv.swap (0 : Fin 2) 1) =
      GeneralLinearGroup.diagonal ![b, a] := by
  have h := permutationGL_mul_diagGL_mul_inv (Equiv.swap (0 : Fin 2) 1) ![a, b]
  rw [permutationGL_swap_inv, Equiv.swap_inv] at h
  exact h.trans (congrArg _ (Matrix.cons_cons_comp_swap_zero_one a b ![]))

/-- **Uniqueness of the monomial factorization** over a nontrivial semiring: the diagonal and
permutation factors of `GeneralLinearGroup.diagonal d * permutationGL σ` are determined by the
product. -/
theorem diagGL_mul_permutationGL_injective [Nontrivial k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    Function.Injective fun p : (ι → kˣ) × Equiv.Perm ι ↦
      (GeneralLinearGroup.diagonal p.1 * permutationGL (k := k) p.2 : GL ι k) := by
  rintro ⟨d, σ⟩ ⟨d', σ'⟩ h
  obtain rfl : σ = σ' := Equiv.ext fun j ↦ by
    by_contra hne
    have := congrArg (fun g : GL ι k ↦ (g : Matrix ι ι k) (σ j) j) h
    simp [hne] at this
  exact Prod.ext (GeneralLinearGroup.diagonal_injective (mul_right_cancel h)) rfl

/-- Two monomial factorizations `GeneralLinearGroup.diagonal d * permutationGL σ` agree exactly when
both their
diagonal and their permutation factors agree, over a nontrivial semiring. -/
@[simp]
theorem diagGL_mul_permutationGL_inj [Nontrivial k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d e : ι → kˣ} {σ τ : Equiv.Perm ι} :
    (GeneralLinearGroup.diagonal d * permutationGL σ : GL ι k) = GeneralLinearGroup.diagonal e *
        permutationGL τ ↔ d = e ∧ σ = τ :=
  (diagGL_mul_permutationGL_injective.eq_iff (a := (d, σ)) (b := (e, τ))).trans Prod.ext_iff

/-- Two monomial factorizations `permutationGL σ * GeneralLinearGroup.diagonal v` agree exactly when
both their
permutation and their diagonal factors agree, over a nontrivial semiring. This is
`TauCeti.diagGL_mul_permutationGL_inj` for the other factor order. -/
@[simp]
theorem permutationGL_mul_diagGL_inj [Nontrivial k] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ τ : Equiv.Perm ι} {v u : ι → kˣ} :
    (permutationGL σ * GeneralLinearGroup.diagonal v : GL ι k) = permutationGL τ *
        GeneralLinearGroup.diagonal u ↔ σ = τ ∧ v = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  rw [permutationGL_mul_diagGL, permutationGL_mul_diagGL, diagGL_mul_permutationGL_inj] at h
  obtain ⟨hd, rfl⟩ := h
  exact ⟨rfl, funext fun i ↦ by simpa using congrFun hd (σ i)⟩

/-- A permutation matrix is diagonal only for the trivial permutation, over a nontrivial
semiring. -/
theorem permutationGL_mem_diagonalTorus_iff [Nontrivial k] {σ : Equiv.Perm (Fin n)} :
    permutationGL (k := k) σ ∈ diagonalTorus k n ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_one]; exact one_mem _⟩
  obtain ⟨d, hd⟩ := mem_diagonalTorus_iff_exists_diagGL.mp h
  have hfactor : GeneralLinearGroup.diagonal (1 : Fin n → kˣ) * permutationGL (k := k) σ =
      GeneralLinearGroup.diagonal d * permutationGL (k := k) 1 := by
    rw [map_one, one_mul, map_one, mul_one, hd]
  exact (diagGL_mul_permutationGL_inj.1 hfactor).2

/-- Permutation matrices normalize the group of diagonal matrices, for any finite index type. For
`Fin n` this is `TauCeti.permutationGL_mem_normalizer`. -/
theorem permutationGL_mem_normalizer_range_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    permutationGL (k := k) σ ∈ Subgroup.normalizer
      ((GeneralLinearGroup.diagonal (n := ι) (R := k)).range : Set (GL ι k)) :=
  MonoidHom.mem_normalizer_range_of_surjective _ (σ⁻¹).injective.surjective_comp_right
    fun t ↦ by rw [permutationGL_mul_diagGL, mul_inv_cancel_right, Function.comp_def]

/-- Permutation matrices normalize the diagonal torus. -/
theorem permutationGL_mem_normalizer (σ : Equiv.Perm (Fin n)) :
    permutationGL (k := k) σ ∈
      Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)) := by
  have h : diagonalTorus k n = (GeneralLinearGroup.diagonal (n := Fin n) (R := k)).range :=
    Subgroup.ext fun _ ↦ mem_diagonalTorus_iff_exists_diagGL.trans MonoidHom.mem_range.symm
  exact h ▸ permutationGL_mem_normalizer_range_diagonal σ

end Permutation

/-- A ring homomorphism maps the permutation matrix of `σ` to the permutation matrix of `σ`. -/
@[simp]
theorem map_permutationGL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    Matrix.GeneralLinearGroup.map f (permutationGL (k := R) σ) = permutationGL (k := S) σ := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, apply_ite f]

/-- **Permuting the diagonal entries does not change the double coset of a diagonal matrix** for
the image of `GL ι R → GL ι S`. -/
theorem doubleCoset_diagGL_comp_perm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → Sˣ) (σ : Equiv.Perm ι) :
    DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal fun i ↦ t (σ i))
        (GeneralLinearGroup.map (n := ι) f).range (GeneralLinearGroup.map (n := ι) f).range =
      DoubleCoset.doubleCoset (GeneralLinearGroup.diagonal t)
        (GeneralLinearGroup.map (n := ι) f).range (GeneralLinearGroup.map (n := ι) f).range := by
  have hmem (τ : Equiv.Perm ι) : permutationGL (k := S) τ ∈
      (GeneralLinearGroup.map (n := ι) f).range := ⟨permutationGL τ, map_permutationGL f τ⟩
  refine DoubleCoset.doubleCoset_eq_of_mem (DoubleCoset.mem_doubleCoset.mpr
    ⟨(permutationGL σ)⁻¹, inv_mem (hmem σ), permutationGL σ, hmem σ, ?_⟩)
  rw [mul_assoc, diagGL_mul_permutationGL, inv_mul_cancel_left]

/-- The determinant of the permutation matrix of `σ` is the sign of `σ`. -/
@[simp]
theorem det_permutationGL {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) :
    Matrix.GeneralLinearGroup.det (permutationGL (k := R) σ) =
      Units.map (Int.castRingHom R) (Equiv.Perm.sign σ) := by
  ext
  simp [permutationGL_coe, Matrix.det_permutation]

/-- The determinant of a monomial matrix is the sign of its permutation times the product of its
nonzero entries. -/
theorem det_diagGL_mul_permutationGL {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → Rˣ) (σ : Equiv.Perm ι) :
    (GeneralLinearGroup.diagonal d * permutationGL σ).val.det =
      (Equiv.Perm.sign σ : ℤ) * ∏ i, (d i : R) := by
  simp [permutationGL_coe, Matrix.det_permutation, mul_comm]

/-- Conjugating a diagonal matrix by a monomial matrix
`GeneralLinearGroup.diagonal d * permutationGL σ` relabels its
diagonal entries along `σ`: the diagonal factor commutes with the diagonal matrix. -/
theorem diagGL_mul_permutationGL_mul_diagGL_mul_inv [CommSemiring k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (d : ι → kˣ) (σ : Equiv.Perm ι) (t : ι → kˣ) :
    GeneralLinearGroup.diagonal d * permutationGL (k := k) σ * GeneralLinearGroup.diagonal t *
        (GeneralLinearGroup.diagonal d * permutationGL (k := k) σ)⁻¹ =
      GeneralLinearGroup.diagonal (fun i ↦ t (σ⁻¹ i)) := by
  calc
    _ = GeneralLinearGroup.diagonal d * (permutationGL (k := k) σ *
        GeneralLinearGroup.diagonal t * (permutationGL (k := k) σ)⁻¹) *
          (GeneralLinearGroup.diagonal d)⁻¹ := by group
    _ = GeneralLinearGroup.diagonal (fun i ↦ t (σ⁻¹ i)) := by
      rw [permutationGL_mul_diagGL_mul_inv, ((Commute.all d _).map GeneralLinearGroup.diagonal).eq,
        mul_inv_cancel_right]

/-- In dimensions zero and one, the diagonal normalizer quotient is trivial over any
semiring. -/
instance [Semiring k] [Subsingleton (Fin n)] :
    Subsingleton (Subgroup.normalizerQuotient (diagonalTorus k n)) := by
  apply QuotientGroup.subsingleton_iff.mpr
  apply top_unique
  intro g _
  exact mem_diagonalTorus_iff.mpr (Matrix.isDiag_of_subsingleton _)

section Monomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Semiring k]

/-- An invertible matrix over a semiring is monomial, a diagonal matrix followed by a permutation
matrix, as soon as every row has at most one nonzero entry. -/
theorem exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero {g : GL ι k}
    (hrow : ∀ i j l, (g : Matrix ι ι k) i j ≠ 0 →
      (g : Matrix ι ι k) i l ≠ 0 → j = l) :
    ∃ d : ι → kˣ, ∃ σ : Equiv.Perm ι,
      g = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ := by
  rcases subsingleton_or_nontrivial k with _ | _
  · exact ⟨fun _ ↦ 1, 1, Subsingleton.elim _ _⟩
  let G : Matrix ι ι k := g
  let Ginv : Matrix ι ι k := (g⁻¹ : GL ι k)
  have hGGinv : G * Ginv = 1 := by
    simpa only [G, Ginv, ← Units.inv_eq_val_inv] using g.mul_inv
  have hGinvG : Ginv * G = 1 := by
    simpa only [G, Ginv, ← Units.inv_eq_val_inv] using g.inv_mul
  -- Every row of an invertible matrix has a nonzero entry.
  have hex (i : ι) : ∃ j, G i j ≠ 0 := by
    by_contra h
    push Not at h
    simpa [Matrix.mul_apply, h] using congr_fun₂ hGGinv i i
  choose f hf using hex
  have hf_iff (i j : ι) : G i j ≠ 0 ↔ j = f i :=
    ⟨fun h ↦ hrow i j (f i) h (hf i), by rintro rfl; exact hf i⟩
  have hzero (i j : ι) (hj : j ≠ f i) : G i j = 0 := not_not.mp (mt (hf_iff i j).mp hj)
  -- A column missed by `f` would vanish, which is impossible for an invertible matrix.
  have hsurj : Function.Surjective f := by
    intro l
    by_contra h
    push Not at h
    simpa [Matrix.mul_apply, fun r ↦ hzero r l (Ne.symm (h r))] using congr_fun₂ hGinvG l l
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let e : Equiv.Perm ι := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he (i : ι) : e i = f i := Equiv.ofBijective_apply _ _ i
  -- The sole nonzero entry of each row has its inverse in the inverse matrix.
  have hunit (i : ι) : G i (f i) * Ginv (f i) i = 1 := by
    simpa [Matrix.mul_apply, Fintype.sum_eq_single (f i) fun j hj ↦
      mul_eq_zero_of_left (hzero i j hj) (Ginv j i)] using congr_fun₂ hGGinv i i
  have hunit' (i : ι) : Ginv (f i) i * G i (f i) = 1 := by
    simpa [Matrix.mul_apply, Fintype.sum_eq_single i fun r hr ↦
      mul_eq_zero_of_right (Ginv (f i) r) (hzero r (f i) fun h ↦ hr (hinj h).symm)]
      using congr_fun₂ hGinvG (f i) (f i)
  refine ⟨fun i ↦ ⟨G i (f i), Ginv (f i) i, hunit i, hunit' i⟩, e.symm, ?_⟩
  apply Units.ext
  ext i j
  simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, permutationGL_coe,
      Matrix.diagonal_mul]
  by_cases hj : j = f i
  · subst j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, he, G]
  · simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, he, Ne.symm hj, G] using hzero i j hj

end Monomial

section IsCancelMulZero

variable [CommSemiring k] [IsCancelMulZero k]

/-- If conjugation by `g` sends the diagonal matrix `t` to a diagonal matrix, then `t` takes the
same value at any two columns in which a row of `g` is nonzero. -/
private theorem apply_eq_apply_of_conj_mem_diagonalTorus {g : GL (Fin n) k} {t : Fin n → kˣ}
    (ht : g * GeneralLinearGroup.diagonal t * g⁻¹ ∈ diagonalTorus k n) {i j l : Fin n}
    (hj : (g : Matrix (Fin n) (Fin n) k) i j ≠ 0) (hl : (g : Matrix (Fin n) (Fin n) k) i l ≠ 0) :
    t j = t l := by
  -- Writing `g t g⁻¹ = s`, the entries of `g t = s g` read `g_{im} t_m = s_i g_{im}`.
  obtain ⟨s, hs⟩ := mem_diagonalTorus_iff_exists_diagGL.mp ht
  have heq : g * GeneralLinearGroup.diagonal t = GeneralLinearGroup.diagonal s * g := by
    rw [hs]
    group
  have hentry (m : Fin n) :
      (g : Matrix (Fin n) (Fin n) k) i m * t m = s i * (g : Matrix (Fin n) (Fin n) k) i m := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using
      congrArg (fun x : GL (Fin n) k ↦ (x : Matrix (Fin n) (Fin n) k) i m) heq
  have hj' : (t j : k) = s i := mul_left_cancel₀ hj (by rw [hentry j, mul_comm])
  have hl' : (t l : k) = s i := mul_left_cancel₀ hl (by rw [hentry l, mul_comm])
  exact Units.ext (hj'.trans hl'.symm)

/-- An invertible matrix is monomial, a diagonal matrix followed by a permutation matrix, as soon
as conjugation by it keeps enough diagonal matrices diagonal to tell every two coordinates
apart. -/
theorem exists_eq_diagGL_mul_permutationGL_of_forall_ne {g : GL (Fin n) k}
    (hsep : ∀ i j, i ≠ j → ∃ t : Fin n → kˣ,
      g * GeneralLinearGroup.diagonal t * g⁻¹ ∈ diagonalTorus k n ∧ t i ≠ t j) :
    ∃ d : Fin n → kˣ, ∃ σ : Equiv.Perm (Fin n),
      g = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ := by
  refine exists_eq_diagGL_mul_permutationGL_of_forall_eq_of_ne_zero_of_ne_zero fun i j l hj hl ↦ ?_
  by_contra hjl
  obtain ⟨t, ht, htjl⟩ := hsep j l hjl
  exact htjl (apply_eq_apply_of_conj_mem_diagonalTorus ht hj hl)

variable [Nontrivial kˣ]

/-- An invertible matrix normalizes the diagonal torus exactly when it is a diagonal matrix
followed by a permutation matrix. -/
theorem mem_normalizer_diagonalTorus_iff_exists {g : GL (Fin n) k} :
    g ∈ Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)) ↔
      ∃ d : Fin n → kˣ, ∃ σ : Equiv.Perm (Fin n),
        g = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ := by
  classical
  constructor
  · intro hg
    refine exists_eq_diagGL_mul_permutationGL_of_forall_ne fun i j hij ↦ ?_
    obtain ⟨u, hu⟩ : ∃ u : kˣ, u ≠ 1 := exists_ne 1
    refine ⟨Pi.mulSingle i u, (Subgroup.mem_normalizer_iff.mp hg _).mp
      (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩), ?_⟩
    simpa [Pi.mulSingle_eq_of_ne hij.symm] using hu
  · rintro ⟨d, σ, rfl⟩
    exact (Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))).mul_mem
      (Subgroup.le_normalizer (by
        exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
      (permutationGL_mem_normalizer σ)

/-- The diagonal factor in the chosen monomial factorization of a normalizer element. -/
private noncomputable def diagonalNormalizerDiag
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) : Fin n → kˣ :=
  Classical.choose (mem_normalizer_diagonalTorus_iff_exists.mp g.property)

/-- The permutation factor in the chosen monomial factorization of a normalizer element. -/
private noncomputable def diagonalNormalizerPermFun
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) :
    Equiv.Perm (Fin n) :=
  Classical.choose (Classical.choose_spec
    (mem_normalizer_diagonalTorus_iff_exists.mp g.property))

private theorem diagonalNormalizer_factor
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) :
    (g : GL (Fin n) k) = GeneralLinearGroup.diagonal (diagonalNormalizerDiag g) *
      permutationGL (k := k) (diagonalNormalizerPermFun g) :=
  Classical.choose_spec (Classical.choose_spec
    (mem_normalizer_diagonalTorus_iff_exists.mp g.property))

/-- Any monomial factorization of a normalizer element has the chosen permutation factor. -/
private theorem diagonalNormalizerPermFun_eq_of_eq
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)))
    {d : Fin n → kˣ} {σ : Equiv.Perm (Fin n)}
    (h : (g : GL (Fin n) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    diagonalNormalizerPermFun g = σ :=
  let _ : Nontrivial k := Units.val_injective.nontrivial
  (diagGL_mul_permutationGL_inj.1 ((diagonalNormalizer_factor g).symm.trans h)).2

private theorem diagonalNormalizerPermFun_one :
    diagonalNormalizerPermFun
      (1 : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) = 1 := by
  have hone : (1 : GL (Fin n) k) =
      GeneralLinearGroup.diagonal (fun _ ↦ (1 : kˣ)) * permutationGL (k := k) 1 := by
    -- Present both factors as images of the identity under their defining homomorphisms.
    change 1 = GeneralLinearGroup.diagonal (1 : Fin n → kˣ) * permutationGL (k := k) 1
    rw [map_one, map_one, mul_one]
  exact diagonalNormalizerPermFun_eq_of_eq 1 hone

private theorem diagonalNormalizerPermFun_mul
    (g h : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) :
    diagonalNormalizerPermFun (g * h) =
      diagonalNormalizerPermFun g * diagonalNormalizerPermFun h := by
  let σ := diagonalNormalizerPermFun g
  let τ := diagonalNormalizerPermFun h
  let d := diagonalNormalizerDiag g
  let e := diagonalNormalizerDiag h
  have hfactor : ((g * h :
      Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) : GL (Fin n) k) =
      GeneralLinearGroup.diagonal (fun i ↦ d i * e (σ⁻¹ i)) * permutationGL (k := k) (σ * τ) := by
    -- Forget the normalizer subtype so the two chosen monomial factorizations can be substituted.
    change (g : GL (Fin n) k) * (h : GL (Fin n) k) = _
    rw [diagonalNormalizer_factor g, diagonalNormalizer_factor h]
    -- Name the four factors before moving the middle diagonal past the permutation matrix.
    change (GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) *
      (GeneralLinearGroup.diagonal e * permutationGL (k := k) τ) = _
    rw [mul_assoc, ← mul_assoc (permutationGL (k := k) σ), permutationGL_mul_diagGL σ e]
    have hdiag : GeneralLinearGroup.diagonal (fun i ↦ d i * e (σ⁻¹ i)) =
        GeneralLinearGroup.diagonal d * GeneralLinearGroup.diagonal (fun i ↦ e (σ⁻¹ i)) := by
      rw [← map_mul]
      rfl
    rw [hdiag, map_mul (permutationGL (k := k)) σ τ]
    group
  exact diagonalNormalizerPermFun_eq_of_eq (g * h) hfactor

/-- The permutation of coordinate lines induced by a matrix normalizing the diagonal torus. -/
noncomputable def diagonalNormalizerPerm :
    Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)) →*
      Equiv.Perm (Fin n) where
  toFun := diagonalNormalizerPermFun
  map_one' := diagonalNormalizerPermFun_one
  map_mul' := diagonalNormalizerPermFun_mul

/-- A monomial factorization of a diagonal-normalizer element has the coordinate permutation
selected by `diagonalNormalizerPerm`. -/
theorem diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)))
    (d : Fin n → kˣ) (σ : Equiv.Perm (Fin n))
    (h : (g : GL (Fin n) k) = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ) :
    diagonalNormalizerPerm (k := k) (n := n) g = σ :=
  diagonalNormalizerPermFun_eq_of_eq g h

/-- The coordinate permutation induced by a permutation matrix is the original permutation. -/
@[simp]
theorem diagonalNormalizerPerm_permutationGL (σ : Equiv.Perm (Fin n)) :
    diagonalNormalizerPerm (k := k) (n := n)
        ⟨permutationGL (k := k) σ, permutationGL_mem_normalizer σ⟩ = σ := by
  have hone : permutationGL (k := k) σ =
      GeneralLinearGroup.diagonal (fun _ ↦ (1 : kˣ)) * permutationGL (k := k) σ := by
    -- Present the trivial diagonal factor as the image of the identity.
    change permutationGL (k := k) σ =
      GeneralLinearGroup.diagonal (1 : Fin n → kˣ) * permutationGL (k := k) σ
    rw [map_one, one_mul]
  exact diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL _ _ σ hone

/-- Conjugation by a diagonal-normalizer element relabels the diagonal entries by its coordinate
permutation: the entry at `i` becomes the original entry at the inverse image of `i`. -/
@[simp]
theorem diagonalNormalizer_mul_diagGL_mul_inv
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k)))
    (t : Fin n → kˣ) :
    (g : GL (Fin n) k) * GeneralLinearGroup.diagonal t * (g : GL (Fin n) k)⁻¹ =
      GeneralLinearGroup.diagonal (fun i ↦ t ((diagonalNormalizerPerm (k := k) (n := n)
          g).symm i)) := by
  obtain ⟨d, σ, hg⟩ := mem_normalizer_diagonalTorus_iff_exists.mp g.property
  have hσ := diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL g d σ hg
  rw [hσ, hg, diagGL_mul_permutationGL_mul_diagGL_mul_inv]
  rfl

/-- Every coordinate permutation is induced by a permutation matrix in the normalizer. -/
theorem diagonalNormalizerPerm_surjective :
    Function.Surjective (diagonalNormalizerPerm (k := k) (n := n)) := by
  intro σ
  exact ⟨⟨permutationGL (k := k) σ, permutationGL_mem_normalizer σ⟩,
    diagonalNormalizerPerm_permutationGL σ⟩

/-- The coordinate permutation induced by a normalizer element is trivial exactly for elements
of the diagonal torus. -/
@[simp]
theorem diagonalNormalizerPerm_eq_one_iff
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) :
    diagonalNormalizerPerm (k := k) (n := n) g = 1 ↔
      (g : GL (Fin n) k) ∈ diagonalTorus k n := by
  constructor
  · intro hg
    have hfactor := diagonalNormalizer_factor g
    -- Unfold only the homomorphism's value, keeping the chosen factorization opaque.
    change diagonalNormalizerPermFun g = 1 at hg
    rw [hg, map_one, mul_one] at hfactor
    exact mem_diagonalTorus_iff_exists_diagGL.mpr
      ⟨diagonalNormalizerDiag g, hfactor.symm⟩
  · intro hg
    obtain ⟨d, hd⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hg
    have hone : (g : GL (Fin n) k) =
        GeneralLinearGroup.diagonal d * permutationGL (k := k) 1 := by
      rw [map_one, mul_one, hd]
    exact diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL g d 1 hone

/-- The normalizer of the diagonal torus modulo the torus is canonically the symmetric group. -/
noncomputable def diagonalNormalizerQuotientMulEquivPerm :
    Subgroup.normalizerQuotient (diagonalTorus k n) ≃* Equiv.Perm (Fin n) := by
  let φ := diagonalNormalizerPerm (k := k) (n := n)
  have hkill : ∀ g : Subgroup.normalizer
      (diagonalTorus k n : Set (GL (Fin n) k)),
      (g : GL (Fin n) k) ∈ diagonalTorus k n → φ g = 1 := by
    intro g hg
    exact (diagonalNormalizerPerm_eq_one_iff g).mpr hg
  let φbar := Subgroup.normalizerQuotientLift (diagonalTorus k n) φ hkill
  apply MulEquiv.ofBijective φbar
  constructor
  · exact (Subgroup.normalizerQuotientLift_injective_iff
      (diagonalTorus k n) φ hkill).mpr diagonalNormalizerPerm_eq_one_iff
  · exact (Subgroup.normalizerQuotientLift_surjective_iff
      (diagonalTorus k n) φ hkill).mpr diagonalNormalizerPerm_surjective

/-- The quotient equivalence sends the class of a normalizer element to its coordinate
permutation. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivPerm_mk
    (g : Subgroup.normalizer (diagonalTorus k n : Set (GL (Fin n) k))) :
    diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n)
        (g : Subgroup.normalizerQuotient (diagonalTorus k n)) =
      diagonalNormalizerPerm (k := k) (n := n) g :=
  by
    unfold diagonalNormalizerQuotientMulEquivPerm
    rfl

/-- The inverse quotient equivalence sends a coordinate permutation to the class of its
permutation matrix. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivPerm_symm_apply (σ : Equiv.Perm (Fin n)) :
    (diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n)).symm σ =
      Subgroup.normalizerQuotientMk (diagonalTorus k n)
        ⟨permutationGL (k := k) σ, permutationGL_mem_normalizer σ⟩ := by
  apply (diagonalNormalizerQuotientMulEquivPerm (k := k) (n := n)).injective
  simp

end IsCancelMulZero

end

/-- For `a ≠ 0` in `Fin N` and any unit `ϖ : kˣ`, the product of the two complementary
shift-diagonal matrices
`(permutationGL (Equiv.addRight (-a))⁻¹ * GeneralLinearGroup.diagonal s_{-a})` and
`(permutationGL (Equiv.addRight a)⁻¹ * GeneralLinearGroup.diagonal s_a)` equals
`GeneralLinearGroup.diagonal (fun _ ↦ ϖ⁻¹)`. -/
theorem permutationGL_addRight_neg_inv_mul_diagGL_mul_permutationGL_addRight_inv_mul_diagGL
    {k : Type*} [Semiring k] {N : ℕ} [NeZero N] (ϖ : kˣ) {a : Fin N} (ha : a ≠ 0) :
    (permutationGL (Equiv.addRight (-a))⁻¹ *
        GeneralLinearGroup.diagonal (fun i : Fin N ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1)) *
      (permutationGL (Equiv.addRight a)⁻¹ *
        GeneralLinearGroup.diagonal (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) =
      GeneralLinearGroup.diagonal (fun _ : Fin N ↦ ϖ⁻¹) := by
  let s : Fin N → kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let s' : Fin N → kˣ := fun i ↦ if (-a : Fin N) ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  have hcomm : GeneralLinearGroup.diagonal s' * permutationGL π⁻¹ =
      permutationGL π⁻¹ * GeneralLinearGroup.diagonal (s' ∘ (π⁻¹ : Equiv.Perm (Fin N))) :=
    diagGL_mul_permutationGL π⁻¹ s'
  calc (permutationGL (Equiv.addRight (-a))⁻¹ * GeneralLinearGroup.diagonal s') *
        (permutationGL π⁻¹ * GeneralLinearGroup.diagonal s)
      = (permutationGL (Equiv.addRight (-a))⁻¹ * permutationGL π⁻¹) *
          (GeneralLinearGroup.diagonal (s' ∘ (π⁻¹ : Equiv.Perm (Fin N))) *
              GeneralLinearGroup.diagonal s) := by
          rw [mul_assoc, ← mul_assoc (GeneralLinearGroup.diagonal s'), hcomm]; group
    _ = GeneralLinearGroup.diagonal (fun _ : Fin N ↦ ϖ⁻¹) := by
        have hp : (Equiv.addRight (-a))⁻¹ * π⁻¹ = 1 := by ext i; simp [π, add_assoc]
        rw [← map_mul, hp, map_one, one_mul, ← map_mul]
        congr 1; ext i
        have hneg : (-a : Fin N).val = N - a.val := by rw [Fin.val_neg]; simp [ha]
        have hπi : π.symm i = i - a := by simp [π, sub_eq_add_neg]
        by_cases hi : a ≤ i
        · have hnot : ¬ (-a : Fin N) ≤ i - a := by
            rw [Fin.le_def, Fin.coe_sub_iff_le.mpr hi, hneg]; omega
          simp [s', s, hπi, hi, hnot]
        · have hle : (-a : Fin N) ≤ i - a := by
            have : i.val < a.val := not_le.mp hi
            have h1 : (i - a).val = N - a.val + i.val := by
              rw [Fin.sub_def]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]
            rw [Fin.le_def, h1, hneg]; omega
          simp [s', s, hπi, hi, hle]

end TauCeti
