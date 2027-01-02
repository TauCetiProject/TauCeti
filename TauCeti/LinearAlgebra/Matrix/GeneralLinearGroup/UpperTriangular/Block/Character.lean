/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-!
# Determinant-product characters on block upper-triangular subgroups

For a ranking `b : m → α` of a finite index set `m` by a finite linear order `α`, a commutative
ring `R`, and a family `χ : α → Rˣ →* A` into a commutative monoid `A`, the parabolic subgroup
`TauCeti.blockTriangularGroup R b` carries the determinant-product character
`g ↦ ∏ a : α, χ a (diagBlock b a g).det` (`TauCeti.BlockTriangularGroup.detProdChar`).

Evaluating `detProdChar b χ` on upper-triangular, upper-unitriangular, diagonal, and
block-preserving permutation matrices provides the algebraic input for reducing parabolic-character
vectors to pro-`p` Iwahori-fixed vectors with a prescribed torus weight via the residue map: a
vector transforming by `detProdChar b χ` is fixed by the unipotent part, transforms by
`∏ i, χ (b i) (t i)` on the torus, and picks up block permutation signs on Levi Weyl elements.

## Main declarations

* `TauCeti.permutationGL_mem_leviSubgroup`: block-preserving permutation matrices lie in
  `leviSubgroup b R`.
* `TauCeti.permutationGL_mem_normalizer_leviSubgroup`: permutation matrices normalize
  `leviSubgroup b R` for injective `b`, the group of diagonal matrices.
* `TauCeti.BlockTriangularGroup.detProdCharOn`: the determinant-product character using only a
  specified finite set of blocks.
* `TauCeti.BlockTriangularGroup.detProdChar`: the determinant-product character on
  `blockTriangularGroup R b` attached to `χ : α → Rˣ →* A`.
* `TauCeti.BlockTriangularGroup.detProdChar_of_mem_upperTriangularGroup`: for monotone `b`,
  `detProdChar b χ` evaluates on `upperTriangularGroup m R` to
  `∏ i, χ (b i) (UpperTriangularGroup.diag ⟨g, hg⟩ i)`.
* `TauCeti.BlockTriangularGroup.detProdChar_eq_one_of_mem_upperUnitriangularGroup`: for monotone
  `b`, `detProdChar b χ` is trivial on `upperUnitriangularGroup m R`.
* `TauCeti.BlockTriangularGroup.detProdChar_diagGL`: on `GeneralLinearGroup.diagonal t`,
  `detProdChar b χ` evaluates to
  `∏ i, χ (b i) (t i)`.
* `TauCeti.BlockTriangularGroup.detProdChar_permutationGL`: on a block-preserving permutation
  matrix `permutationGL σ`, `detProdChar b χ` evaluates to the product of `χ a` at the signs of
  the restricted permutations on the fibres `{i // b i = a}`.

## References

* Adapted from grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.reindexGL_apply_eq_prod_smul_of_blockTriangular`,
  `New.mem_levelSpace_proIwahori_of_forall_apply_eq_prod_smul`,
  `New.apply_eq_prod_smul_of_valuation_lt_one`).
-/

public section

open Matrix

namespace TauCeti

variable {m α R : Type*} [Fintype m] [CommRing R]

/-- A permutation matrix whose permutation preserves every fibre of `b` lies in
`leviSubgroup b R`. -/
theorem permutationGL_mem_leviSubgroup [DecidableEq m] {b : m → α} {σ : Equiv.Perm m}
    (hσ : ∀ i, b (σ i) = b i) : permutationGL (k := R) σ ∈ leviSubgroup b R := by
  refine (mem_leviSubgroup b).mpr fun i j hij ↦ ?_
  have hne : σ.symm i ≠ j := fun h ↦ hij (by rw [← h, ← hσ (σ.symm i), Equiv.apply_symm_apply])
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, hne]

/-- If the labelling `b` is injective, so that `leviSubgroup b R` is the group of diagonal matrices,
then the permutation matrices normalize it. -/
theorem permutationGL_mem_normalizer_leviSubgroup [DecidableEq m] {b : m → α}
    (hb : Function.Injective b) (σ : Equiv.Perm m) :
    permutationGL (k := R) σ ∈ Subgroup.normalizer (leviSubgroup b R : Set (GL m R)) := by
  rw [leviSubgroup_eq_range_diagonal_of_injective hb]
  exact permutationGL_mem_normalizer_range_diagonal σ

namespace BlockTriangularGroup

section SelectedBlocks

variable [LinearOrder α] {A : Type*} [CommMonoid A]

/-- The determinant-product character that uses only the blocks with labels in `s`. -/
def detProdCharOn [DecidableEq m] (b : m → α) (s : Finset α) (χ : s → Rˣ →* A) :
    blockTriangularGroup R b →* A :=
  ∏ a : s, (χ a).comp (GeneralLinearGroup.det.comp (diagBlock b a.val))

/-- Evaluate the selected-block character as the product of the values at the block determinants. -/
@[simp] theorem detProdCharOn_apply [DecidableEq m] (b : m → α) (s : Finset α) (χ : s → Rˣ →* A)
    (g : blockTriangularGroup R b) :
    detProdCharOn b s χ g = ∏ a : s, χ a (diagBlock b a.val g).det := by
  simp only [detProdCharOn, prod_apply, MonoidHom.comp_apply]

/-- The selected-block character of the trivial characters is trivial. -/
@[simp] theorem detProdCharOn_one [DecidableEq m] (b : m → α) (s : Finset α) :
    detProdCharOn (R := R) (A := A) b s (fun _ ↦ 1) = 1 := by
  ext; simp

end SelectedBlocks

variable [Fintype α] [LinearOrder α] {A : Type*} [CommMonoid A]

/-- The determinant-product character on `blockTriangularGroup R b` attached to `χ : α → Rˣ →* A`,
sending `g` to `∏ a, χ a (diagBlock b a g).det`. -/
def detProdChar [DecidableEq m] (b : m → α) (χ : α → Rˣ →* A) :
    blockTriangularGroup R b →* A :=
  detProdCharOn b Finset.univ fun a ↦ χ a.val

/-- Evaluate the determinant-product character as a product over all block labels. -/
theorem detProdChar_apply [DecidableEq m] (b : m → α) (χ : α → Rˣ →* A)
    (g : blockTriangularGroup R b) :
    detProdChar b χ g = ∏ a : α, χ a (diagBlock b a g).det := by
  rw [detProdChar, detProdCharOn_apply]
  exact Finset.prod_coe_sort Finset.univ (fun a ↦ χ a (diagBlock b a g).det)

/-- For monotone `b`, `detProdChar b χ` restricts on `upperTriangularGroup m R` to the product of
`χ (b i)` at the diagonal unit entries `UpperTriangularGroup.diag ⟨g, hg⟩ i`. -/
theorem detProdChar_of_mem_upperTriangularGroup [LinearOrder m] {b : m → α} (hb : Monotone b)
    (χ : α → Rˣ →* A) {g : GL m R} (hg : g ∈ upperTriangularGroup m R) :
    detProdChar b χ ⟨g, upperTriangularGroup_le_blockTriangularGroup hb hg⟩ =
      ∏ i : m, χ (b i) (UpperTriangularGroup.diag ⟨g, hg⟩ i) := by
  rw [detProdChar_apply, ← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hdet : (diagBlock b a ⟨g, upperTriangularGroup_le_blockTriangularGroup hb hg⟩).det =
      ∏ i : {i // b i = a}, UpperTriangularGroup.diag ⟨g, hg⟩ i.val :=
    det_diagBlock_inclusion hb a ⟨g, hg⟩
  rw [hdet, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]

/-- For monotone `b`, `detProdChar b χ` is trivial on `upperUnitriangularGroup m R`. -/
theorem detProdChar_eq_one_of_mem_upperUnitriangularGroup [LinearOrder m] {b : m → α}
    (hb : Monotone b) (χ : α → Rˣ →* A) {g : GL m R} (hg : g ∈ upperUnitriangularGroup m R) :
    detProdChar b χ ⟨g, upperTriangularGroup_le_blockTriangularGroup hb
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg)⟩ = 1 := by
  rw [detProdChar_of_mem_upperTriangularGroup hb χ
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg)]
  have hdiag : UpperTriangularGroup.diag
      ⟨g, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg⟩ = 1 :=
    UpperTriangularGroup.diag_eq_one_iff.mpr hg
  simp [hdiag]

/-- On `GeneralLinearGroup.diagonal t`, `detProdChar b χ` evaluates to `∏ i, χ (b i) (t i)`. -/
@[simp]
theorem detProdChar_diagGL [DecidableEq m] (b : m → α) (χ : α → Rˣ →* A) (t : m → Rˣ) :
    detProdChar b χ ⟨GeneralLinearGroup.diagonal t, leviSubgroup_le_blockTriangularGroup
        (diagGL_mem_leviSubgroup b t)⟩ =
      ∏ i : m, χ (b i) (t i) := by
  rw [detProdChar_apply, ← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hblock : ((GeneralLinearGroup.diagonal t : GL m R) : Matrix m m R).toSquareBlock b a =
      Matrix.diagonal fun i : {i // b i = a} ↦ (t i.val : R) := by
    ext i j; simp [Matrix.diagonal_apply, Subtype.ext_iff]
  have hdet : (diagBlock b a ⟨GeneralLinearGroup.diagonal t,
      leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b t)⟩).det =
      ∏ i : {i // b i = a}, t i.val := by
    ext
    rw [GeneralLinearGroup.val_det_apply, coe_diagBlock, hblock, Matrix.det_diagonal]
    simp
  rw [hdet, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]

/-- On a block-preserving permutation matrix `permutationGL σ`, `detProdChar b χ` evaluates to the
product of `χ a` at the signs of the restricted permutations on the fibres `{i // b i = a}`. -/
@[simp]
theorem detProdChar_permutationGL [DecidableEq m] {b : m → α} (χ : α → Rˣ →* A) {σ : Equiv.Perm m}
    (hσ : ∀ i, b (σ i) = b i) :
    detProdChar b χ
      ⟨permutationGL σ, leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)⟩ =
      ∏ a : α, χ a (Units.map (Int.castRingHom R).toMonoidHom
        (σ.subtypePerm (p := fun i ↦ b i = a) fun i ↦ by rw [hσ i]).sign) := by
  rw [detProdChar_apply]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  let τ : Equiv.Perm {i // b i = a} := σ.subtypePerm fun i ↦ by rw [hσ i]
  have hblock : ((permutationGL (k := R) σ : GL m R) : Matrix m m R).toSquareBlock b a =
      τ⁻¹.permMatrix R := by
    ext i j
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τ, Subtype.ext_iff]
  have hdet : (diagBlock b a ⟨permutationGL σ,
      leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)⟩).det =
      Units.map (Int.castRingHom R).toMonoidHom τ.sign := by
    ext
    rw [GeneralLinearGroup.val_det_apply, coe_diagBlock, hblock, Matrix.det_permutation,
      map_inv, Int.units_inv_eq_self]
    simp
  rw [hdet]

end BlockTriangularGroup

end TauCeti
