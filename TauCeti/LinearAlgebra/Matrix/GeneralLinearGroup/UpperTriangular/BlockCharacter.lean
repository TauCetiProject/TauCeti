/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant-product characters on block upper-triangular subgroups

For a ranking `b : m → α` of a finite index set `m` by a finite linear order `α`, a commutative
ring `R`, and a family `χ : α → R →* A` into a commutative monoid `A`, the parabolic subgroup
`TauCeti.blockTriangularGroup R b` carries the determinant-product character
`g ↦ ∏ a : α, χ a (diagBlock b a g).val.det` (`TauCeti.BlockTriangularGroup.detProdChar`).

We prove the containments of upper-triangular (for monotone `b`), Levi, diagonal, and
block-preserving permutation matrices in `blockTriangularGroup R b`, and evaluate
`detProdChar b χ` on each of them and on congruence subgroups modulo `RingHom.ker f`.

## Main declarations

* `TauCeti.upperTriangularGroup_le_blockTriangularGroup`,
  `TauCeti.leviSubgroup_le_blockTriangularGroup`, `TauCeti.diagGL_mem_leviSubgroup`,
  `TauCeti.permutationGL_mem_leviSubgroup`.
* `TauCeti.BlockTriangularGroup.detProdChar`,
  `TauCeti.BlockTriangularGroup.detProdChar_of_mem_upperTriangularGroup`,
  `TauCeti.BlockTriangularGroup.detProdChar_eq_one_of_mem_upperUnitriangularGroup`,
  `TauCeti.BlockTriangularGroup.detProdChar_diagGL`,
  `TauCeti.BlockTriangularGroup.detProdChar_permutationGL`,
  `TauCeti.BlockTriangularGroup.detProdChar_map_of_mem_upperTriangularCongruenceSubgroup`,
  `TauCeti.BlockTriangularGroup.detProdChar_map_eq_one_of_mem_upperUnitriangularCongruenceSubgroup`.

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

/-- For monotone `b : m → α`, every upper-triangular matrix in `GL m R` is block upper triangular
for `b`. -/
theorem upperTriangularGroup_le_blockTriangularGroup [LinearOrder m] [LinearOrder α] {b : m → α}
    (hb : Monotone b) : upperTriangularGroup m R ≤ blockTriangularGroup R b :=
  fun _ hg ↦ mem_blockTriangularGroup_iff.mpr fun _ _ hji ↦
    UpperTriangularGroup.mem_iff.mp hg (hb.reflect_lt hji)

/-- The Levi subgroup `leviSubgroup b R` is contained in `blockTriangularGroup R b`. -/
theorem leviSubgroup_le_blockTriangularGroup [DecidableEq m] [LinearOrder α] {b : m → α} :
    leviSubgroup b R ≤ blockTriangularGroup R b :=
  fun _ hg ↦ mem_blockTriangularGroup_iff.mpr fun _ _ hji ↦ (mem_leviSubgroup b).mp hg _ _ hji.ne'

/-- Every invertible diagonal matrix lies in `leviSubgroup b R`. -/
theorem diagGL_mem_leviSubgroup [DecidableEq m] (b : m → α) (t : m → Rˣ) :
    diagGL t ∈ leviSubgroup b R :=
  (mem_leviSubgroup b).mpr fun _ _ hij ↦ by simp [ne_of_apply_ne b hij]

/-- A permutation matrix whose permutation preserves every fibre of `b` lies in
`leviSubgroup b R`. -/
theorem permutationGL_mem_leviSubgroup [DecidableEq m] {b : m → α} {σ : Equiv.Perm m}
    (hσ : ∀ i, b (σ i) = b i) : permutationGL (k := R) σ ∈ leviSubgroup b R := by
  refine (mem_leviSubgroup b).mpr fun i j hij ↦ ?_
  have hne : σ.symm i ≠ j := fun h ↦ hij (by rw [← h, ← hσ (σ.symm i), Equiv.apply_symm_apply])
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.Perm.inv_def, hne]

namespace BlockTriangularGroup

variable [Fintype α] [LinearOrder α] {A : Type*} [CommMonoid A]

/-- The determinant-product character on `blockTriangularGroup R b` attached to `χ : α → R →* A`,
sending `g` to `∏ a, χ a (diagBlock b a g).val.det`. -/
def detProdChar [DecidableEq m] (b : m → α) (χ : α → R →* A) :
    blockTriangularGroup R b →* A where
  toFun g := ∏ a : α, χ a (diagBlock b a g).val.det
  map_one' := by simp
  map_mul' g h := by simp [map_mul, Matrix.det_mul, Finset.prod_mul_distrib]

/-- Unfolding lemma for `detProdChar`. -/
@[simp]
theorem detProdChar_apply [DecidableEq m] (b : m → α) (χ : α → R →* A)
    (g : blockTriangularGroup R b) :
    detProdChar b χ g = ∏ a : α, χ a (diagBlock b a g).val.det := by
  simp [detProdChar]

/-- For monotone `b`, `detProdChar b χ` restricts on `upperTriangularGroup m R` to the product of
`χ (b i)` at the diagonal entries `g i i`. -/
theorem detProdChar_of_mem_upperTriangularGroup [LinearOrder m] {b : m → α} (hb : Monotone b)
    (χ : α → R →* A) {g : GL m R} (hg : g ∈ upperTriangularGroup m R) :
    detProdChar b χ ⟨g, upperTriangularGroup_le_blockTriangularGroup hb hg⟩ =
      ∏ i : m, χ (b i) (g.val i i) := by
  rw [detProdChar_apply, ← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have htri : (g.val.toSquareBlock b a).IsUpperTriangular :=
    (UpperTriangularGroup.mem_iff.mp hg).submatrix
  rw [coe_diagBlock, Matrix.det_of_isUpperTriangular htri, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]; simp [Matrix.toSquareBlock_def]

/-- For monotone `b`, `detProdChar b χ` is trivial on `upperUnitriangularGroup m R`. -/
theorem detProdChar_eq_one_of_mem_upperUnitriangularGroup [LinearOrder m] {b : m → α}
    (hb : Monotone b) (χ : α → R →* A) {g : GL m R} (hg : g ∈ upperUnitriangularGroup m R) :
    detProdChar b χ ⟨g, upperTriangularGroup_le_blockTriangularGroup hb
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg)⟩ = 1 := by
  rw [detProdChar_of_mem_upperTriangularGroup hb χ
    (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hg)]
  exact Finset.prod_eq_one fun i _ ↦ by rw [UpperUnitriangularGroup.apply_diag ⟨g, hg⟩ i, map_one]

/-- On `diagGL t`, `detProdChar b χ` evaluates to `∏ i, χ (b i) (t i)`. -/
theorem detProdChar_diagGL [DecidableEq m] (b : m → α) (χ : α → R →* A) (t : m → Rˣ) :
    detProdChar b χ ⟨diagGL t, leviSubgroup_le_blockTriangularGroup (diagGL_mem_leviSubgroup b t)⟩ =
      ∏ i : m, χ (b i) (t i : R) := by
  rw [detProdChar_apply, ← Fintype.prod_fiberwise b]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hblock : ((diagGL t : GL m R) : Matrix m m R).toSquareBlock b a =
      Matrix.diagonal fun i : {i // b i = a} ↦ (t i.val : R) := by
    ext i j; simp [Matrix.toSquareBlock_def, Matrix.diagonal_apply, Subtype.ext_iff]
  rw [coe_diagBlock, hblock, Matrix.det_diagonal, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [i.property]

/-- On a block-preserving permutation matrix `permutationGL σ`, `detProdChar b χ` evaluates to the
product of `χ a` at the signs of the restricted permutations on the fibres `{i // b i = a}`. -/
theorem detProdChar_permutationGL [DecidableEq m] {b : m → α} (χ : α → R →* A) {σ : Equiv.Perm m}
    (hσ : ∀ i, b (σ i) = b i) :
    detProdChar b χ
      ⟨permutationGL σ, leviSubgroup_le_blockTriangularGroup (permutationGL_mem_leviSubgroup hσ)⟩ =
      ∏ a : α, χ a (((σ.subtypePerm (p := fun i ↦ b i = a)
        fun i ↦ by rw [hσ i]).sign : ℤ) : R) := by
  rw [detProdChar_apply]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  let τ : Equiv.Perm {i // b i = a} := σ.subtypePerm fun i ↦ by rw [hσ i]
  have hblock : ((permutationGL (k := R) σ : GL m R) : Matrix m m R).toSquareBlock b a =
      τ⁻¹.permMatrix R := by
    ext i j
    simp [Matrix.toSquareBlock_def, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, τ,
      Subtype.ext_iff]
  rw [coe_diagBlock, hblock, Matrix.det_permutation, map_inv, Int.units_inv_eq_self]

/-- Pulling back `detProdChar b χ` along `f : R →+* S` evaluates on the upper-triangular congruence
subgroup modulo `RingHom.ker f` to `∏ i, χ (b i) (f (g i i))`. -/
theorem detProdChar_map_of_mem_upperTriangularCongruenceSubgroup [LinearOrder m] {S : Type*}
    [CommRing S] (f : R →+* S) {b : m → α} (hb : Monotone b) (χ : α → S →* A) {g : GL m R}
    (hg : g ∈ upperTriangularCongruenceSubgroup m (RingHom.ker f)) :
    detProdChar b χ ⟨GeneralLinearGroup.map f g, upperTriangularGroup_le_blockTriangularGroup hb
      ((comap_generalLinearGroupMap_upperTriangularGroup f).symm.le hg)⟩ =
      ∏ i : m, χ (b i) (f (g.val i i)) := by
  simpa [GeneralLinearGroup.map_apply] using detProdChar_of_mem_upperTriangularGroup hb χ
    ((comap_generalLinearGroupMap_upperTriangularGroup f).symm.le hg)

/-- Pulling back `detProdChar b χ` along `f : R →+* S` is trivial on the upper-unitriangular
congruence subgroup modulo `RingHom.ker f`. -/
theorem detProdChar_map_eq_one_of_mem_upperUnitriangularCongruenceSubgroup [LinearOrder m]
    {S : Type*} [CommRing S] (f : R →+* S) {b : m → α} (hb : Monotone b) (χ : α → S →* A)
    {g : GL m R} (hg : g ∈ upperUnitriangularCongruenceSubgroup m (RingHom.ker f)) :
    detProdChar b χ ⟨GeneralLinearGroup.map f g, upperTriangularGroup_le_blockTriangularGroup hb
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
        ((comap_generalLinearGroupMap_upperUnitriangularGroup f).symm.le hg))⟩ = 1 :=
  detProdChar_eq_one_of_mem_upperUnitriangularGroup hb χ
    ((comap_generalLinearGroupMap_upperUnitriangularGroup f).symm.le hg)

end BlockTriangularGroup

end TauCeti
