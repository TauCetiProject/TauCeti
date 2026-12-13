/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Block diagonal matrices for a predicate and its complement

Let `p` be a decidable predicate on `ι`. It partitions `ι` into the indices where `p` holds and
the others. This file builds the block diagonal matrix for this partition from its two blocks,
`TauCeti.blockDiagonalCompl p a b`, with `a` indexed by `{i // p i}` and `b` by `{i // ¬p i}`,
and records how the construction interacts with products, adjoints, determinants, unitarity and
triangularity for an order. For a sign vector `ε : ι → ℤˣ` and `p := (ε · = 1)`, these are the
matrices of `ℂ` commuting with `diag ε`, the setting of the indefinite unitary group `U(ε)`.

## Main definitions and results

* `TauCeti.blockDiagonalCompl p a b`: the block diagonal matrix with blocks `a` and `b`.
* `TauCeti.blockDiagonalCompl_toBlock`: a matrix whose entries vanish at indices `i, j` with
  `¬(p i ↔ p j)` is `blockDiagonalCompl p a b` for its two diagonal blocks, and
  `TauCeti.blockDiagonalCompl_inj` says that the blocks are determined.
* `TauCeti.blockDiagonalCompl_mul`, `TauCeti.blockDiagonalCompl_one`,
  `TauCeti.conjTranspose_blockDiagonalCompl`, `TauCeti.det_blockDiagonalCompl`,
  `TauCeti.blockDiagonalCompl_mem_unitary_iff`: the algebraic operations and unitarity act block
  by block.
* `TauCeti.blockTriangular_blockDiagonalCompl_iff`: `blockDiagonalCompl p a b` is triangular for
  an order `o` exactly when both blocks are triangular for the restrictions of `o`.
* `TauCeti.blockDiagonalComplGL p`: the injective block diagonal homomorphism
  `GL_p × GL_q → GL ι`; `TauCeti.mem_range_blockDiagonalComplGL_iff` says that its range consists
  of the invertible matrices whose entries vanish at indices `i, j` with `¬(p i ↔ p j)`.

## Provenance

Adapted from `New.signBlocks` and its lemmas (`New.signBlocks_mul`, `New.det_signBlocks`,
`New.conjTranspose_signBlocks`, `New.signBlocks_apply`, `New.isBorelMatrix_signBlocks`) in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the blocks are the sign blocks of a
sign vector and the entries are complex; here the blocks are those of any decidable predicate, the
statements hold over any ring, and triangularity is an `iff` for `Matrix.BlockTriangular` rather
than an implication for invertible triangular matrices.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} {p : ι → Prop} [DecidablePred p] {R : Type*}

section Matrix

variable (p) in
/-- The block diagonal matrix for the partition of the indices by `p`, with the block `a` on the
indices where `p` holds and the block `b` on the others: `fromBlocks a 0 0 b`, reindexed along
`{i // p i} ⊕ {i // ¬p i} ≃ ι`. -/
def blockDiagonalCompl [Zero R] (a : Matrix {i // p i} {i // p i} R)
    (b : Matrix {i // ¬p i} {i // ¬p i} R) : Matrix ι ι R :=
  reindex (Equiv.sumCompl p) (Equiv.sumCompl p) (fromBlocks a 0 0 b)

variable {a a' : Matrix {i // p i} {i // p i} R} {b b' : Matrix {i // ¬p i} {i // ¬p i} R}

/-- The defining formula of `TauCeti.blockDiagonalCompl`. -/
theorem blockDiagonalCompl_def [Zero R] :
    blockDiagonalCompl p a b = reindex (Equiv.sumCompl p) (Equiv.sumCompl p) (fromBlocks a 0 0 b) :=
  (rfl)

/-- The entries of `blockDiagonalCompl p a b`: those of `a` or `b` at two indices on the same side
of `p`, and `0` at indices on different sides. -/
theorem blockDiagonalCompl_apply [Zero R] (i j : ι) :
    blockDiagonalCompl p a b i j =
      if hi : p i then if hj : p j then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if hj : p j then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases hi : p i <;> by_cases hj : p j <;>
    simp [blockDiagonalCompl_def, hi, hj, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg]

@[simp]
theorem blockDiagonalCompl_apply_pos_pos [Zero R] (i j : {i // p i}) :
    blockDiagonalCompl p a b i j = a i j := by
  simp [blockDiagonalCompl_apply, i.property, j.property]

@[simp]
theorem blockDiagonalCompl_apply_neg_neg [Zero R] (i j : {i // ¬p i}) :
    blockDiagonalCompl p a b i j = b i j := by
  simp [blockDiagonalCompl_apply, i.property, j.property]

@[simp]
theorem blockDiagonalCompl_apply_pos_neg [Zero R] (i : {i // p i}) (j : {i // ¬p i}) :
    blockDiagonalCompl p a b i j = 0 := by
  simp [blockDiagonalCompl_apply, i.property, j.property]

@[simp]
theorem blockDiagonalCompl_apply_neg_pos [Zero R] (i : {i // ¬p i}) (j : {i // p i}) :
    blockDiagonalCompl p a b i j = 0 := by
  simp [blockDiagonalCompl_apply, i.property, j.property]

/-- The entries of `blockDiagonalCompl p a b` vanish at indices on different sides of `p`. -/
@[simp]
theorem blockDiagonalCompl_apply_of_not_iff [Zero R] {i j : ι} (h : ¬(p i ↔ p j)) :
    blockDiagonalCompl p a b i j = 0 := by
  rw [blockDiagonalCompl_apply]
  by_cases hi : p i <;> by_cases hj : p j <;> simp_all

/-- The diagonal block of `blockDiagonalCompl p a b` on the indices where `p` holds is `a`. -/
@[simp]
theorem toBlock_blockDiagonalCompl_pos [Zero R] :
    (blockDiagonalCompl p a b).toBlock p p = a := by
  ext i j
  simp

/-- The diagonal block of `blockDiagonalCompl p a b` on the indices where `p` fails is `b`. -/
@[simp]
theorem toBlock_blockDiagonalCompl_neg [Zero R] :
    (blockDiagonalCompl p a b).toBlock (¬p ·) (¬p ·) = b := by
  ext i j
  simp

/-- A block diagonal matrix determines its two blocks. -/
@[simp]
theorem blockDiagonalCompl_inj [Zero R] :
    blockDiagonalCompl p a b = blockDiagonalCompl p a' b' ↔ a = a' ∧ b = b' := by
  rw [blockDiagonalCompl_def, blockDiagonalCompl_def, (reindex _ _).injective.eq_iff,
    fromBlocks_inj]
  simp

/-- A matrix whose entries vanish at indices on different sides of `p` is the block diagonal
matrix of its two diagonal blocks. -/
theorem blockDiagonalCompl_toBlock [Zero R] {x : Matrix ι ι R}
    (hx : ∀ i j, ¬(p i ↔ p j) → x i j = 0) :
    blockDiagonalCompl p (x.toBlock p p) (x.toBlock (¬p ·) (¬p ·)) = x := by
  ext i j
  rw [blockDiagonalCompl_apply]
  split_ifs with hi hj hj
  · rfl
  · exact (hx i j fun h ↦ hj (h.1 hi)).symm
  · exact (hx i j fun h ↦ hi (h.2 hj)).symm
  · rfl

@[simp]
theorem blockDiagonalCompl_zero [Zero R] : blockDiagonalCompl p (0 : Matrix _ _ R) 0 = 0 := by
  simp [blockDiagonalCompl_def]

@[simp]
theorem blockDiagonalCompl_one [DecidableEq ι] [Zero R] [One R] :
    blockDiagonalCompl p (1 : Matrix _ _ R) 1 = 1 := by
  simp [blockDiagonalCompl_def]

/-- Block diagonal matrices multiply block by block. -/
theorem blockDiagonalCompl_mul [Fintype ι] [NonUnitalNonAssocSemiring R] :
    blockDiagonalCompl p a b * blockDiagonalCompl p a' b' =
      blockDiagonalCompl p (a * a') (b * b') := by
  simp [blockDiagonalCompl_def, fromBlocks_multiply]

/-- The conjugate transpose of a block diagonal matrix is taken block by block. -/
@[simp]
theorem conjTranspose_blockDiagonalCompl [AddMonoid R] [StarAddMonoid R] :
    (blockDiagonalCompl p a b)ᴴ = blockDiagonalCompl p aᴴ bᴴ := by
  simp [blockDiagonalCompl_def, fromBlocks_conjTranspose]

/-- The determinant of a block diagonal matrix is the product of the determinants of its
blocks. -/
@[simp]
theorem det_blockDiagonalCompl [Fintype ι] [DecidableEq ι] [CommRing R] :
    (blockDiagonalCompl p a b).det = a.det * b.det := by
  simp [blockDiagonalCompl_def, det_fromBlocks_zero₂₁]

/-- A block diagonal matrix depends continuously on its two blocks. -/
@[fun_prop]
theorem continuous_blockDiagonalCompl [Zero R] [TopologicalSpace R] {X : Type*}
    [TopologicalSpace X] {a : X → Matrix {i // p i} {i // p i} R}
    {b : X → Matrix {i // ¬p i} {i // ¬p i} R} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ blockDiagonalCompl p (a x) (b x) := by
  simp only [blockDiagonalCompl_def]
  fun_prop

/-- A block diagonal matrix is block triangular for a ranking `o` exactly when its two blocks are
block triangular for the restrictions of `o`. -/
@[simp]
theorem blockTriangular_blockDiagonalCompl_iff [Zero R] {α : Type*} [LT α] {o : ι → α} :
    (blockDiagonalCompl p a b).BlockTriangular o ↔
      a.BlockTriangular (fun i : {i // p i} ↦ o i) ∧
        b.BlockTriangular (fun i : {i // ¬p i} ↦ o i) := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨ha, hb⟩ i j hij ↦ ?_⟩
  · simpa using h hij
  · simpa using h hij
  · rw [blockDiagonalCompl_apply]
    split_ifs
    exacts [ha hij, rfl, rfl, hb hij]

/-- A block diagonal matrix is unitary exactly when both of its blocks are unitary. -/
@[simp]
theorem blockDiagonalCompl_mem_unitary_iff [Fintype ι] [DecidableEq ι] [Semiring R] [StarRing R] :
    blockDiagonalCompl p a b ∈ unitary (Matrix ι ι R) ↔
      a ∈ unitary (Matrix {i // p i} {i // p i} R) ∧
        b ∈ unitary (Matrix {i // ¬p i} {i // ¬p i} R) := by
  simpa only [blockDiagonalCompl_def] using reindex_fromBlocks_zero_zero_mem_unitary_iff (α := R)
    (Equiv.sumCompl p) (A := a) (B := b)

end Matrix

section GeneralLinear

variable [Fintype ι] [DecidableEq ι]

section Ring

variable [Ring R]

variable (p R) in
/-- The block diagonal homomorphism `GL_p(R) × GL_q(R) → GL_ι(R)`,
`(g, h) ↦ blockDiagonalCompl p g h`, for the partition of the indices by `p`. -/
def blockDiagonalComplGL : GL {i // p i} R × GL {i // ¬p i} R →* GL ι R :=
  (Equiv.reindexGL (Equiv.sumCompl p) R).toMonoidHom.comp fromBlocksGL

/-- The matrix of `blockDiagonalComplGL p R g` is the block diagonal matrix of the two components
of `g`. -/
@[simp]
theorem coe_blockDiagonalComplGL (g : GL {i // p i} R × GL {i // ¬p i} R) :
    (blockDiagonalComplGL p R g : Matrix ι ι R) = blockDiagonalCompl p g.1 g.2 := by
  simp [blockDiagonalComplGL, blockDiagonalCompl_def]

/-- The block diagonal homomorphism is injective. -/
theorem blockDiagonalComplGL_injective : Function.Injective (blockDiagonalComplGL p R) :=
  (Equiv.reindexGL _ R).injective.comp fromBlocksGL_injective

/-- An invertible matrix lies in the range of the block diagonal homomorphism exactly when its
entries vanish at indices on different sides of `p`. -/
theorem mem_range_blockDiagonalComplGL_iff {g : GL ι R} :
    g ∈ (blockDiagonalComplGL p R).range ↔ ∀ i j, ¬(p i ↔ p j) → (g : Matrix ι ι R) i j = 0 := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨h, rfl⟩ i j hij
    rw [coe_blockDiagonalComplGL]
    exact blockDiagonalCompl_apply_of_not_iff hij
  set e := Equiv.reindexGL (Equiv.sumCompl p) R
  have h₁₂ : (e.symm g).val.toBlocks₁₂ = 0 := by
    ext i j
    simpa [e, toBlocks₁₂] using hg i j fun h ↦ j.property (h.1 i.property)
  have h₂₁ : (e.symm g).val.toBlocks₂₁ = 0 := by
    ext i j
    simpa [e, toBlocks₂₁] using hg i j fun h ↦ i.property (h.2 j.property)
  obtain ⟨h, hh⟩ := mem_range_fromBlocksGL_iff.2 ⟨h₁₂, h₂₁⟩
  exact ⟨h, (congrArg e hh).trans (e.apply_symm_apply g)⟩

end Ring

end GeneralLinear

end TauCeti
