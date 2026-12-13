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
# Block diagonal matrices for the sign blocks of a sign vector

Let `ε : ι → ℤˣ` be a sign vector. Its sign blocks partition `ι` into the indices of sign `1` and
the others. This file builds the block diagonal matrix for this partition from its two blocks,
`TauCeti.signBlocks ε a b`, with `a` indexed by `{i // ε i = 1}` and `b` by `{i // ¬ε i = 1}`,
and records how the construction interacts with products, adjoints, determinants, unitarity and
triangularity for an order. Over `ℂ`, these are
the matrices commuting with `diag ε`, the setting of the indefinite unitary group `U(ε)`.

## Main definitions and results

* `TauCeti.signBlocks ε a b`: the block diagonal matrix with blocks `a` and `b`.
* `TauCeti.signBlocks_toBlock`: a matrix whose entries vanish at indices of different signs is
  `signBlocks ε a b` for its two diagonal blocks, and `TauCeti.signBlocks_inj` says that the
  blocks are determined.
* `TauCeti.signBlocks_mul`, `TauCeti.signBlocks_one`, `TauCeti.conjTranspose_signBlocks`,
  `TauCeti.det_signBlocks`, `TauCeti.signBlocks_mem_unitary_iff`: the algebraic operations and
  unitarity act block by block.
* `TauCeti.blockTriangular_signBlocks_iff`: `signBlocks ε a b` is triangular for an order `o`
  exactly when both blocks are triangular for the restrictions of `o`.
* `TauCeti.signBlocksGL ε`: the injective block diagonal homomorphism `GL_p × GL_q → GL ι`;
  `TauCeti.mem_range_signBlocksGL_iff` says that its range consists of the invertible matrices
  whose entries vanish at indices of different signs.

## Provenance

Adapted from `New.signBlocks` and its lemmas (`New.signBlocks_mul`, `New.det_signBlocks`,
`New.conjTranspose_signBlocks`, `New.signBlocks_apply`, `New.isBorelMatrix_signBlocks`) in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the entries are complex; here the
statements hold over any ring, and triangularity is an `iff` for `Matrix.BlockTriangular` rather
than an implication for invertible triangular matrices.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} {ε : ι → ℤˣ} {R : Type*}

section Matrix

variable (ε) in
/-- The block diagonal matrix for the sign blocks of `ε`, with the block `a` on the indices of
sign `1` and the block `b` on the others: `fromBlocks a 0 0 b`, reindexed along
`{i // ε i = 1} ⊕ {i // ¬ε i = 1} ≃ ι`. -/
def signBlocks [Zero R] (a : Matrix {i // ε i = 1} {i // ε i = 1} R)
    (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} R) : Matrix ι ι R :=
  reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b)

variable {a a' : Matrix {i // ε i = 1} {i // ε i = 1} R}
  {b b' : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} R}

/-- The defining formula of `TauCeti.signBlocks`. -/
theorem signBlocks_def [Zero R] :
    signBlocks ε a b =
      reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b) :=
  (rfl)

/-- The entries of `signBlocks ε a b`: those of `a` or `b` at two indices of the same sign, and
`0` at indices of different signs. -/
theorem signBlocks_apply [Zero R] (i j : ι) :
    signBlocks ε a b i j =
      if hi : ε i = 1 then if hj : ε j = 1 then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if hj : ε j = 1 then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by
  by_cases hi : ε i = 1 <;> by_cases hj : ε j = 1 <;>
    simp [signBlocks_def, hi, hj, Equiv.sumCompl_symm_apply_of_pos,
      Equiv.sumCompl_symm_apply_of_neg]

@[simp]
theorem signBlocks_apply_pos_pos [Zero R] (i j : {i // ε i = 1}) :
    signBlocks ε a b i j = a i j := by
  simp [signBlocks_apply, i.property, j.property]

@[simp]
theorem signBlocks_apply_neg_neg [Zero R] (i j : {i // ¬ε i = 1}) :
    signBlocks ε a b i j = b i j := by
  simp [signBlocks_apply, i.property, j.property]

@[simp]
theorem signBlocks_apply_pos_neg [Zero R] (i : {i // ε i = 1}) (j : {i // ¬ε i = 1}) :
    signBlocks ε a b i j = 0 := by
  simp [signBlocks_apply, i.property, j.property]

@[simp]
theorem signBlocks_apply_neg_pos [Zero R] (i : {i // ¬ε i = 1}) (j : {i // ε i = 1}) :
    signBlocks ε a b i j = 0 := by
  simp [signBlocks_apply, i.property, j.property]

/-- The entries of `signBlocks ε a b` vanish at indices of different signs. -/
@[simp]
theorem signBlocks_apply_of_ne [Zero R] {i j : ι} (h : ε i ≠ ε j) : signBlocks ε a b i j = 0 := by
  rw [signBlocks_apply]
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp_all

/-- The diagonal block of `signBlocks ε a b` on the indices of sign `1` is `a`. -/
@[simp]
theorem toBlock_signBlocks_pos [Zero R] :
    (signBlocks ε a b).toBlock (ε · = 1) (ε · = 1) = a := by
  ext i j
  simp

/-- The diagonal block of `signBlocks ε a b` on the indices of sign `-1` is `b`. -/
@[simp]
theorem toBlock_signBlocks_neg [Zero R] :
    (signBlocks ε a b).toBlock (¬ε · = 1) (¬ε · = 1) = b := by
  ext i j
  simp

/-- A block diagonal matrix determines its two blocks. -/
@[simp]
theorem signBlocks_inj [Zero R] : signBlocks ε a b = signBlocks ε a' b' ↔ a = a' ∧ b = b' := by
  rw [signBlocks_def, signBlocks_def, (reindex _ _).injective.eq_iff, fromBlocks_inj]
  simp

/-- A matrix whose entries vanish at indices of different signs is the block diagonal matrix of
its two diagonal blocks. -/
theorem signBlocks_toBlock [Zero R] {x : Matrix ι ι R} (hx : ∀ i j, ε i ≠ ε j → x i j = 0) :
    signBlocks ε (x.toBlock (ε · = 1) (ε · = 1)) (x.toBlock (¬ε · = 1) (¬ε · = 1)) = x := by
  ext i j
  rw [signBlocks_apply]
  split_ifs with hi hj hj
  · rfl
  · exact (hx i j fun h ↦ hj (h ▸ hi)).symm
  · exact (hx i j fun h ↦ hi (h ▸ hj)).symm
  · rfl

@[simp]
theorem signBlocks_zero [Zero R] : signBlocks ε (0 : Matrix _ _ R) 0 = 0 := by
  simp [signBlocks_def]

@[simp]
theorem signBlocks_one [DecidableEq ι] [Zero R] [One R] :
    signBlocks ε (1 : Matrix _ _ R) 1 = 1 := by
  simp [signBlocks_def]

/-- Block diagonal matrices multiply block by block. -/
theorem signBlocks_mul [Fintype ι] [NonUnitalNonAssocSemiring R] :
    signBlocks ε a b * signBlocks ε a' b' = signBlocks ε (a * a') (b * b') := by
  simp [signBlocks_def, fromBlocks_multiply]

/-- The conjugate transpose of a block diagonal matrix is taken block by block. -/
@[simp]
theorem conjTranspose_signBlocks [AddMonoid R] [StarAddMonoid R] :
    (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by
  simp [signBlocks_def, fromBlocks_conjTranspose]

/-- The determinant of a block diagonal matrix is the product of the determinants of its
blocks. -/
@[simp]
theorem det_signBlocks [Fintype ι] [DecidableEq ι] [CommRing R] :
    (signBlocks ε a b).det = a.det * b.det := by
  simp [signBlocks_def, det_fromBlocks_zero₂₁]

/-- A block diagonal matrix depends continuously on its two blocks. -/
@[fun_prop]
theorem continuous_signBlocks [Zero R] [TopologicalSpace R] {X : Type*} [TopologicalSpace X]
    {a : X → Matrix {i // ε i = 1} {i // ε i = 1} R}
    {b : X → Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} R} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x ↦ signBlocks ε (a x) (b x) := by
  simp only [signBlocks_def]
  fun_prop

/-- A block diagonal matrix is block triangular for a ranking `o` exactly when its two blocks are
block triangular for the restrictions of `o`. -/
@[simp]
theorem blockTriangular_signBlocks_iff [Zero R] {α : Type*} [LT α] {o : ι → α} :
    (signBlocks ε a b).BlockTriangular o ↔
      a.BlockTriangular (fun i : {i // ε i = 1} ↦ o i) ∧
        b.BlockTriangular (fun i : {i // ¬ε i = 1} ↦ o i) := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨ha, hb⟩ i j hij ↦ ?_⟩
  · simpa using h hij
  · simpa using h hij
  · rw [signBlocks_apply]
    split_ifs
    exacts [ha hij, rfl, rfl, hb hij]

/-- A block diagonal matrix is unitary exactly when both of its blocks are unitary. -/
@[simp]
theorem signBlocks_mem_unitary_iff [Fintype ι] [DecidableEq ι] [Semiring R] [StarRing R] :
    signBlocks ε a b ∈ unitary (Matrix ι ι R) ↔
      a ∈ unitary (Matrix {i // ε i = 1} {i // ε i = 1} R) ∧
        b ∈ unitary (Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} R) := by
  simpa only [signBlocks_def] using reindex_fromBlocks_zero_zero_mem_unitary_iff (α := R)
    (Equiv.sumCompl (ε · = 1)) (A := a) (B := b)

end Matrix

section GeneralLinear

variable [Fintype ι] [DecidableEq ι]

section Ring

variable [Ring R]

variable (ε R) in
/-- The block diagonal homomorphism `GL_p(R) × GL_q(R) → GL_ι(R)`, `(g, h) ↦ signBlocks ε g h`,
for the sign blocks of `ε`. -/
def signBlocksGL : GL {i // ε i = 1} R × GL {i // ¬ε i = 1} R →* GL ι R :=
  (Equiv.reindexGL (Equiv.sumCompl (ε · = 1)) R).toMonoidHom.comp fromBlocksGL

/-- The matrix of `signBlocksGL ε R g` is the block diagonal matrix of the two components of
`g`. -/
@[simp]
theorem coe_signBlocksGL (g : GL {i // ε i = 1} R × GL {i // ¬ε i = 1} R) :
    (signBlocksGL ε R g : Matrix ι ι R) = signBlocks ε g.1 g.2 := by
  simp [signBlocksGL, signBlocks_def]

/-- The block diagonal homomorphism is injective. -/
theorem signBlocksGL_injective : Function.Injective (signBlocksGL ε R) :=
  (Equiv.reindexGL _ R).injective.comp fromBlocksGL_injective

/-- An invertible matrix lies in the range of the block diagonal homomorphism exactly when its
entries vanish at indices of different signs. -/
theorem mem_range_signBlocksGL_iff {g : GL ι R} :
    g ∈ (signBlocksGL ε R).range ↔ ∀ i j, ε i ≠ ε j → (g : Matrix ι ι R) i j = 0 := by
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨h, rfl⟩ i j hij
    rw [coe_signBlocksGL]
    exact signBlocks_apply_of_ne hij
  set e := Equiv.reindexGL (Equiv.sumCompl (ε · = 1)) R
  have h₁₂ : (e.symm g).val.toBlocks₁₂ = 0 := by
    ext i j
    simpa [e, toBlocks₁₂] using hg i j fun h ↦ j.property (h ▸ i.property)
  have h₂₁ : (e.symm g).val.toBlocks₂₁ = 0 := by
    ext i j
    simpa [e, toBlocks₂₁] using hg i j fun h ↦ i.property (h ▸ j.property)
  obtain ⟨h, hh⟩ := mem_range_fromBlocksGL_iff.2 ⟨h₁₂, h₂₁⟩
  exact ⟨h, (congrArg e hh).trans (e.apply_symm_apply g)⟩

end Ring

end GeneralLinear

end TauCeti
