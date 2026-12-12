/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd

/-!
# Block diagonal matrices for the sign blocks of `ε`

Let `ε : ι → ℤˣ` be a sign vector. The matrices commuting with `diag ε`
(`TauCeti.Fock.blockDiagonalSubalgebra ε`) are the block diagonal matrices for the partition of
`ι` into the indices of sign `1` and the others. This file builds such a matrix from its two blocks,
`TauCeti.Fock.signBlocks ε a b`, with `a` indexed by `{i // ε i = 1}` and `b` by
`{i // ¬ε i = 1}`, and records how the construction interacts with products, adjoints,
determinants, triangularity for an order and the diagonal characters `TauCeti.diagChar`.

Through these blocks, a function on the invertible elements of
`TauCeti.Fock.blockDiagonalSubalgebra ε` becomes a function of two invertible matrices, one for
each sign. This is how integrals over the maximal compact subgroup `K_ε = U(p) × U(q)` of `U(ε)`
are computed one block at a time.

## Main definitions and results

* `TauCeti.Fock.signBlocks ε a b`: the block diagonal matrix with blocks `a` and `b`.
* `TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_exists_signBlocks`: the block diagonal matrices
  are exactly the matrices `signBlocks ε a b`, and `TauCeti.Fock.signBlocks_inj` says that the
  blocks are determined.
* `TauCeti.Fock.signBlocks_mul`, `TauCeti.Fock.signBlocks_one`,
  `TauCeti.Fock.conjTranspose_signBlocks`, `TauCeti.Fock.det_signBlocks`: the algebraic
  operations act block by block.
* `TauCeti.Fock.signBlocks_mem_unitaryGroup_iff`: `signBlocks ε a b` is unitary exactly when
  both blocks are.
* `TauCeti.Fock.blockTriangular_signBlocks_iff`: `signBlocks ε a b` is triangular for an order `o`
  exactly when both blocks are triangular for the restrictions of `o`.
* `TauCeti.Fock.diagChar_signBlocks`: the diagonal character splits over the two blocks.
* `TauCeti.Fock.signBlocksGL ε`: the block diagonal homomorphism
  `GL_p × GL_q → GL ι`, with values in the block diagonal matrices.

## Provenance

Adapted from `New.signBlocks` and its lemmas (`New.signBlocks_mul`, `New.det_signBlocks`,
`New.conjTranspose_signBlocks`, `New.signBlocks_apply`, `New.signBlocks_mem_blockDiagAlg`,
`New.exists_eq_signBlocks`, `New.isBorelMatrix_signBlocks`, `New.diagChar_signBlocks`) in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). There the entries are complex; here the algebraic
statements hold over any ring, the block diagonal matrices are characterized by an `iff`, and
triangularity is an `iff` for `Matrix.BlockTriangular` rather than an implication for invertible
triangular matrices.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open Matrix

namespace TauCeti.Fock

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

/-- The defining formula of `TauCeti.Fock.signBlocks`. -/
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
theorem signBlocks_inj [Zero R] : signBlocks ε a b = signBlocks ε a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  · rw [← toBlock_signBlocks_pos (a := a) (b := b), h, toBlock_signBlocks_pos]
  · rw [← toBlock_signBlocks_neg (a := a) (b := b), h, toBlock_signBlocks_neg]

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
theorem conjTranspose_signBlocks [AddMonoid R] [StarAddMonoid R] :
    (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by
  simp [signBlocks_def, fromBlocks_conjTranspose]

/-- The determinant of a block diagonal matrix is the product of the determinants of its
blocks. -/
@[simp]
theorem det_signBlocks [Fintype ι] [DecidableEq ι] [CommRing R] :
    (signBlocks ε a b).det = a.det * b.det := by
  simp [signBlocks_def, det_fromBlocks_zero₂₁]

/-- A block diagonal matrix is unitary exactly when both of its blocks are. -/
theorem signBlocks_mem_unitaryGroup_iff [Fintype ι] [DecidableEq ι] [CommRing R] [StarRing R] :
    signBlocks ε a b ∈ Matrix.unitaryGroup ι R ↔
      a ∈ Matrix.unitaryGroup {i // ε i = 1} R ∧ b ∈ Matrix.unitaryGroup {i // ¬ε i = 1} R := by
  simp only [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_signBlocks,
    signBlocks_mul, ← signBlocks_one (ε := ε), signBlocks_inj]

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

/-- The diagonal character of a block diagonal matrix is the product of those of its blocks. -/
theorem diagChar_signBlocks [Fintype ι] {L : Type*} [DivisionCommMonoid L] [Zero L] (w : ι → ℤ)
    (a : Matrix {i // ε i = 1} {i // ε i = 1} L) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} L) :
    diagChar w (signBlocks ε a b) =
      diagChar (fun i : {i // ε i = 1} ↦ w i) a * diagChar (fun i : {i // ¬ε i = 1} ↦ w i) b := by
  simp only [diagChar_def, ← (Equiv.sumCompl (ε · = 1)).prod_comp, Fintype.prod_sum_type,
    Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, signBlocks_apply_pos_pos,
    signBlocks_apply_neg_neg]

/-- The matrices commuting with `diag ε` are exactly the block diagonal matrices
`signBlocks ε a b`. -/
theorem mem_blockDiagonalSubalgebra_iff_exists_signBlocks [Fintype ι] [DecidableEq ι]
    {x : Matrix ι ι ℂ} :
    x ∈ blockDiagonalSubalgebra ε ↔ ∃ a b, signBlocks ε a b = x := by
  rw [mem_blockDiagonalSubalgebra_iff_apply_eq_zero]
  exact ⟨fun hx ↦ ⟨_, _, signBlocks_toBlock hx⟩,
    fun ⟨a, b, hx⟩ i j hij ↦ hx ▸ signBlocks_apply_of_ne hij⟩

/-- A block diagonal matrix commutes with `diag ε`. -/
@[simp]
theorem signBlocks_mem_blockDiagonalSubalgebra [Fintype ι] [DecidableEq ι]
    (a : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) (b : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) :
    signBlocks ε a b ∈ blockDiagonalSubalgebra ε :=
  mem_blockDiagonalSubalgebra_iff_exists_signBlocks.2 ⟨a, b, rfl⟩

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
theorem signBlocksGL_injective : Function.Injective (signBlocksGL ε R) := fun g h hgh ↦ by
  have := congrArg Units.val hgh
  rw [coe_signBlocksGL, coe_signBlocksGL, signBlocks_inj] at this
  exact Prod.ext (Units.ext this.1) (Units.ext this.2)

end Ring

/-- A block diagonal invertible matrix is triangular for a ranking `o` exactly when its blocks are
triangular for the restrictions of `o`. -/
theorem signBlocksGL_mem_blockTriangularGroup_iff [CommRing R] {α : Type*} [LinearOrder α]
    {o : ι → α}
    {g : GL {i // ε i = 1} R × GL {i // ¬ε i = 1} R} :
    signBlocksGL ε R g ∈ blockTriangularGroup R o ↔
      g.1 ∈ blockTriangularGroup R (fun i : {i // ε i = 1} ↦ o i) ∧
        g.2 ∈ blockTriangularGroup R (fun i : {i // ¬ε i = 1} ↦ o i) := by
  simp [blockTriangular_signBlocks_iff]

/-- An invertible matrix commuting with `diag ε` is the block diagonal matrix of two invertible
blocks. -/
theorem exists_signBlocksGL_eq {g : GL ι ℂ} (hg : (g : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε) :
    ∃ h, signBlocksGL ε ℂ h = g := by
  obtain ⟨a, b, hab⟩ := mem_blockDiagonalSubalgebra_iff_exists_signBlocks.1 hg
  have hdet : IsUnit (a.det * b.det) := by
    rw [← det_signBlocks, hab]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  obtain ⟨ua, hua⟩ := (Matrix.isUnit_iff_isUnit_det a).2 (isUnit_of_mul_isUnit_left hdet)
  obtain ⟨ub, hub⟩ := (Matrix.isUnit_iff_isUnit_det b).2 (isUnit_of_mul_isUnit_right hdet)
  exact ⟨(ua, ub), Units.ext (by simp [hua, hub, hab])⟩

end GeneralLinear

end TauCeti.Fock
