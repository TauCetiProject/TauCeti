/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
-- Non-public: `Matrix.trace_reindex_self` proves `Matrix.trace_symplecticSum`, and
-- `Equiv.sumSumSumComm_apply_inl`/`_inr` evaluate `Equiv.sumSumSumComm` on each summand.
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.Logic.Equiv.Sum

/-!
# Direct sums of symplectic matrices

The standard symplectic form `Matrix.J` on coordinates indexed by `l ⊕ l` pairs the coordinate
`inl i` with `inr i`. For two index types `n` and `m`, the coordinates `(n ⊕ m) ⊕ (n ⊕ m)` of
`R^{2(n + m)}` regroup, by `Equiv.sumSumSumComm`, into the coordinates `(n ⊕ n) ⊕ (m ⊕ m)` of
`R^{2n} × R^{2m}`, and through this regrouping `J (n ⊕ m)` is the block-diagonal matrix with
blocks `J n` and `J m` (`Matrix.symplecticSum_J`).

The **symplectic direct sum** `Matrix.symplecticSum A B` of a matrix `A` indexed by `n ⊕ n` and a
matrix `B` indexed by `m ⊕ m` is the block-diagonal matrix with blocks `A` and `B`, read in the
coordinates `(n ⊕ m) ⊕ (n ⊕ m)`. It is multiplicative, injective in both blocks, and compatible with
transposes, traces, and determinants, so a direct sum is symplectic if and only if both blocks are
(`Matrix.symplecticSum_mem_symplecticGroup_iff`). This induces the injective group homomorphism
`SymplecticGroup.sum : symplecticGroup n R × symplecticGroup m R →* symplecticGroup (n ⊕ m) R`.

Because the two summands are symplectic complements of each other, a symplectic matrix on `n ⊕ m`
leaving the second summand `m ⊕ m` invariant is automatically block diagonal
(`SymplecticGroup.exists_sum_eq_iff_toBlocks₁₂_eq_zero`), and it lies in the image of
`h ↦ SymplecticGroup.sum (h, 1)` exactly when it fixes the standard basis vectors of the second
summand pointwise (`SymplecticGroup.exists_sum_one_eq_iff_mulVec_single`).

## Main definitions

* `Matrix.symplecticSum`: the direct sum of matrices indexed by `n ⊕ n` and by `m ⊕ m`.
* `SymplecticGroup.sum`: the induced direct-sum homomorphism
  `Matrix.symplecticGroup n R × Matrix.symplecticGroup m R →* Matrix.symplecticGroup (n ⊕ m) R`.

## Main results

* `Matrix.symplecticSum_J`: the standard symplectic form is the direct sum of standard forms.
* `Matrix.symplecticSum_mem_symplecticGroup_iff`: a direct sum of matrices is symplectic if and
  only if both blocks are symplectic.
* `Matrix.trace_symplecticSum` and `Matrix.det_symplecticSum`: the trace is the sum of traces and
  the determinant is the product of determinants.
* `SymplecticGroup.exists_sum_eq_iff_toBlocks₁₂_eq_zero`: a symplectic matrix leaving the second
  summand invariant splits as a symplectic direct sum.
* `SymplecticGroup.exists_sum_one_eq_iff_mulVec_single`: a symplectic matrix is the direct sum of
  a smaller symplectic matrix and `1` exactly when it fixes the second summand pointwise.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (the direct sum of
  symplectic matrices in Theorem 2.2.12).
-/

public section

namespace Matrix

variable {n m R : Type*}

/-- The **symplectic direct sum** of a matrix `A` on the coordinates `n ⊕ n` and a matrix `B` on
the coordinates `m ⊕ m`: the block-diagonal matrix with blocks `A` and `B`, read in the coordinates
`(n ⊕ m) ⊕ (n ⊕ m)` through `Equiv.sumSumSumComm`, which pairs `inl i` with `inr i` in both
summands. -/
def symplecticSum [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R :=
  (fromBlocks A 0 0 B).submatrix (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m)

/-- The symplectic direct sum is the regrouped block-diagonal matrix. -/
theorem symplecticSum_def [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum A B =
      (fromBlocks A 0 0 B).submatrix (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) :=
  (rfl)

/-- Read back in the split coordinates `(n ⊕ n) ⊕ (m ⊕ m)`, the symplectic direct sum is the
block-diagonal matrix with blocks `A` and `B`. -/
@[simp]
theorem symplecticSum_submatrix_sumSumSumComm [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).submatrix (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m) =
      fromBlocks A 0 0 B := by
  rw [symplecticSum_def, submatrix_submatrix, ← Equiv.sumSumSumComm_symm, Equiv.symm_comp_self,
    submatrix_id_id]

/-- The symplectic direct sum determines both blocks uniquely. -/
@[simp]
theorem symplecticSum_inj [Zero R] {A₁ A₂ : Matrix (n ⊕ n) (n ⊕ n) R}
    {B₁ B₂ : Matrix (m ⊕ m) (m ⊕ m) R} :
    symplecticSum A₁ B₁ = symplecticSum A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h' := congrArg
    (fun X ↦ X.submatrix (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m)) h
  simpa [fromBlocks_inj] using h'

/-- The symplectic direct sum is multiplicative. -/
@[simp]
theorem symplecticSum_mul [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (A A' : Matrix (n ⊕ n) (n ⊕ n) R) (B B' : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum (A * A') (B * B') = symplecticSum A B * symplecticSum A' B' := by
  rw [symplecticSum, symplecticSum, symplecticSum, submatrix_mul_equiv, fromBlocks_multiply]
  simp

/-- The direct sum of identity matrices is the identity. -/
@[simp]
theorem symplecticSum_one [DecidableEq n] [DecidableEq m] [Zero R] [One R] :
    symplecticSum (1 : Matrix (n ⊕ n) (n ⊕ n) R) (1 : Matrix (m ⊕ m) (m ⊕ m) R) = 1 := by
  rw [symplecticSum, fromBlocks_one, submatrix_one_equiv]

/-- The transpose of a direct sum is the direct sum of the transposes. -/
@[simp]
theorem symplecticSum_transpose [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) : (symplecticSum A B)ᵀ = symplecticSum Aᵀ Bᵀ := by
  simp only [symplecticSum, transpose_submatrix, fromBlocks_transpose, transpose_zero]

/-- The conjugate transpose of a direct sum is the direct sum of the conjugate transposes. -/
@[simp]
theorem symplecticSum_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B)ᴴ = symplecticSum Aᴴ Bᴴ := by
  simp only [symplecticSum, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero]

/-- Applying an entrywise map that fixes `0` to a direct sum gives the direct sum of the mapped
matrices. -/
theorem symplecticSum_map {S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).map f = symplecticSum (A.map f) (B.map f) := by
  rw [symplecticSum, symplecticSum, ← submatrix_map, fromBlocks_map, Matrix.map_zero f hf,
    Matrix.map_zero f hf]

/-- On the coordinates of the first summand `n ⊕ n`, the symplectic direct sum acts by `A`. -/
@[simp]
theorem symplecticSum_mulVec_sumMap_inl [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R)
    (v : (n ⊕ m) ⊕ (n ⊕ m) → R) (x : n ⊕ n) :
    (symplecticSum A B *ᵥ v) (Sum.map Sum.inl Sum.inl x) =
      (A *ᵥ fun y ↦ v (Sum.map Sum.inl Sum.inl y)) x := by
  simp [-Equiv.sumSumSumComm_apply, symplecticSum_def, submatrix_mulVec_equiv, fromBlocks_mulVec,
    Function.comp_def, Equiv.sumSumSumComm_apply_inl, Equiv.sumSumSumComm_apply_sumMap_inl]

/-- On the coordinates of the second summand `m ⊕ m`, the symplectic direct sum acts by `B`. -/
@[simp]
theorem symplecticSum_mulVec_sumMap_inr [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R)
    (v : (n ⊕ m) ⊕ (n ⊕ m) → R) (x : m ⊕ m) :
    (symplecticSum A B *ᵥ v) (Sum.map Sum.inr Sum.inr x) =
      (B *ᵥ fun y ↦ v (Sum.map Sum.inr Sum.inr y)) x := by
  simp [-Equiv.sumSumSumComm_apply, symplecticSum_def, submatrix_mulVec_equiv, fromBlocks_mulVec,
    Function.comp_def, Equiv.sumSumSumComm_apply_inr, Equiv.sumSumSumComm_apply_sumMap_inr]

/-- The trace of a symplectic direct sum is the sum of the traces. -/
@[simp]
theorem trace_symplecticSum [Fintype n] [Fintype m] [AddCommMonoid R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).trace = A.trace + B.trace := by
  rw [symplecticSum_def, ← Equiv.symm_symm (Equiv.sumSumSumComm n m n m), ← reindex_apply,
    trace_reindex_self, trace_fromBlocks]

/-- The determinant of a direct sum is the product of the determinants. -/
@[simp]
theorem det_symplecticSum [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).det = A.det * B.det := by
  rw [symplecticSum, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- The standard symplectic form on `R^{2(n + m)}` is the direct sum of the standard symplectic
forms on `R^{2n}` and `R^{2m}`. -/
@[simp]
theorem symplecticSum_J [DecidableEq n] [DecidableEq m] [CommRing R] :
    symplecticSum (J n R) (J m R) = J (n ⊕ m) R := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum, J, Equiv.sumSumSumComm, ← fromBlocks_one]

/-- A matrix read through `Equiv.sumSumSumComm` is symplectic if and only if, in the split
coordinates, it preserves the block-diagonal form `fromBlocks (J n R) 0 0 (J m R)`. -/
theorem submatrix_sumSumSumComm_mem_symplecticGroup_iff [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    (X : Matrix ((n ⊕ n) ⊕ (m ⊕ m)) ((n ⊕ n) ⊕ (m ⊕ m)) R) :
    X.submatrix (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) ∈
        symplecticGroup (n ⊕ m) R ↔
      Xᵀ * fromBlocks (J n R) 0 0 (J m R) * X = fromBlocks (J n R) 0 0 (J m R) := by
  rw [SymplecticGroup.mem_iff', ← symplecticSum_J, symplecticSum_def, transpose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg
    (fun Y ↦ Y.submatrix (Equiv.sumSumSumComm n m n m).symm (Equiv.sumSumSumComm n m n m).symm) h
  simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h'

/-- A symplectic direct sum of matrices is symplectic if and only if both blocks are symplectic. -/
@[simp]
theorem symplecticSum_mem_symplecticGroup_iff [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [CommRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R} :
    symplecticSum A B ∈ symplecticGroup (n ⊕ m) R ↔
      A ∈ symplecticGroup n R ∧ B ∈ symplecticGroup m R := by
  rw [SymplecticGroup.mem_iff, SymplecticGroup.mem_iff, SymplecticGroup.mem_iff,
    ← symplecticSum_J, symplecticSum_transpose, ← symplecticSum_mul, ← symplecticSum_mul,
    symplecticSum_inj]

end Matrix

namespace SymplecticGroup

open Matrix

variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- The **symplectic direct sum** homomorphism
`Matrix.symplecticGroup n R × Matrix.symplecticGroup m R →* Matrix.symplecticGroup (n ⊕ m) R`,
given by `Matrix.symplecticSum`. -/
def sum : symplecticGroup n R × symplecticGroup m R →* symplecticGroup (n ⊕ m) R where
  toFun p := ⟨symplecticSum (p.1 : Matrix (n ⊕ n) (n ⊕ n) R) (p.2 : Matrix (m ⊕ m) (m ⊕ m) R),
    symplecticSum_mem_symplecticGroup_iff.2 ⟨p.1.property, p.2.property⟩⟩
  map_one' := Subtype.ext symplecticSum_one
  map_mul' _ _ := Subtype.ext (symplecticSum_mul _ _ _ _)

/-- The underlying matrix of `SymplecticGroup.sum` is `Matrix.symplecticSum`. -/
@[simp]
theorem coe_sum (g : symplecticGroup n R) (h : symplecticGroup m R) :
    (sum (g, h) : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R) =
      symplecticSum (g : Matrix (n ⊕ n) (n ⊕ n) R) (h : Matrix (m ⊕ m) (m ⊕ m) R) :=
  (rfl)

/-- The symplectic direct sum homomorphism is injective. -/
theorem sum_injective : Function.Injective (sum (n := n) (m := m) (R := R)) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ h
  obtain ⟨hg, hh⟩ := symplecticSum_inj.1 (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext hg) (Subtype.ext hh)

/-- **A symplectic matrix leaving the second summand invariant is block diagonal**: a matrix in
`Matrix.symplecticGroup (n ⊕ m) R` lies in the image of `SymplecticGroup.sum` if and only if its
upper-right block in the split coordinates `(n ⊕ n) ⊕ (m ⊕ m)` vanishes. -/
theorem exists_sum_eq_iff_toBlocks₁₂_eq_zero (g : symplecticGroup (n ⊕ m) R) :
    (∃ p : symplecticGroup n R × symplecticGroup m R, sum p = g) ↔
      ((g : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R).submatrix
        (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m)).toBlocks₁₂ = 0 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp
  · intro h12
    -- In the split coordinates `(n ⊕ n) ⊕ (m ⊕ m)`, the matrix has block form `fromBlocks A 0 C D`.
    -- The symplectic condition `Xᵀ * fromBlocks J 0 0 J * X = fromBlocks J 0 0 J` gives:
    -- lower-right block `Dᵀ * J * D = J` (so `D` is symplectic), lower-left block `Dᵀ * J * C = 0`
    -- (which forces `C = 0` by left-multiplying by `D * J` and using `D * J * Dᵀ = J`, `J² = -1`),
    -- and then upper-left block `Aᵀ * J * A = J` (so `A` is symplectic).
    set e := Equiv.sumSumSumComm n m n m
    set X := (g : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R).submatrix e.symm e.symm
    have hX : X = fromBlocks X.toBlocks₁₁ 0 X.toBlocks₂₁ X.toBlocks₂₂ := by
      rw [← Equiv.sumSumSumComm_symm] at h12
      conv_lhs => rw [← fromBlocks_toBlocks X]
      rw [h12]
    have hmem : X.submatrix e e ∈ symplecticGroup (n ⊕ m) R := by
      simpa only [X, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using g.property
    rw [submatrix_sumSumSumComm_mem_symplecticGroup_iff, hX] at hmem
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, transpose_zero,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hmem
    obtain ⟨h11, -, h21, h22⟩ := hmem
    have hD : X.toBlocks₂₂ ∈ symplecticGroup m R := mem_iff'.2 h22
    -- Left-multiplying `Dᵀ * J * C = 0` by `D * J` uses `D * J * Dᵀ = J` and `J * J = -1` to
    -- force `C = 0`.
    have hC0 : X.toBlocks₂₁ = 0 := by
      have h1 : (X.toBlocks₂₂ * J m R * X.toBlocks₂₂ᵀ) * J m R * X.toBlocks₂₁ = 0 := by
        calc (X.toBlocks₂₂ * J m R * X.toBlocks₂₂ᵀ) * J m R * X.toBlocks₂₁
            = (X.toBlocks₂₂ * J m R) * (X.toBlocks₂₂ᵀ * J m R * X.toBlocks₂₁) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h21, Matrix.mul_zero]
      rwa [mem_iff.1 hD, J_squared, Matrix.neg_mul, Matrix.one_mul, neg_eq_zero] at h1
    rw [hC0, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at h11
    refine ⟨(⟨X.toBlocks₁₁, mem_iff'.2 h11⟩, ⟨X.toBlocks₂₂, hD⟩), Subtype.ext ?_⟩
    rw [coe_sum, symplecticSum_def, ← hC0, ← hX]
    simp only [X, e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- **The image of `h ↦ SymplecticGroup.sum (h, 1)` is the pointwise stabilizer of the second
summand**: a matrix in `Matrix.symplecticGroup (n ⊕ m) R` has the form `SymplecticGroup.sum (h, 1)`
if and only if it fixes every standard basis vector of the second summand `m ⊕ m`. -/
theorem exists_sum_one_eq_iff_mulVec_single (g : symplecticGroup (n ⊕ m) R) :
    (∃ h : symplecticGroup n R, sum (h, 1) = g) ↔
      ∀ z : m ⊕ m,
        (g : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R) *ᵥ
            Pi.single (Sum.map Sum.inr Sum.inr z) 1 =
          Pi.single (Sum.map Sum.inr Sum.inr z) 1 := by
  set e := Equiv.sumSumSumComm n m n m
  constructor
  · rintro ⟨h, rfl⟩ z
    ext x
    rw [← e.symm_apply_apply x]
    rcases e x with y | y
    · have hzero : (fun w : n ⊕ n ↦
          (Pi.single (Sum.map Sum.inr Sum.inr z) (1 : R) : (n ⊕ m) ⊕ (n ⊕ m) → R)
            (Sum.map Sum.inl Sum.inl w)) = 0 := by
        ext w
        rw [← Equiv.sumSumSumComm_apply_inl n n m m, ← Equiv.sumSumSumComm_apply_inr n n m m]
        simp [-Equiv.sumSumSumComm_apply, (Equiv.sumSumSumComm n n m m).injective.eq_iff]
      rw [Equiv.sumSumSumComm_symm, Equiv.sumSumSumComm_apply_inl, coe_sum,
        symplecticSum_mulVec_sumMap_inl, hzero, mulVec_zero, Pi.zero_apply,
        ← Equiv.sumSumSumComm_apply_inl n n m m, ← Equiv.sumSumSumComm_apply_inr n n m m,
        Pi.single_eq_of_ne ((Equiv.sumSumSumComm n n m m).injective.ne Sum.inl_ne_inr)]
    · rw [Equiv.sumSumSumComm_symm, Equiv.sumSumSumComm_apply_inr, coe_sum,
        symplecticSum_mulVec_sumMap_inr, Submonoid.coe_one, one_mulVec]
  · intro hfix
    set G := (g : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R)
    have hcol (x : (n ⊕ m) ⊕ (n ⊕ m)) (z : m ⊕ m) :
        G x (e.symm (Sum.inr z)) = (Pi.single (e.symm (Sum.inr z)) 1 : _ → R) x := by
      simpa [-Equiv.sumSumSumComm_apply, e, Equiv.sumSumSumComm_apply_inr, mulVec_single_one] using
        congrFun (hfix z) x
    have h12 : (G.submatrix e.symm e.symm).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, hcol, e.symm.injective.eq_iff]
    obtain ⟨⟨a, b⟩, hab⟩ := (exists_sum_eq_iff_toBlocks₁₂_eq_zero g).2 h12
    have hb : b = 1 := Subtype.ext <| by
      have h22 : (G.submatrix e.symm e.symm).toBlocks₂₂ = 1 := by
        ext i j
        simp [toBlocks₂₂, hcol, Pi.single_apply, Matrix.one_apply, e.symm.injective.eq_iff]
      have hsub := congrArg
        (fun X : symplecticGroup (n ⊕ m) R ↦
          ((X : Matrix _ _ R).submatrix e.symm e.symm).toBlocks₂₂) hab
      simpa [e, G] using hsub.trans h22
    exact ⟨a, hb ▸ hab⟩

end SymplecticGroup
