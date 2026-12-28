/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
import Mathlib.Algebra.Ring.Int.Units
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Compact and noncompact block parts of matrices for a sign assignment

Given a sign assignment `ε : n → α`, every `n × n` matrix `A` splits into its **compact part**
`Matrix.compactPart ε A` (retaining entries `(i, j)` with `ε i = ε j`) and its
**noncompact part** `Matrix.noncompactPart ε A` (retaining entries with `ε i ≠ ε j`).
When `ε : n → ℤˣ` and `A` preserves the diagonal sign form `J = diagonal (fun i ↦ (ε i : R))`
(`Aᴴ * J * A = J`) over a star-ring `R`, the compact and noncompact blocks satisfy
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.

## Main definitions and results

* `Matrix.compactPart`, `Matrix.noncompactPart`,
  `Matrix.compactPart_apply`, `Matrix.noncompactPart_apply`: compact and
  noncompact block parts and their entry formulas.
* `Matrix.compactPart_add_noncompactPart`: `compactPart ε A + noncompactPart ε A = A`.
* `Matrix.conjTranspose_compactPart`, `Matrix.conjTranspose_noncompactPart`:
  commutation with `ᴴ`.
* `Matrix.PosDef.posDef_compactPart`: the compact part of a positive definite matrix is positive
  definite.
* `Matrix.compactPart_add`, `Matrix.compactPart_smul`,
  `Matrix.compactPart_compactPart`, `Matrix.compactPart_noncompactPart` and their
  `noncompactPart` counterparts: additivity, idempotence and complementarity.
* `Matrix.compactPart_eq_self_iff`, `Matrix.noncompactPart_eq_zero_iff`,
  `Matrix.compactPart_comp`, `Matrix.noncompactPart_comp`,
  `Matrix.compactPart_diagonal`, `Matrix.noncompactPart_diagonal`: the matrices that are their own
  compact part (equivalently, have zero noncompact part) are those with no entries between indices
  of different signs, among them the diagonal matrices; both parts are invariant under injective
  relabelling of signs.
* `Matrix.commute_diagonal_compactPart`, `Matrix.commute_diagonal_iff_compactPart_eq`: over a
  commutative semiring with cancellation by nonzero elements, the matrices commuting with
  `diagonal d` are those that are their own compact part for `d`; `commute_diagonal_compactPart`
  needs only commutativity.
* `Matrix.compactPart_mul_of_compactPart_eq_left`,
  `Matrix.noncompactPart_mul_of_compactPart_eq_left`,
  `Matrix.compactPart_mul_of_compactPart_eq_right`,
  `Matrix.noncompactPart_mul_of_compactPart_eq_right`: left and right equivariance of
  `compactPart` and `noncompactPart` under multiplication by block-diagonal matrices
  (`compactPart ε K = K`): multiplying on either side by such a `K` (for instance an element
  of the maximal compact subgroup) commutes with `compactPart` and `noncompactPart`.
* `Matrix.noncompactPart_eq_zero_of_sub_one_eq_submatrix_one_mul`: the noncompact part of `K` is
  zero when `K - 1` is supported on a block of coordinates of one sign.
* `Matrix.compactPart_diagonal_mul_mul_diagonal`, `Matrix.noncompactPart_diagonal_mul_mul_diagonal`:
  conjugation by `J = diagonal (fun i ↦ (ε i : R))` fixes the compact part and negates the
  noncompact part.
* `Matrix.add_diagonal_mul_mul_diagonal_eq_two_smul_compactPart`,
  `Matrix.compactPart_eq_inv_two_smul`: the compact part of `A` is `(A + J A J) / 2`.
* `Matrix.sub_diagonal_mul_mul_diagonal_eq_two_nsmul_noncompactPart`:
  subtracting the conjugate by `J` gives twice the noncompact part.
* `Matrix.diagonal_mul_conjTranspose_mul_diagonal_mul_self`: `J * Aᴴ * J * A = 1` when `A` preserves
  the form of `J`.
* `Matrix.conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq`:
  `(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): `Matrix.noncompactPart` is adapted from
  `New.DiscreteSeries.noncompactPart` in `src/New/Appendix/DiscreteSeries/Localization.lean`,
  generalized to arbitrary sign types and star-rings. The noncompact-part multiplication
  lemmas generalize the multiplication identity used in
  `New.DiscreteSeries.norm_noncompactPart_mul_of_mem_blockDiagAlg` in the same file.
  The compact-part multiplication lemmas delegate to the corresponding
  `Matrix.blockDiagonalPart_mul_of_blockDiagonalPart_eq_left/right` lemmas in
  `TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart`, which carries the adapted block-diagonal
  proofs.
  `Matrix.compactPart_eq_inv_two_smul` follows `New.blockDiagPart_eq` in
  `src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`.
* `Matrix.noncompactPart_eq_zero_of_sub_one_eq_submatrix_one_mul` is adapted from
  `New.DiscreteSeries.mem_blockDiagAlg_of_sub_one_eq_inclMatrix` in
  `src/New/Appendix/DiscreteSeries/Localization.lean` of
  <https://github.com/leanprover-community/riemann-hypothesis> at commit bc0e48a9c6 (Apache 2.0),
  which descends from grh-lean.
-/

public section

open Matrix

namespace Matrix

variable {n α R : Type*} [DecidableEq α]

/-- The **compact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i = ε j`. -/
def compactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  A.blockDiagonalPart ε

/-- The compact part is the block-diagonal projection for the sign assignment. -/
theorem compactPart_eq_blockDiagonalPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε A = A.blockDiagonalPart ε := (rfl)

/-- The **noncompact part** of `A` for `ε : n → α`: entries `(i, j)` with `ε i ≠ ε j`. -/
def noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i ≠ ε j then A i j else 0

/-- Entry formula for `compactPart`. -/
@[simp] theorem compactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    compactPart ε A i j = if ε i = ε j then A i j else 0 :=
  blockDiagonalPart_apply A ε i j

/-- Entry formula for `noncompactPart`. -/
@[simp] theorem noncompactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    noncompactPart ε A i j = if ε i ≠ ε j then A i j else 0 := by rfl

/-- Every matrix is the sum of its compact and noncompact parts. -/
theorem compactPart_add_noncompactPart [AddZeroClass R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε A + noncompactPart ε A = A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- Conjugate transpose commutes with `compactPart`. -/
@[simp] theorem conjTranspose_compactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (compactPart ε A)ᴴ = compactPart ε Aᴴ := by
  simp only [compactPart_eq_blockDiagonalPart, conjTranspose_blockDiagonalPart]

/-- Conjugate transpose commutes with `noncompactPart`. -/
@[simp] theorem conjTranspose_noncompactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (noncompactPart ε A)ᴴ = noncompactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [h, eq_comm]

/-- The compact part of a positive definite matrix is positive definite, for every labelling `ε` of
the indices. -/
theorem PosDef.posDef_compactPart [Finite n] [Ring R] [PartialOrder R] [StarRing R]
    [IsOrderedCancelAddMonoid R] {A : Matrix n n R} (hA : A.PosDef) (ε : n → α) :
    (compactPart ε A).PosDef := by
  rw [compactPart_eq_blockDiagonalPart]
  exact hA.blockDiagonalPart ε

/-- The compact part of `0` is `0`. -/
@[simp] theorem compactPart_zero [Zero R] (ε : n → α) : compactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The noncompact part of `0` is `0`. -/
@[simp] theorem noncompactPart_zero [Zero R] (ε : n → α) :
    noncompactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The identity matrix is its own compact part. -/
@[simp] theorem compactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    compactPart ε (1 : Matrix n n R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- The noncompact part of the identity matrix is `0`. -/
@[simp] theorem noncompactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    noncompactPart ε (1 : Matrix n n R) = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- `compactPart` is additive. -/
theorem compactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    compactPart ε (A + B) = compactPart ε A + compactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` is additive. -/
theorem noncompactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    noncompactPart ε (A + B) = noncompactPart ε A + noncompactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `compactPart` commutes with scalar multiplication. -/
theorem compactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : compactPart ε (c • A) = c • compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` commutes with scalar multiplication. -/
theorem noncompactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : noncompactPart ε (c • A) = c • noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `compactPart` is idempotent. -/
@[simp] theorem compactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (compactPart ε A) = compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- `noncompactPart` is idempotent. -/
@[simp] theorem noncompactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (noncompactPart ε A) = noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The compact part of a noncompact part vanishes. -/
@[simp] theorem compactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (noncompactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The noncompact part of a compact part vanishes. -/
@[simp] theorem noncompactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (compactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- A matrix is its own compact part exactly when its entries between indices of different signs
vanish. -/
theorem compactPart_eq_self_iff [Zero R] {ε : n → α} {A : Matrix n n R} :
    compactPart ε A = A ↔ ∀ i j, ε i ≠ ε j → A i j = 0 :=
  ⟨fun h i j hij ↦ by rw [← h]; simp [hij], blockDiagonalPart_eq_self⟩

/-- A matrix has zero noncompact part exactly when its entries between indices of different signs
vanish. -/
theorem noncompactPart_eq_zero_iff [Zero R] {ε : n → α} {A : Matrix n n R} :
    noncompactPart ε A = 0 ↔ ∀ i j, ε i ≠ ε j → A i j = 0 :=
  ⟨fun h i j hij ↦ by simpa [hij] using congrFun (congrFun h i) j, fun h ↦ by
    ext i j; by_cases hij : ε i = ε j <;> simp [hij, h]⟩

/-- Relabelling the signs by an injective map does not change the compact part. -/
theorem compactPart_comp {β : Type*} [DecidableEq β] [Zero R] {f : α → β}
    (hf : Function.Injective f) (ε : n → α) (A : Matrix n n R) :
    compactPart (f ∘ ε) A = compactPart ε A := by
  ext i j; simp [hf.eq_iff]

/-- Relabelling the signs by an injective map does not change the noncompact part. -/
theorem noncompactPart_comp {β : Type*} [DecidableEq β] [Zero R] {f : α → β}
    (hf : Function.Injective f) (ε : n → α) (A : Matrix n n R) :
    noncompactPart (f ∘ ε) A = noncompactPart ε A := by
  ext i j; simp [hf.eq_iff]

/-- A diagonal matrix is its own compact part. -/
@[simp] theorem compactPart_diagonal [DecidableEq n] [Zero R] (ε : n → α) (d : n → R) :
    compactPart ε (diagonal d) = diagonal d :=
  compactPart_eq_self_iff.2 fun _ _ h ↦ diagonal_apply_ne d fun hij ↦ h (hij ▸ rfl)

/-- The noncompact part of a diagonal matrix is `0`. -/
@[simp] theorem noncompactPart_diagonal [DecidableEq n] [Zero R] (ε : n → α) (d : n → R) :
    noncompactPart ε (diagonal d) = 0 :=
  noncompactPart_eq_zero_iff.2 fun _ _ h ↦ diagonal_apply_ne d fun hij ↦ h (hij ▸ rfl)

/-- Over a commutative semiring, the compact part of `A` for labels `d` commutes with
`diagonal d`. -/
theorem commute_diagonal_compactPart [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocCommSemiring R] [DecidableEq R] (d : n → R) (A : Matrix n n R) :
    Commute (diagonal d) (compactPart d A) :=
  TauCeti.commute_diagonal_of_apply_eq_zero fun i j h ↦ by simp [h]

/-- Over a commutative semiring with cancellation by nonzero elements, a matrix commutes with
`diagonal d` exactly when it is its own compact part for the labels `d`. -/
theorem commute_diagonal_iff_compactPart_eq [Fintype n] [DecidableEq n]
    [NonUnitalNonAssocCommSemiring R] [DecidableEq R] [IsLeftCancelMulZero R] {d : n → R}
    {A : Matrix n n R} : Commute (diagonal d) A ↔ compactPart d A = A := by
  rw [TauCeti.commute_diagonal_iff, compactPart_eq_self_iff]

/-- Left multiplication by a block-diagonal matrix (`compactPart ε K = K`) commutes with
`compactPart ε`. -/
theorem compactPart_mul_of_compactPart_eq_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    compactPart ε (K * A) = K * compactPart ε A := by
  simp only [compactPart_eq_blockDiagonalPart] at hK ⊢
  exact blockDiagonalPart_mul_of_blockDiagonalPart_eq_left hK A

/-- Left multiplication by a block-diagonal matrix (`compactPart ε K = K`) commutes with
`noncompactPart ε`. -/
theorem noncompactPart_mul_of_compactPart_eq_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    noncompactPart ε (K * A) = K * noncompactPart ε A := by
  ext i j
  rw [noncompactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]

/-- Right multiplication by a block-diagonal matrix (`compactPart ε K = K`) commutes with
`compactPart ε`. -/
theorem compactPart_mul_of_compactPart_eq_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    compactPart ε (A * K) = compactPart ε A * K := by
  simp only [compactPart_eq_blockDiagonalPart] at hK ⊢
  exact blockDiagonalPart_mul_of_blockDiagonalPart_eq_right hK A

/-- Right multiplication by a block-diagonal matrix (`compactPart ε K = K`) commutes with
`noncompactPart ε`. -/
theorem noncompactPart_mul_of_compactPart_eq_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    noncompactPart ε (A * K) = noncompactPart ε A * K := by
  ext i j
  rw [noncompactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]

/-- If `K - 1` is supported on the block `σ(m) × σ(m)` and `ε` is constant on `σ(m)`, then the
noncompact part of `K` is zero. -/
theorem noncompactPart_eq_zero_of_sub_one_eq_submatrix_one_mul {m : Type*} [Fintype m]
    [DecidableEq n] [NonAssocRing R] {ε : n → α} {σ : m → n} {c : α} (hσ : ∀ x, ε (σ x) = c)
    {M : Matrix m m R} {K : Matrix n n R}
    (hK : K - 1 = (1 : Matrix n n R).submatrix id σ * (M * (1 : Matrix n n R).submatrix σ id)) :
    noncompactPart ε K = 0 := by
  ext i j
  rw [noncompactPart_apply]
  split_ifs with hij
  · -- `i` and `j` have different signs, so they are not both of the form `σ x`
    refine apply_eq_zero_of_sub_one_eq_submatrix_one_mul hK (fun h ↦ hij (by rw [h])) ?_
    by_contra! h
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := h
    exact hij (by rw [hσ, hσ])
  · rfl

/-- Conjugation by `J = diagonal (fun i ↦ (ε i : R))` fixes the compact part. -/
@[simp] theorem compactPart_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n] [NonAssocRing R]
    (ε : n → ℤˣ) (A : Matrix n n R) :
    compactPart ε (diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))) =
      compactPart ε A := by
  ext i j
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj]

/-- Conjugation by `J = diagonal (fun i ↦ (ε i : R))` negates the noncompact part. -/
@[simp] theorem noncompactPart_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n]
    [NonAssocRing R] (ε : n → ℤˣ) (A : Matrix n n R) :
    noncompactPart ε (diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))) =
      -noncompactPart ε A := by
  ext i j
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj]

/-- **The compact part for signs.** Conjugation by `J = diagonal (fun i ↦ (ε i : R))` changes the
sign of the entries between indices of different signs, so `A + J A J = 2 • compactPart ε A`. -/
theorem add_diagonal_mul_mul_diagonal_eq_two_smul_compactPart [Fintype n] [DecidableEq n]
    [NonAssocRing R] (ε : n → ℤˣ) (A : Matrix n n R) :
    A + diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R)) =
      (2 : R) • compactPart ε A := by
  ext i j
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, compactPart_apply,
    smul_eq_mul]
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj, two_mul]

/-- For signs `ε` over a division ring of characteristic not `2`, the compact part of `A` is
`(A + J A J) / 2` for `J = diagonal (fun i ↦ (ε i : R))`. -/
theorem compactPart_eq_inv_two_smul [Fintype n] [DecidableEq n] [DivisionRing R]
    [NeZero (2 : R)] (ε : n → ℤˣ) (A : Matrix n n R) :
    compactPart ε A =
      (2 : R)⁻¹ • (A + diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))) := by
  rw [add_diagonal_mul_mul_diagonal_eq_two_smul_compactPart, smul_smul,
    inv_mul_cancel₀ (NeZero.ne 2), one_smul]

/-- Subtracting the conjugate by the diagonal sign matrix leaves twice the noncompact part. -/
theorem sub_diagonal_mul_mul_diagonal_eq_two_nsmul_noncompactPart [Fintype n] [DecidableEq n]
    [NonAssocRing R] (A : Matrix n n R) (ε : n → ℤˣ) :
    A - diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R)) =
      (2 : ℕ) • noncompactPart ε A := by
  let J := diagonal (fun i ↦ (ε i : R))
  have hconj : J * A * J = compactPart ε A - noncompactPart ε A := by
    calc
      _ = compactPart ε (J * A * J) + noncompactPart ε (J * A * J) :=
        (compactPart_add_noncompactPart _ _).symm
      _ = _ := by
        dsimp only [J]
        rw [compactPart_diagonal_mul_mul_diagonal, noncompactPart_diagonal_mul_mul_diagonal,
          sub_eq_add_neg]
  rw [hconj, two_nsmul]
  nth_rw 1 [← compactPart_add_noncompactPart ε A]
  rw [sub_sub_eq_add_sub, add_assoc, add_comm (compactPart ε A), add_sub_cancel_right]

/-- If `A` preserves `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`), then `J * Aᴴ * J` is a
left inverse of `A`. -/
theorem diagonal_mul_conjTranspose_mul_diagonal_mul_self [Fintype n] [DecidableEq n] [Ring R]
    [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    diagonal (fun i ↦ (ε i : R)) * Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA,
    TauCeti.diagonal_intCast_units_mul_self]

/-- For `A` preserving `J = diagonal (fun i ↦ (ε i : R))` (`Aᴴ * J * A = J`),
`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`. -/
theorem conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq
    [Fintype n] [DecidableEq n] [Ring R] [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    (compactPart ε A)ᴴ * compactPart ε A =
      1 + (noncompactPart ε A)ᴴ * noncompactPart ε A := by
  -- Each sign squares to one, so it cancels when it appears twice in a product.
  have hsq (u : ℤˣ) : ((u : ℤ) : R) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.isUnit_mul_self u.isUnit, Int.cast_one]
  have hcancel (u : ℤˣ) (a b : R) : a * (u : ℤ) * b * (u : ℤ) = a * b := by
    rw [mul_assoc a, (Int.cast_commute (u : ℤ) b).eq, mul_assoc, mul_assoc, hsq, mul_one]
  ext i j
  by_cases hij : ε i = ε j
  · -- Multiply the `(i, j)` entry of `hA` by `ε j`: the summand for `k` becomes the compact term
    -- when `ε k = ε j` and minus the noncompact term when `ε k = -ε j`.
    have hmul := congrArg (· * (ε j : R)) (congrFun (congrFun hA i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hij, hsq] at hmul
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ε k = ε j
    · simp [hij, hk, hcancel]
    · simp [hij, Int.units_ne_iff_eq_neg.1 hk, hcancel]
  · have hne : i ≠ j := fun h ↦ hij (congrArg ε h)
    have hL : ((compactPart ε A)ᴴ * compactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, compactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : ε k = ε i <;> simp [hk, hij]
    -- No sign differs from both of the two distinct signs `ε i` and `ε j`.
    have hR : ((noncompactPart ε A)ᴴ * noncompactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, noncompactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : ε k = ε i
      · simp [hki]
      by_cases hkj : ε k = ε j
      · simp [hkj]
      exact absurd (neg_injective ((Int.units_ne_iff_eq_neg.1 hki).symm.trans
        (Int.units_ne_iff_eq_neg.1 hkj))) hij
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add, hL, hR]

end Matrix
