/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LatticePoint.Diophantine.Cone
public import TauCeti.Combinatorics.Enumerative.MagicSquare.Basic
public import TauCeti.Data.Matrix.Basic
import TauCeti.Algebra.BigOperators.Sym
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Matrix.Marginals

/-!
# Magic squares as the solutions of a linear Diophantine system

A square matrix `A` of natural numbers is a magic square exactly when every row sum is equal to
every column sum. These are homogeneous linear equations with integer coefficients in the entries of
`A`, so the magic squares of a given size are the natural solutions of a linear Diophantine system,
and the results on the monoids `Matrix.solutionMonoid` and the cones `Matrix.solutionCone` apply to
them.

The entries of a symmetric matrix are a function of the unordered pair of the indices. So symmetric
magic squares are the natural solutions of a system whose unknowns are indexed by `Sym2 ι`: for each
`i` the sum of the unknowns over the pairs that contain `i` is the row sum, and the equations say
that these sums are all equal.

For matrices of size `n ≥ 1` the cones of the real solutions with nonnegative entries have dimension
`(n - 1) ^ 2 + 1` and `n.choose 2 + 1`. In Stanley's theory these numbers are the orders of the pole
at `1` of the generating functions of `H_n(r)` and `S_n(r)`, one more than the degree in `r`; those
consequences are not proved in this file.

Both systems have the all-ones matrix as a solution, so by
`Matrix.mem_positiveSolutions_iff_exists_one_add_eq` their solutions with positive entries are the
sums of the all-ones matrix and a solution.

## Main definitions

* `TauCeti.magicSquareSystem ι`, `TauCeti.symmetricMagicSquareSystem ι`: the integer matrices of the
  two systems.
* `TauCeti.magicSquareSystemEquiv ι`, `TauCeti.symmetricMagicSquareSystemEquiv ι`: the isomorphisms
  from their solution monoids onto `TauCeti.magicSquares ι` and `TauCeti.symmetricMagicSquares ι`.

## Main results

* `TauCeti.mem_solutionCone_magicSquareSystem`,
  `TauCeti.mem_solutionCone_symmetricMagicSquareSystem`: the cones of real solutions.
* `TauCeti.finrank_span_solutionCone_magicSquareSystem`: the cone of magic squares of size `n ≥ 1`
  has dimension `(n - 1) ^ 2 + 1`.
* `TauCeti.finrank_span_solutionCone_symmetricMagicSquareSystem`: the cone of symmetric magic
  squares of size `n ≥ 1` has dimension `n.choose 2 + 1`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd edition, §4.6.1.
* R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*, Duke
  Math. J. 40 (1973), 607–632.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/BirkhoffPolytope.lean` computes the dimensions
  `(n - 1) ^ 2` and `n.choose 2` of the spaces of real matrices, and of real symmetric matrices, of
  size `n` with all line sums zero (`finrank_zeroLineSumSubmodule`,
  `finrank_symZeroRowSumSubmodule`). The cones here have one dimension more, for the line sum.
-/

public section

open Finset Matrix Module

namespace TauCeti

variable (ι : Type*) [DecidableEq ι]

/-! ### The two systems -/

/-- The linear system for the magic squares, in the unknowns `x (k, l)` for `k l : ι`: the equation
with index `(i, j)` says that the sum of the row `i` is equal to the sum of the column `j`. -/
def magicSquareSystem : Matrix (ι × ι) (ι × ι) ℤ :=
  of fun p q => (if q.1 = p.1 then 1 else 0) - if q.2 = p.2 then 1 else 0

/-- The linear system for the symmetric magic squares, in the unknowns `x z` for the unordered pairs
`z` of elements of `ι`: the equation with index `(i, j)` says that the sum of the `x z` over the
pairs `z` that contain `i` is equal to the sum over the pairs that contain `j`. -/
def symmetricMagicSquareSystem : Matrix (ι × ι) (Sym2 ι) ℤ :=
  of fun p z => (if p.1 ∈ z then 1 else 0) - if p.2 ∈ z then 1 else 0

variable {ι}

@[simp]
theorem magicSquareSystem_apply (i j k l : ι) :
    magicSquareSystem ι (i, j) (k, l) = (if k = i then 1 else 0) - if l = j then 1 else 0 :=
  (rfl)

@[simp]
theorem symmetricMagicSquareSystem_apply (i j : ι) (z : Sym2 ι) :
    symmetricMagicSquareSystem ι (i, j) z = (if i ∈ z then 1 else 0) - if j ∈ z then 1 else 0 :=
  (rfl)

variable [Fintype ι] {R : Type*} [NonAssocRing R]

/-- The equation with index `(i, j)` of the system for the magic squares, over any ring, compares
the sum of the row `i` with the sum of the column `j`. -/
@[simp]
theorem map_intCast_magicSquareSystem_mulVec_apply (x : ι × ι → R) (i j : ι) :
    ((magicSquareSystem ι).map (Int.cast : ℤ → R) *ᵥ x) (i, j) =
      ∑ l, x (i, l) - ∑ k, x (k, j) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, sub_mul, sum_sub_distrib]

/-- The equation with index `(i, j)` of the system for the symmetric magic squares, over any ring,
compares the sums of the rows `i` and `j` of the symmetric matrix with entries `x s(i, j)`. -/
@[simp]
theorem map_intCast_symmetricMagicSquareSystem_mulVec_apply (x : Sym2 ι → R) (i j : ι) :
    ((symmetricMagicSquareSystem ι).map (Int.cast : ℤ → R) *ᵥ x) (i, j) =
      ∑ k, x s(i, k) - ∑ k, x s(j, k) := by
  have h (k : ι) : ∑ z with k ∈ z, x z = ∑ l, x s(k, l) := by
    rw [← sum_sym2_filter_mem (mem_univ k), sym2_univ]
  simp [mulVec, dotProduct, sub_mul, sum_sub_distrib, ← sum_filter, h]

/-- A vector over a ring solves the system for the magic squares exactly when the matrix of its
entries has all row and column sums equal to one element. -/
theorem map_intCast_magicSquareSystem_mulVec_eq_zero_iff {x : ι × ι → R} :
    (magicSquareSystem ι).map (Int.cast : ℤ → R) *ᵥ x = 0 ↔
      ∃ r, (of fun i j => x (i, j)).HasMarginals (fun _ => r) fun _ => r := by
  simp only [exists_hasMarginals_const_iff, funext_iff, Prod.forall,
    map_intCast_magicSquareSystem_mulVec_apply, Pi.zero_apply, sub_eq_zero, of_apply]

/-- A vector over a ring solves the system for the symmetric magic squares exactly when all row sums
of the symmetric matrix with entries `x s(i, j)` are equal to one element. -/
theorem map_intCast_symmetricMagicSquareSystem_mulVec_eq_zero_iff {x : Sym2 ι → R} :
    (symmetricMagicSquareSystem ι).map (Int.cast : ℤ → R) *ᵥ x = 0 ↔
      ∃ r, ∀ i, ∑ j, x s(i, j) = r := by
  rw [← Function.isConst_iff_exists_forall_eq, Function.isConst_iff]
  simp only [funext_iff, Prod.forall, map_intCast_symmetricMagicSquareSystem_mulVec_apply,
    Pi.zero_apply, sub_eq_zero]

/-- The equation with index `(i, j)` of the system for the magic squares compares the sum of the row
`i` with the sum of the column `j`. -/
@[simp]
theorem magicSquareSystem_mulVec_apply (x : ι × ι → ℤ) (i j : ι) :
    (magicSquareSystem ι *ᵥ x) (i, j) = ∑ l, x (i, l) - ∑ k, x (k, j) := by
  rw [← map_intCast_magicSquareSystem_mulVec_apply,
    (funext fun _ => Int.cast_id : (Int.cast : ℤ → ℤ) = id), Matrix.map_id]

/-- The equation with index `(i, j)` of the system for the symmetric magic squares compares the sums
of the rows `i` and `j` of the symmetric matrix with entries `x s(i, j)`. -/
@[simp]
theorem symmetricMagicSquareSystem_mulVec_apply (x : Sym2 ι → ℤ) (i j : ι) :
    (symmetricMagicSquareSystem ι *ᵥ x) (i, j) = ∑ k, x s(i, k) - ∑ k, x s(j, k) := by
  rw [← map_intCast_symmetricMagicSquareSystem_mulVec_apply,
    (funext fun _ => Int.cast_id : (Int.cast : ℤ → ℤ) = id), Matrix.map_id]

/-! ### The natural solutions -/

/-- A vector of natural numbers solves the system for the magic squares exactly when it is the
vector of the entries of a magic square. -/
@[simp high]
theorem mem_solutionMonoid_magicSquareSystem {α : ι × ι → ℕ} :
    α ∈ (magicSquareSystem ι).solutionMonoid ↔ (of fun i j => α (i, j)) ∈ magicSquares ι := by
  rw [mem_magicSquares, exists_hasMarginals_const_iff, mem_solutionMonoid]
  simp only [funext_iff, Prod.forall, magicSquareSystem_mulVec_apply, Pi.zero_apply,
    sub_eq_zero, of_apply]
  norm_cast

/-- A vector of natural numbers solves the system for the symmetric magic squares exactly when its
coordinates are the entries of a symmetric magic square. -/
@[simp high]
theorem mem_solutionMonoid_symmetricMagicSquareSystem {α : Sym2 ι → ℕ} :
    α ∈ (symmetricMagicSquareSystem ι).solutionMonoid ↔
      (of fun i j => α s(i, j)) ∈ symmetricMagicSquares ι := by
  have hsymm : (of fun i j => α s(i, j)).IsSymm := IsSymm.ext fun i j => by simp [Sym2.eq_swap]
  rw [mem_symmetricMagicSquares, and_iff_right hsymm, ← Function.isConst_iff_exists_forall_eq,
    Function.isConst_iff, mem_solutionMonoid]
  simp only [funext_iff, Prod.forall, symmetricMagicSquareSystem_mulVec_apply,
    Pi.zero_apply, sub_eq_zero, of_apply]
  norm_cast

variable (ι)

/-- **Magic squares are the natural solutions of a linear system**: the isomorphism from the
solution monoid of `TauCeti.magicSquareSystem` onto the monoid of magic squares that reads a vector
indexed by `ι × ι` as a matrix. -/
def magicSquareSystemEquiv : (magicSquareSystem ι).solutionMonoid ≃+ magicSquares ι where
  toEquiv := (curryMatrixLinearEquiv ℕ ι ι).toEquiv.subtypeEquiv fun α =>
    mem_solutionMonoid_magicSquareSystem.trans <| by
      rw [LinearEquiv.coe_toEquiv, curryMatrixLinearEquiv_apply,
        show Function.curry α = fun i j => α (i, j) from funext₂ (Function.curry_apply α)]
  map_add' α β := Subtype.ext <| (curryMatrixLinearEquiv ℕ ι ι).map_add α.val β.val

/-- **Symmetric magic squares are the natural solutions of a linear system**: the isomorphism from
the solution monoid of `TauCeti.symmetricMagicSquareSystem` onto the monoid of symmetric magic
squares that sends `α` to the matrix with entries `α s(i, j)`. -/
def symmetricMagicSquareSystemEquiv :
    (symmetricMagicSquareSystem ι).solutionMonoid ≃+ symmetricMagicSquares ι where
  toFun α := ⟨of fun i j => α.val s(i, j),
    mem_solutionMonoid_symmetricMagicSquareSystem.1 α.property⟩
  invFun A := ⟨Sym2.lift ⟨A.val, fun i j =>
      (mem_symmetricMagicSquares_iff.1 A.property).1.apply j i⟩,
    mem_solutionMonoid_symmetricMagicSquareSystem.2 A.property⟩
  left_inv α := by
    ext z
    induction z
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {ι}

@[simp]
theorem coe_magicSquareSystemEquiv_apply (α : (magicSquareSystem ι).solutionMonoid) (i j : ι) :
    (magicSquareSystemEquiv ι α : Matrix ι ι ℕ) i j = (α : ι × ι → ℕ) (i, j) := by
  simp [magicSquareSystemEquiv]

@[simp]
theorem coe_magicSquareSystemEquiv_symm_apply (A : magicSquares ι) (p : ι × ι) :
    ((magicSquareSystemEquiv ι).symm A : ι × ι → ℕ) p = (A : Matrix ι ι ℕ) p.1 p.2 := by
  obtain ⟨i, j⟩ := p
  rw [← coe_magicSquareSystemEquiv_apply, AddEquiv.apply_symm_apply]

@[simp]
theorem coe_symmetricMagicSquareSystemEquiv_apply
    (α : (symmetricMagicSquareSystem ι).solutionMonoid) (i j : ι) :
    (symmetricMagicSquareSystemEquiv ι α : Matrix ι ι ℕ) i j = (α : Sym2 ι → ℕ) s(i, j) :=
  (rfl)

@[simp]
theorem coe_symmetricMagicSquareSystemEquiv_symm_apply (A : symmetricMagicSquares ι) (i j : ι) :
    ((symmetricMagicSquareSystemEquiv ι).symm A : Sym2 ι → ℕ) s(i, j) = (A : Matrix ι ι ℕ) i j :=
  (rfl)

/-- A solution of the system for the magic squares is positive exactly when all entries of the
corresponding magic square are positive. -/
theorem mem_positiveSolutions_iff_magicSquareSystemEquiv
    (α : (magicSquareSystem ι).solutionMonoid) :
    (α : ι × ι → ℕ) ∈ (magicSquareSystem ι).positiveSolutions ↔
      ∀ i j, 0 < (magicSquareSystemEquiv ι α : Matrix ι ι ℕ) i j := by
  rw [mem_positiveSolutions, and_iff_right α.property, Prod.forall]
  simp only [coe_magicSquareSystemEquiv_apply]

/-- A solution of the system for the symmetric magic squares is positive exactly when all entries of
the corresponding symmetric magic square are positive. -/
theorem mem_positiveSolutions_iff_symmetricMagicSquareSystemEquiv
    (α : (symmetricMagicSquareSystem ι).solutionMonoid) :
    (α : Sym2 ι → ℕ) ∈ (symmetricMagicSquareSystem ι).positiveSolutions ↔
      ∀ i j, 0 < (symmetricMagicSquareSystemEquiv ι α : Matrix ι ι ℕ) i j := by
  rw [mem_positiveSolutions, and_iff_right α.property, Sym2.forall]
  simp only [coe_symmetricMagicSquareSystemEquiv_apply]

/-- The all-ones vector solves the system for the magic squares: the matrix with all entries `1` is
a magic square. -/
@[simp↓]
theorem one_mem_solutionMonoid_magicSquareSystem :
    1 ∈ (magicSquareSystem ι).solutionMonoid :=
  mem_solutionMonoid_magicSquareSystem.2 <| mem_magicSquares.2 ⟨Fintype.card ι, by simp⟩

/-- The all-ones vector solves the system for the symmetric magic squares. -/
@[simp↓]
theorem one_mem_solutionMonoid_symmetricMagicSquareSystem :
    1 ∈ (symmetricMagicSquareSystem ι).solutionMonoid :=
  mem_solutionMonoid_symmetricMagicSquareSystem.2 <| mem_symmetricMagicSquares.2
    ⟨IsSymm.ext fun _ _ => by simp, Fintype.card ι, by simp⟩

/-! ### The cones of real solutions -/

/-- The cone of the system for the magic squares consists of the real matrices with nonnegative
entries whose row and column sums are all equal to one number. -/
@[simp high]
theorem mem_solutionCone_magicSquareSystem {x : ι × ι → ℝ} :
    x ∈ (magicSquareSystem ι).solutionCone ↔
      0 ≤ x ∧ ∃ r, (of fun i j => x (i, j)).HasMarginals (fun _ => r) fun _ => r := by
  rw [mem_solutionCone, map_intCast_magicSquareSystem_mulVec_eq_zero_iff]

/-- The cone of the system for the symmetric magic squares consists of the real symmetric matrices,
given as functions on unordered pairs, with nonnegative entries and all row sums equal. -/
@[simp high]
theorem mem_solutionCone_symmetricMagicSquareSystem {x : Sym2 ι → ℝ} :
    x ∈ (symmetricMagicSquareSystem ι).solutionCone ↔
      0 ≤ x ∧ ∃ r, ∀ i, ∑ j, x s(i, j) = r := by
  rw [mem_solutionCone, map_intCast_symmetricMagicSquareSystem_mulVec_eq_zero_iff]

variable (ι) [Nonempty ι]

/-- **The dimension of the cone of magic squares** of size `n ≥ 1` is `(n - 1) ^ 2 + 1`. -/
theorem finrank_span_solutionCone_magicSquareSystem :
    finrank ℝ (Submodule.span ℝ ((magicSquareSystem ι).solutionCone : Set (ι × ι → ℝ))) =
      (Fintype.card ι - 1) ^ 2 + 1 := by
  let e : (ι × ι → ℝ) ≃ₗ[ℝ] Matrix ι ι ℝ := curryMatrixLinearEquiv ℝ ι ι
  -- All line sums of a matrix are equal exactly when its marginals are a multiple of `(1, 1)`.
  have hker : LinearMap.ker ((magicSquareSystem ι).map (Int.cast : ℤ → ℝ)).mulVecLin =
      ((ℝ ∙ (1 : (ι → ℝ) × (ι → ℝ))).comap (marginals ι ι ℝ ℝ)).comap e.toLinearMap := by
    ext x
    have h (r : ℝ) : r • (1 : (ι → ℝ) × (ι → ℝ)) = marginals ι ι ℝ ℝ (e x) ↔
        (e x).HasMarginals (fun _ => r) fun _ => r := by
      rw [eq_comm, ← marginals_eq_iff (R := ℝ)]
      simp [Prod.ext_iff, funext_iff]
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      Submodule.mem_span_singleton, h, map_intCast_magicSquareSystem_mulVec_eq_zero_iff]
    simp [e, Function.curry]
  have hrange : (ℝ ∙ (1 : (ι → ℝ) × (ι → ℝ))) ≤ LinearMap.range (marginals ι ι ℝ ℝ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 ⟨(1 : Matrix ι ι ℝ), by
      ext <;> simp [Matrix.one_apply]⟩
  have hpos : (magicSquareSystem ι).positiveSolutions.Nonempty :=
    ⟨1, one_mem_positiveSolutions_iff.2 one_mem_solutionMonoid_magicSquareSystem⟩
  rw [span_solutionCone hpos, hker, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  calc
    _ = finrank ℝ ↥(LinearMap.range (marginals ι ι ℝ ℝ) ⊓ ℝ ∙ 1) +
        finrank ℝ (LinearMap.ker (marginals ι ι ℝ ℝ)) := LinearMap.finrank_comap _ _
    _ = 1 + (Fintype.card ι - 1) * (Fintype.card ι - 1) := by
      rw [inf_eq_right.2 hrange, finrank_span_singleton one_ne_zero, finrank_ker_marginals,
        finrank_self, mul_one]
    _ = (Fintype.card ι - 1) ^ 2 + 1 := by ring

/-- **The dimension of the cone of symmetric magic squares** of size `n ≥ 1` is
`n.choose 2 + 1`. -/
theorem finrank_span_solutionCone_symmetricMagicSquareSystem :
    finrank ℝ (Submodule.span ℝ ((symmetricMagicSquareSystem ι).solutionCone :
      Set (Sym2 ι → ℝ))) = (Fintype.card ι).choose 2 + 1 := by
  have hker : LinearMap.ker ((symmetricMagicSquareSystem ι).map (Int.cast : ℤ → ℝ)).mulVecLin =
      (ℝ ∙ (1 : ι → ℝ)).comap (sym2RowSums ι ℝ ℝ) := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_comap,
      Submodule.mem_span_singleton, map_intCast_symmetricMagicSquareSystem_mulVec_eq_zero_iff]
    simp [funext_iff, eq_comm]
  have hpos : (symmetricMagicSquareSystem ι).positiveSolutions.Nonempty :=
    ⟨1, one_mem_positiveSolutions_iff.2 one_mem_solutionMonoid_symmetricMagicSquareSystem⟩
  rw [span_solutionCone hpos, hker,
    LinearMap.finrank_comap_of_surjective (sym2RowSums_surjective ι ℝ ℝ),
    finrank_span_singleton one_ne_zero, finrank_ker_sym2RowSums, finrank_self, mul_one, add_comm]

end TauCeti
