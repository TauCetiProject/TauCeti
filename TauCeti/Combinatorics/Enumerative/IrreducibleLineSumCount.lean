/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Combinatorics.Enumerative.MarginMatrix
public import TauCeti.Data.Matrix.LineSum.Component
import TauCeti.Data.Matrix.LineSum.PermMatrix
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Counting irreducible matrices with constant line sums

An `n × n` matrix of natural numbers with all row and column sums equal to `r` is irreducible when
no proper submatrix has the same line sums, that is, when the whole matrix is an irreducible
component in the sense of `Matrix.IsIrreducibleLineSumComponent`. Let `f_r(n)` be the number of
these matrices. Every matrix with constant line sums `r ≠ 0` splits into irreducible ones, so the
numbers `f_r(n)` determine the number of all such matrices.

For `r = 2` the irreducible matrices are the sums `P_σ + P_τ` of two permutation matrices such that
`σ⁻¹ * τ` is a single cycle on all the rows. There are `n! (n - 1)!` such pairs `(σ, τ)`, and for
`n ≥ 2` each matrix comes from two of them. So `2 f_2(n) = n! (n - 1)!`.

## Main definitions

* `TauCeti.irreducibleLineSumCount r n`: the number `f_r(n)` of irreducible `n × n` matrices of
  natural numbers with line sum `r`.

## Main results

* `TauCeti.natCard_isIrreducibleLineSumComponent_univ`: the count for matrices with rows and columns
  labelled by any two types with `n` elements.
* `TauCeti.two_mul_irreducibleLineSumCount_two`: `2 f_2(n) = n! (n - 1)!` for `n ≥ 2`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, §5.5, Proposition 5.5.8 and
  the discussion preceding Proposition 5.5.10.
* The definition is adapted from `numIrreducible` in `EnumerativeCombinatorics/Definitions.lean`,
  and the count for line sum two from `two_mul_numIrreducible_two` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumTwo.lean`, of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

open Finset Equiv Matrix

open scoped Nat

namespace TauCeti

/-- The number `f_r(n)` of **irreducible matrices with line sum `r`**: the `n × n` matrices of
natural numbers that have all row and column sums equal to `r` and contain no proper submatrix with
this property. -/
noncomputable def irreducibleLineSumCount (r n : ℕ) : ℕ :=
  Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.IsIrreducibleLineSumComponent r univ univ}

/-- The defining formula of `irreducibleLineSumCount`. -/
theorem irreducibleLineSumCount_def (r n : ℕ) :
    irreducibleLineSumCount r n =
      Nat.card {A : Matrix (Fin n) (Fin n) ℕ // A.IsIrreducibleLineSumComponent r univ univ} :=
  (rfl)

/-- The irreducible matrices with line sum `r` whose rows and columns are labelled by two types with
`n` elements are as many as those of size `n`. -/
theorem natCard_isIrreducibleLineSumComponent_univ {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ}
    (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n) (r : ℕ) :
    Nat.card {A : Matrix ι κ ℕ // A.IsIrreducibleLineSumComponent r univ univ} =
      irreducibleLineSumCount r n := by
  let e := Fintype.equivFinOfCardEq hι
  let f := Fintype.equivFinOfCardEq hκ
  refine Nat.card_congr ((Matrix.reindex e f).subtypeEquiv fun A => ?_)
  have h := isIrreducibleLineSumComponent_submatrix (A := A) (r := r) (S := univ) (T := univ)
    e.symm.toEmbedding f.symm.toEmbedding
  rw [map_univ_equiv, map_univ_equiv] at h
  exact h.symm

open scoped Classical in
/-- `f_r(n)` as the number of irreducible elements of the finite set of `n × n` matrices with all
row and column sums equal to `r`. -/
theorem irreducibleLineSumCount_eq_card_filter (r n : ℕ) :
    irreducibleLineSumCount r n =
      #{A ∈ marginMatrices (fun _ : Fin n => r) (fun _ : Fin n => r) |
        A.IsIrreducibleLineSumComponent r univ univ} := by
  rw [irreducibleLineSumCount_def]
  refine Nat.subtype_card _ fun A => ?_
  rw [mem_filter, mem_marginMatrices, and_iff_right_iff_imp]
  exact fun h => (hasMarginals_def _ _ _).2 ⟨fun i => h.isLineSumComponent.sum_row i (mem_univ i),
    fun j => h.isLineSumComponent.sum_col j (mem_univ j)⟩

/-- The empty matrix is not irreducible: `f_r(0) = 0`. -/
@[simp]
theorem irreducibleLineSumCount_zero_right (r : ℕ) : irreducibleLineSumCount r 0 = 0 := by
  rw [irreducibleLineSumCount_def, Nat.card_eq_zero]
  exact .inl ⟨fun A => not_nonempty_empty A.property.isLineSumComponent.nonempty_left⟩

/-- The only irreducible matrix of size one with line sum `r` is `(r)`: `f_r(1) = 1`. -/
@[simp]
theorem irreducibleLineSumCount_one_right (r : ℕ) : irreducibleLineSumCount r 1 = 1 := by
  rw [irreducibleLineSumCount_def, Nat.card_eq_one_iff_unique]
  simp only [univ_unique, isIrreducibleLineSumComponent_singleton_iff]
  exact ⟨⟨fun A B => Subtype.ext <| Matrix.ext fun i j => by
    rw [Subsingleton.elim i default, Subsingleton.elim j default, A.property, B.property]⟩,
      ⟨of fun _ _ => r, rfl⟩⟩

open scoped Classical in
/-- For `n ≠ 0` there are `n! (n - 1)!` pairs `(σ, τ)` of permutations of `Fin n` such that
`σ⁻¹ * τ` is a single cycle on all of `Fin n`. -/
private theorem card_filter_isCycleOn_inv_mul {n : ℕ} (hn : n ≠ 0) :
    #{p : Perm (Fin n) × Perm (Fin n) | (p.1⁻¹ * p.2).IsCycleOn Set.univ} = n ! * (n - 1)! := by
  have : NeZero n := ⟨hn⟩
  have hcycle : #{ρ : Perm (Fin n) | ρ.IsCycleOn Set.univ} = (n - 1)! := by
    rw [← card_partition_parts_indiscrete_fin]
    refine (Nat.subtype_card _ fun ρ => ?_).symm
    rw [mem_filter_univ, ← Perm.fullCycleType_def, Nat.Partition.indiscrete_parts hn,
      Perm.fullCycleType_eq_singleton_iff, Fintype.card_fin, and_iff_left rfl]
    exact ⟨fun h => ⟨0, fun y => h.2 (Set.mem_univ _) (Set.mem_univ y)⟩,
      fun ⟨x, hx⟩ => ⟨Set.bijOn_univ.2 ρ.bijective, fun y _ z _ => (hx y).symm.trans (hx z)⟩⟩
  have hperm : #(univ : Finset (Perm (Fin n))) = n ! := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hperm, ← hcycle, ← card_product]
  exact card_nbij' (fun p => (p.1, p.1⁻¹ * p.2)) (fun p => (p.1, p.1 * p.2))
    (fun p hp => by simpa using hp) (fun p hp => by simpa using hp)
    (fun p _ => by simp) (fun p _ => by simp)

/-- **The number of irreducible matrices with line sum two**: `2 f_2(n) = n! (n - 1)!` for
`n ≥ 2`. For `n ≤ 1` this fails, since `f_2(0) = 0` and `f_2(1) = 1`. -/
theorem two_mul_irreducibleLineSumCount_two {n : ℕ} (hn : 2 ≤ n) :
    2 * irreducibleLineSumCount 2 n = n ! * (n - 1)! := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have hirr (σ τ : Perm (Fin n)) : (σ.permMatrix ℕ + τ.permMatrix ℕ).IsIrreducibleLineSumComponent 2
      univ univ ↔ (σ⁻¹ * τ).IsCycleOn Set.univ :=
    isIrreducibleLineSumComponent_permMatrix_add_permMatrix_univ_iff.trans
      (and_iff_right inferInstance)
  rw [← card_filter_isCycleOn_inv_mul (by omega), irreducibleLineSumCount_eq_card_filter, mul_comm]
  -- Each irreducible matrix comes from exactly the two pairs `(σ, τ)` and `(τ, σ)`.
  refine ((card_eq_sum_card_fiberwise (f := fun p => p.1.permMatrix ℕ + p.2.permMatrix ℕ)
    fun p hp => ?_).trans (sum_const_nat fun A hA => ?_)).symm
  · exact mem_filter.2 ⟨mem_marginMatrices.2 hasMarginals_permMatrix_add_permMatrix,
      (hirr _ _).2 (mem_filter.1 hp).2⟩
  · obtain ⟨hA, hAirr⟩ := mem_filter.1 hA
    obtain ⟨σ, τ, rfl⟩ := hasMarginals_two_iff_exists_eq_permMatrix_add_permMatrix.1
      (mem_marginMatrices.1 hA)
    have hστ := (hirr _ _).1 hAirr
    have hne : σ ≠ τ := by
      rintro rfl
      rw [inv_mul_cancel, Perm.isCycleOn_one] at hστ
      exact Set.not_subsingleton_iff.2 Set.nontrivial_univ hστ
    rw [card_eq_two]
    refine ⟨(σ, τ), (τ, σ), by simp [hne], ?_⟩
    ext ⟨σ', τ'⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq, ← hirr]
    rw [and_iff_right_of_imp fun h => h ▸ hAirr, eq_comm, hστ.permMatrix_add_permMatrix_eq_iff,
      eq_comm, Sym2.eq_iff]

end TauCeti
