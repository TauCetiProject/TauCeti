/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Filter.AtTopBot.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Analysis.Matrix.FiniteCompression
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Infinite determinants with absolutely summable entries

Let `B` be a square matrix over a complete seminormed commutative ring (for instance `ℂ`, or a
commutative Banach algebra of functions), indexed by an arbitrary type `ι`, whose entries are
absolutely summable: `∑_{i, j} ‖B i j‖ < ∞`. Its principal minors form a summable
family, and the determinants of `1 + B` on the finite sets of indices converge, along the
filter of finite sets ordered by inclusion, to the sum of all principal minors of `B`, the empty
minor counting `1`. In particular, for `ι = ℤ`, the determinants of `1 + B` on `[-N, N]²`
converge as `N → ∞` (Whittaker–Watson §§2.8–2.82; the infinite determinants of Hill's method).

The proof bounds each nonempty principal minor by the product of the row sums
`r i = ∑_j ‖B i j‖` (Hadamard's bound `Matrix.norm_det_le_prod_sum_norm_of_nonempty`), and the
sum of these products over the subsets of a finite set by `exp (∑_i r i)`. The finite expansion
of `det (1 + B_S)` into the principal minors supported in `S` is read off from the coefficients
of `det (1 - X B_S)` (`TauCeti.coeff_charpolyRev_finiteCompression`).

## Main results

* `Matrix.summable_principalMinor_of_summable_norm`: the principal minors of a matrix with
  absolutely summable entries form a summable family.
* `Matrix.det_one_add_submatrix_eq_sum_principalMinor`: for a finite set `S` of indices,
  `det (1 + B_S)` is the sum of the principal minors of `B` on the subsets of `S`.
* `Matrix.tendsto_det_one_add_submatrix_of_summable_norm`: the determinants `det (1 + B_S)`
  converge along the finite sets `S` to the sum of all principal minors.
* `TauCeti.tendsto_det_one_add_of_summable`: for `B` indexed by `ℤ × ℤ`, the determinants of
  `1 + B` on `[-N, N]²` converge, and the limit is the sum of all principal minors of `B`.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, 1927, §§2.8–2.82, pp. 36–38.

The first three results are adapted from `DLMFMathlib/Analysis/Matrix/InfiniteDeterminant.lean`
in B. Braams' lean-DLMF (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Finset Filter Topology

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

/-- **Summability of principal minors.** Over a complete seminormed commutative ring, if the
entries of a matrix `A` are absolutely summable, then its principal minors `A.principalMinor s`,
indexed by the finite sets `s` of indices, form a summable family. -/
theorem summable_principalMinor_of_summable_norm [SeminormedCommRing R] [CompleteSpace R]
    (A : Matrix ι ι R) (hA : Summable fun ij : ι × ι ↦ ‖A ij.1 ij.2‖) :
    Summable fun s : Finset ι ↦ A.principalMinor s := by
  let r : ι → ℝ := fun i ↦ ∑' j, ‖A i j‖
  have hr₀ (i : ι) : 0 ≤ r i := tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨hrow, hr⟩ := (summable_prod_of_nonneg fun ij ↦ norm_nonneg (A ij.1 ij.2)).mp hA
  -- Hadamard's bound: a nonempty principal minor is at most the product of the row sums.
  have hbound (s : Finset ι) (hs : s.Nonempty) : ‖A.principalMinor s‖ ≤ ∏ i ∈ s, r i := by
    have : Nonempty s := hs.to_subtype
    rw [principalMinor_def]
    refine (norm_det_le_prod_sum_norm_of_nonempty _).trans ?_
    rw [← prod_coe_sort s r]
    refine prod_le_prod₀ (fun i _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    simp only [submatrix_apply]
    rw [sum_coe_sort s fun j ↦ ‖A i j‖]
    exact (hrow i).sum_le_tsum s fun _ _ ↦ norm_nonneg _
  -- The products of row sums over the subsets of a finite set sum to at most `exp (∑ r)`.
  have hprod : Summable fun s : Finset ι ↦ ∏ i ∈ s, r i := by
    refine summable_of_sum_le (fun s ↦ prod_nonneg fun i _ ↦ hr₀ i)
      (c := Real.exp (∑' i, r i)) fun U ↦ ?_
    calc ∑ s ∈ U, ∏ i ∈ s, r i ≤ ∑ s ∈ (U.biUnion id).powerset, ∏ i ∈ s, r i :=
          sum_le_sum_of_subset_of_nonneg
            (fun s hs ↦ mem_powerset.mpr fun i hi ↦ mem_biUnion.mpr ⟨s, hs, hi⟩)
            fun s _ _ ↦ prod_nonneg fun i _ ↦ hr₀ i
      _ = ∏ i ∈ U.biUnion id, (1 + r i) := (prod_one_add _).symm
      _ ≤ ∏ i ∈ U.biUnion id, Real.exp (r i) :=
          prod_le_prod₀ (fun i _ ↦ by linarith [hr₀ i])
            fun i _ ↦ by linarith [Real.add_one_le_exp (r i)]
      _ = Real.exp (∑ i ∈ U.biUnion id, r i) := (Real.exp_sum _ r).symm
      _ ≤ Real.exp (∑' i, r i) := Real.exp_le_exp.mpr (hr.sum_le_tsum _ fun _ _ ↦ hr₀ _)
  -- The bound fails at most for the empty minor.
  refine hprod.of_norm_bounded_eventually <| eventually_cofinite.2 <|
    (Set.finite_singleton ∅).subset fun s hs ↦ ?_
  by_contra h
  exact hs (hbound s (ne_empty_iff_nonempty.1 h))

/-- **Finite principal-minor expansion.** For a finite set `S` of indices, the determinant of
`1 + A_S`, where `A_S` is the restriction of `A` to the rows and columns in `S`, is the sum of the
principal minors of `A` on the subsets of `S` (the empty minor being `1`). -/
theorem det_one_add_submatrix_eq_sum_principalMinor [CommRing R] (A : Matrix ι ι R)
    (S : Finset ι) :
    (1 + A.submatrix (Subtype.val : S → ι) Subtype.val).det =
      ∑ s ∈ S.powerset, A.principalMinor s := by
  set M := A.submatrix (Subtype.val : S → ι) Subtype.val
  have hdeg : M.charpolyRev.natDegree < S.card + 1 :=
    (natDegree_charpolyRev_le M).trans_lt (by simp)
  calc (1 + M).det = M.charpolyRev.eval (-1) := by
        rw [eval_charpolyRev_eq_det_one_sub_smul, neg_smul, one_smul, sub_neg_eq_add]
    _ = ∑ k ∈ range (S.card + 1), M.charpolyRev.coeff k * (-1) ^ k :=
        Polynomial.eval_eq_sum_range' hdeg (-1)
    _ = ∑ k ∈ range (S.card + 1), ∑ s ∈ S.powersetCard k, A.principalMinor s :=
        sum_congr rfl fun k _ ↦ by
          rw [TauCeti.coeff_charpolyRev_finiteCompression, mul_right_comm, ← mul_pow,
            neg_one_mul, neg_neg, one_pow, one_mul]
    _ = ∑ s ∈ S.powerset, A.principalMinor s := (sum_powerset S _).symm

/-- **Infinite determinants.** Over a complete seminormed commutative ring, if the entries of `A`
are absolutely summable, then the determinants of `1 + A_S` on the finite sets `S` of indices
converge, along the finite sets ordered by inclusion, to the sum of all principal minors of
`A`. -/
theorem tendsto_det_one_add_submatrix_of_summable_norm [SeminormedCommRing R] [CompleteSpace R]
    (A : Matrix ι ι R) (hA : Summable fun ij : ι × ι ↦ ‖A ij.1 ij.2‖) :
    Tendsto (fun S : Finset ι ↦ (1 + A.submatrix (Subtype.val : S → ι) Subtype.val).det)
      atTop (𝓝 (∑' s : Finset ι, A.principalMinor s)) := by
  have h := (summable_principalMinor_of_summable_norm A hA).hasSum.comp
    tendsto_finset_powerset_atTop_atTop
  simpa only [Function.comp_def, det_one_add_submatrix_eq_sum_principalMinor] using h

end Matrix

namespace TauCeti

/-- **Infinite determinants indexed by `ℤ`.** Over a complete seminormed commutative ring, if
`∑_{m, n ∈ ℤ} ‖B m n‖ < ∞`, then the determinants of `1 + B` restricted to `[-N, N]²` converge as
`N → ∞`, and the limit is the sum of all principal minors of `B`, the empty minor counting
`1`. -/
theorem tendsto_det_one_add_of_summable {R : Type*} [SeminormedCommRing R] [CompleteSpace R]
    (B : ℤ → ℤ → R) (hB : Summable fun p : ℤ × ℤ ↦ ‖B p.1 p.2‖) :
    ∃ D : R, Tendsto (fun N : ℕ ↦ Matrix.det (Matrix.of fun i j : Finset.Icc (-(N : ℤ)) N ↦
        (if i = j then 1 else 0) + B i j)) atTop (𝓝 D) ∧
      HasSum (fun s : Finset ℤ ↦ Matrix.det (Matrix.of fun i j : s ↦ B i j)) D := by
  have hminor (s : Finset ℤ) :
      (Matrix.of B).principalMinor s = Matrix.det (Matrix.of fun i j : s ↦ B i j) := by
    rw [Matrix.principalMinor_def]
    -- The restriction `(of B).submatrix val val` is `of fun i j ↦ B i j` by definition.
    congr 1
  refine ⟨∑' s : Finset ℤ, (Matrix.of B).principalMinor s, ?_, ?_⟩
  · convert (Matrix.tendsto_det_one_add_submatrix_of_summable_norm (Matrix.of B) hB).comp
      Finset.tendsto_Icc_neg using 2 with N
    -- `1 + (of B)_S` has the entries `(if i = j then 1 else 0) + B i j` by definition.
    congr 1
  · simpa only [hminor] using
      (Matrix.summable_principalMinor_of_summable_norm (Matrix.of B) hB).hasSum

end TauCeti
