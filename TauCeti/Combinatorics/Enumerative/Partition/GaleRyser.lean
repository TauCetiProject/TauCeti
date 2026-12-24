/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
public import TauCeti.Data.Fintype.Fiber.Basic
import Mathlib.Data.Finset.Fin
import TauCeti.Combinatorics.Enumerative.GaleRyser

/-!
# The Gale–Ryser theorem

A matrix of zeros and ones has a row sum for each row and a column sum for each column. The
**Gale–Ryser theorem** says that a `0`-`1` matrix whose row sums are the parts of a partition `μ`
and whose column sums are the parts of a partition `ν` of the same number exists exactly when the
conjugate of `μ` dominates `ν` (`Nat.Partition.exists_zeroOne_matrix_iff_conjugate_dominates`).

The number `M_{μν}` of such matrices, with the rows and the columns listed in the order of
decreasing parts, is `Nat.Partition.zeroOneMatrixCount μ ν`. It is the coefficient of the
monomial symmetric function `m_ν` in the elementary symmetric function `e_μ`
(`TauCeti.esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm`), the reason these matrices matter for
symmetric functions; reading each row of such a matrix as a set of letters, as that expansion
does, gives `Nat.Partition.zeroOneMatrixCount_eq_card`. In these terms the theorem reads
`M_{μν} ≠ 0 ↔ μᵗ ⊵ ν` (`Nat.Partition.zeroOneMatrixCount_ne_zero_iff`). Transposing matrices gives
`M_{μν} = M_{νμ}` (`Nat.Partition.zeroOneMatrixCount_comm`), and the indicator matrix of the Young
diagram of `μ` is the only matrix counted by `M_{μμᵗ}`
(`Nat.Partition.zeroOneMatrixCount_conjugate`).

The theorem is derived from the Gale–Ryser theorem for conjugate column sums
(`TauCeti.exists_finset_card_eq_card_filter_mem_iff`). After sorting the rows and the columns into
decreasing order of their sums, column `l` of the matrix is a set of row indices; row `i` of the
diagram of `μ` has one cell for each part of `μᵗ` larger than `i`, so these sets form a family
with row sums the parts of `ν` and column sums the conjugate of `μᵗ`. Its truncated-sum condition
is dominance of `ν` by `μᵗ` (`Nat.Partition.dominates_iff_forall_sum_map_min_le`).

For `M_{μμᵗ} = 1`, the ones of such a matrix in its first `k` columns are at most `min k μᵢ` in the
row of `μᵢ`, and `∑ᵢ min k μᵢ` is the sum of the `k` largest parts of `μᵗ`
(`Nat.Partition.sum_take_sort_conjugate_parts`), so every row bound is attained.

## Main definitions

* `Nat.Partition.zeroOneMatrixCount μ ν`: the number `M_{μν}` of `0`-`1` matrices with row sums
  the parts of `μ` and column sums the parts of `ν`, both in decreasing order.

## Main results

* `Nat.Partition.exists_zeroOne_matrix_iff_conjugate_dominates`: the Gale–Ryser theorem.
* `Nat.Partition.zeroOneMatrixCount_ne_zero_iff`, `Nat.Partition.zeroOneMatrixCount_pos_iff`:
  `M_{μν} ≠ 0` exactly when `μᵗ` dominates `ν`.
* `Nat.Partition.zeroOneMatrixCount_eq_card`: `M_{μν}` counts the families of sets of letters of
  any alphabet, of sizes the parts of `μ`, in which the letters naming the parts of `ν` occur as
  often as those parts are large and the other letters do not occur.
* `Nat.Partition.zeroOneMatrixCount_comm`: `M_{μν} = M_{νμ}`.
* `Nat.Partition.zeroOneMatrixCount_conjugate`: `M_{μμᵗ} = 1`.

## References

* D. Gale, *A theorem on flows in networks*, Pacific J. Math. **7** (1957), 1073–1082.
* H. J. Ryser, *Combinatorial properties of matrices of zeros and ones*, Canad. J. Math. **9**
  (1957), 371–377.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford, 1995,
  Chapter I, Section 6: the matrices `M(e, m)` of transition from `e` to `m` and the Gale–Ryser
  theorem.
-/

public section

namespace Nat.Partition

open Finset

variable {n : ℕ}

/-! ### Column sums in decreasing order -/

/-- If the column sums of a `0`-`1` matrix are the parts of `ν` in decreasing order, then the sum
of the `k` largest parts of `ν` is the number of ones in the first `k` columns. -/
private theorem sum_take_sort_parts_eq_sum_card {r : ℕ} {ν : n.Partition}
    {A : Fin r → Fin ν.parts.card → Bool}
    (hcol : ∀ j, #{i | A i j} = (YoungDiagram.ofPartition ν).rowLen j) (k : ℕ) :
    ((ν.parts.sort (· ≥ ·)).take k).sum = ∑ i, #{j : Fin ν.parts.card | (j : ℕ) < k ∧ A i j} := by
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  -- Only the rows of the diagram contribute, and these are the columns of the matrix.
  have hrange : ∑ j ∈ range k, (YoungDiagram.ofPartition ν).rowLen j =
      ∑ j : Fin ν.parts.card, if (j : ℕ) < k then #{i | A i j} else 0 := by
    simp_rw [hcol]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (YoungDiagram.ofPartition ν).rowLen j
      else 0), ← sum_filter]
    refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm
    · simp only [mem_filter, mem_range] at hj ⊢
      exact hj.2
    · simp only [mem_filter, mem_range, not_and] at hj hj'
      exact YoungDiagram.rowLen_eq_zero_iff.mpr
        ((YoungDiagram.colLen_zero_ofPartition ν).trans_le (not_lt.mp fun h => hj' h hj))
  rw [hrange]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h <;> simp [h]

/-- A `0`-`1` matrix whose column sums are the parts of `ν` can be rearranged, keeping each row
sum, so that the column sums are the parts of `ν` in decreasing order. -/
private theorem exists_card_eq_rowLen {p c : ℕ} {ν : n.Partition} {A : Fin p → Fin c → Bool}
    (hcol : univ.val.map (fun j => #{i | A i j}) = ν.parts) :
    ∃ B : Fin p → Fin ν.parts.card → Bool, (∀ i, #{j | B i j} = #{j | A i j}) ∧
      ∀ j, #{i | B i j} = (YoungDiagram.ofPartition ν).rowLen j := by
  obtain rfl : c = ν.parts.card := by simp [← hcol]
  obtain ⟨σ, hσ⟩ := Function.exists_perm_of_map_univ_eq
    (u := fun j : Fin ν.parts.card => (YoungDiagram.ofPartition ν).rowLen j)
    (v := fun j => #{i | A i j}) (by rw [YoungDiagram.map_univ_rowLen_ofPartition, hcol])
  exact ⟨fun i j => A i (σ j), fun i => card_equiv σ fun j => by simp,
    fun j => congrFun hσ j⟩

/-! ### Reduction to the Gale–Ryser theorem for conjugate column sums -/

/-- **Gale–Ryser for margins in decreasing order.** A `0`-`1` matrix with row sums the parts of
`μ` and column sums the parts of `ν`, both in decreasing order, exists exactly when `μᵗ` dominates
`ν`. The column `l` of such a matrix is a set `S l` of row indices, so the matrix is a family as in
`TauCeti.exists_finset_card_eq_card_filter_mem_iff`, with row sums the parts of `ν` and column
sums the column lengths of the diagram of `μᵗ`. -/
private theorem exists_card_eq_rowLen_iff {μ ν : n.Partition} :
    (∃ B : Fin μ.parts.card → Fin ν.parts.card → Bool,
        (∀ i, #{j | B i j} = (YoungDiagram.ofPartition μ).rowLen i) ∧
          ∀ j, #{i | B i j} = (YoungDiagram.ofPartition ν).rowLen j) ↔
      μ.conjugate.Dominates ν := by
  have key := TauCeti.exists_finset_card_eq_card_filter_mem_iff
    (fun j : Fin μ.conjugate.parts.card => (YoungDiagram.ofPartition μ.conjugate).rowLen j)
    (fun l : Fin ν.parts.card => (YoungDiagram.ofPartition ν).rowLen l)
  have hsum (ξ : n.Partition) :
      ∑ j : Fin ξ.parts.card, (YoungDiagram.ofPartition ξ).rowLen j = n :=
    (YoungDiagram.sum_rowLen_ofPartition ξ id).trans (by rw [Multiset.map_id, ξ.parts_sum])
  simp only [hsum, YoungDiagram.sum_rowLen_ofPartition, card_filter_lt_rowLen_conjugate,
    true_and] at key
  rw [dominates_iff_forall_sum_map_min_le, ← key]
  -- The rows of the diagram of `μ` below its last part are empty.
  have hzero {i : ℕ} (hi : μ.parts.card ≤ i) : (YoungDiagram.ofPartition μ).rowLen i = 0 :=
    YoungDiagram.rowLen_eq_zero_iff.mpr ((YoungDiagram.colLen_zero_ofPartition μ).trans_le hi)
  refine ⟨fun ⟨B, hrow, hcol⟩ => ?_, fun ⟨S, hS, hcol⟩ => ?_⟩
  · refine ⟨fun l => ({i | B i l} : Finset _).map Fin.valEmbedding,
      fun l => by rw [card_map, hcol], fun i => ?_⟩
    rcases lt_or_ge i μ.parts.card with hi | hi
    · rw [← hrow ⟨i, hi⟩]
      refine congrArg card (filter_congr fun l _ => ?_)
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨fun ⟨a, ha, hai⟩ => (Fin.ext hai : a = ⟨i, hi⟩) ▸ ha, fun h => ⟨_, h, rfl⟩⟩
    · rw [hzero hi, Finset.card_eq_zero, filter_eq_empty_iff]
      intro l _ h
      obtain ⟨i', -, rfl⟩ := mem_map.mp h
      exact (not_lt.mpr hi) i'.isLt
  · have hlt (l : Fin ν.parts.card) (i : ℕ) (hi : i ∈ S l) : i < μ.parts.card := by
      by_contra h
      have hl := hcol i
      rw [hzero (not_lt.mp h), Finset.card_eq_zero, filter_eq_empty_iff] at hl
      exact hl (mem_univ l) hi
    refine ⟨fun i l => decide ((i : ℕ) ∈ S l), fun i => by simpa using hcol i, fun l => ?_⟩
    rw [← hS l, ← card_attachFin (S l) (hlt l)]
    exact congrArg card (ext fun i => by simp)

/-! ### The Young diagram as a matrix -/

/-- The indicator matrix of the Young diagram of `μ`, with a row for each part of `μ` and a column
for each part of `μᵗ`. -/
private def diagramMatrix (μ : n.Partition) :
    Fin μ.parts.card → Fin μ.conjugate.parts.card → Bool :=
  fun i j => decide ((j : ℕ) < (YoungDiagram.ofPartition μ).rowLen i)

private theorem card_diagramMatrix_row (μ : n.Partition) (i : Fin μ.parts.card) :
    #{j | diagramMatrix μ i j} = (YoungDiagram.ofPartition μ).rowLen i := by
  simp only [diagramMatrix, decide_eq_true_eq, Fin.card_filter_val_lt, min_eq_right_iff,
    card_conjugate_parts, ← YoungDiagram.rowLen_zero_ofPartition]
  exact YoungDiagram.rowLen_anti _ _ _ (Nat.zero_le _)

private theorem card_diagramMatrix_col (μ : n.Partition) (j : Fin μ.conjugate.parts.card) :
    #{i | diagramMatrix μ i j} = (YoungDiagram.ofPartition μ.conjugate).rowLen j := by
  simp only [diagramMatrix, decide_eq_true_eq, ← YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_colLen, Fin.card_filter_val_lt, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, min_eq_right_iff, ← YoungDiagram.colLen_zero_ofPartition]
  exact YoungDiagram.colLen_anti _ _ _ (Nat.zero_le _)

/-- In a `0`-`1` matrix with row sums the parts of `μ` and column sums the parts of `μᵗ`, both in
decreasing order, the row of `μᵢ` has `min k μᵢ` ones in the first `k` columns. These are upper
bounds, and they add up to the number of ones in the first `k` columns, so all are attained. -/
private theorem card_filter_lt_and_eq_min {μ : n.Partition}
    {B : Fin μ.parts.card → Fin μ.conjugate.parts.card → Bool}
    (hrow : ∀ i, #{j | B i j} = (YoungDiagram.ofPartition μ).rowLen i)
    (hcol : ∀ j, #{i | B i j} = (YoungDiagram.ofPartition μ.conjugate).rowLen j)
    (k : ℕ) (i : Fin μ.parts.card) :
    #{j : Fin μ.conjugate.parts.card | (j : ℕ) < k ∧ B i j} =
      min k ((YoungDiagram.ofPartition μ).rowLen i) := by
  have hle (i : Fin μ.parts.card) :
      #{j : Fin μ.conjugate.parts.card | (j : ℕ) < k ∧ B i j} ≤
        min k ((YoungDiagram.ofPartition μ).rowLen i) :=
    hrow i ▸ le_min ((card_le_card (monotone_filter_right _ fun _ _ h => h.1)).trans
      (Fin.card_filter_val_lt.trans_le (min_le_right _ _)))
      (card_le_card (monotone_filter_right _ fun _ _ h => h.2))
  have h := sum_take_sort_parts_eq_sum_card hcol k
  rw [sum_take_sort_conjugate_parts, ← YoungDiagram.sum_rowLen_ofPartition] at h
  exact (sum_eq_sum_iff_of_le fun i _ => hle i).mp h.symm i (mem_univ i)

/-- The indicator matrix of the Young diagram of `μ` is the only `0`-`1` matrix with row sums the
parts of `μ` and column sums the parts of `μᵗ`, both in decreasing order. -/
private theorem eq_diagramMatrix {μ : n.Partition}
    {B : Fin μ.parts.card → Fin μ.conjugate.parts.card → Bool}
    (hrow : ∀ i, #{j | B i j} = (YoungDiagram.ofPartition μ).rowLen i)
    (hcol : ∀ j, #{i | B i j} = (YoungDiagram.ofPartition μ.conjugate).rowLen j) :
    B = diagramMatrix μ := by
  funext i j
  rw [diagramMatrix]
  -- Compare the number of ones in row `i` before column `j` and up to column `j`.
  let F (k : ℕ) : Finset (Fin μ.conjugate.parts.card) := {j' | (j' : ℕ) < k ∧ B i j'}
  have hF (k : ℕ) : #(F k) = min k ((YoungDiagram.ofPartition μ).rowLen i) :=
    card_filter_lt_and_eq_min hrow hcol k i
  have hsub : F j ⊆ F (j + 1) := fun j' hj' => by
    simp only [F, mem_filter, mem_univ, true_and] at hj' ⊢
    exact ⟨by omega, hj'.2⟩
  have hsdiff : F (j + 1) \ F j = if B i j then {j} else ∅ := by
    ext j'
    by_cases hj' : j' = j
    · subst hj'
      by_cases hB : B i j' <;> simp [F, hB]
    · have hiff : (j' : ℕ) < j + 1 ↔ (j' : ℕ) < j := by
        have : (j' : ℕ) ≠ j := fun h => hj' (Fin.ext h)
        omega
      simp only [F, mem_sdiff, mem_filter, mem_univ, true_and, hiff, and_not_self]
      split_ifs <;> simp [hj']
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hsdiff, hF, hF] at hcard
  by_cases hB : B i j
  · simp only [hB, ↓reduceIte, card_singleton] at hcard
    rw [hB, eq_comm, decide_eq_true_iff]
    omega
  · simp only [hB, Bool.false_eq_true, ↓reduceIte, card_empty] at hcard
    rw [Bool.not_eq_true] at hB
    rw [hB, eq_comm, decide_eq_false_iff_not]
    omega

/-! ### The Gale–Ryser theorem -/

/-- **The Gale–Ryser theorem.** A `0`-`1` matrix with row sums the parts of `μ` and column sums the
parts of `ν` exists exactly when the conjugate of `μ` dominates `ν`. -/
theorem exists_zeroOne_matrix_iff_conjugate_dominates {μ ν : n.Partition} :
    (∃ (r c : ℕ) (A : Fin r → Fin c → Bool),
        univ.val.map (fun i => #{j | A i j}) = μ.parts ∧
          univ.val.map (fun j => #{i | A i j}) = ν.parts) ↔
      μ.conjugate.Dominates ν := by
  rw [← exists_card_eq_rowLen_iff]
  refine ⟨fun ⟨r, c, A, hrow, hcol⟩ => ?_, fun ⟨B, hrow, hcol⟩ => ?_⟩
  · -- Sort the columns, then the rows, into decreasing order of their sums.
    obtain ⟨B, hBrow, hBcol⟩ := exists_card_eq_rowLen hcol
    obtain ⟨C, hCcol, hCrow⟩ := exists_card_eq_rowLen (A := fun j i => B i j)
      (by simp_rw [hBrow]; exact hrow)
    exact ⟨fun i j => C j i, hCrow, fun j => (hCcol j).trans (hBcol j)⟩
  · exact ⟨_, _, B, by simp_rw [hrow]; exact YoungDiagram.map_univ_rowLen_ofPartition μ,
      by simp_rw [hcol]; exact YoungDiagram.map_univ_rowLen_ofPartition ν⟩

/-- The number `M_{μν}` of `0`-`1` matrices with a row for each part of `μ` and a column for each
part of `ν`, whose row sums are the parts of `μ` and whose column sums are the parts of `ν`, both
listed in decreasing order. In the theory of symmetric functions it is the coefficient of the
monomial symmetric function `m_ν` in the elementary symmetric function `e_μ`
(`TauCeti.esymmPart_eq_sum_zeroOneMatrixCount_smul_msymm`). -/
noncomputable def zeroOneMatrixCount (μ ν : n.Partition) : ℕ :=
  Nat.card {A : Fin μ.parts.card → Fin ν.parts.card → Bool //
    (∀ i, #{j | A i j} = (YoungDiagram.ofPartition μ).rowLen i) ∧
      ∀ j, #{i | A i j} = (YoungDiagram.ofPartition ν).rowLen j}

/-- `M_{μν}` counts the `0`-`1` matrices with row sums and column sums the decreasingly listed parts
of `μ` and of `ν`. -/
theorem zeroOneMatrixCount_def (μ ν : n.Partition) :
    zeroOneMatrixCount μ ν =
      Nat.card {A : Fin μ.parts.card → Fin ν.parts.card → Bool //
        (∀ i, #{j | A i j} = (YoungDiagram.ofPartition μ).rowLen i) ∧
          ∀ j, #{i | A i j} = (YoungDiagram.ofPartition ν).rowLen j} :=
  (rfl)

/-- **`M_{μν}` in any alphabet, row by row.** Name the parts of `ν` by letters of an alphabet `τ`
through an injective map `g`, and let `w : τ → ℕ` give each letter the size of the part it names,
and `0` to the letters naming no part. Reading the `i`-th row of a `0`-`1` matrix as the set of
letters naming the columns where it has a one, the matrices counted by `M_{μν}` are the families
of sets of letters, the `i`-th of size `μᵢ`, in which each letter `k` lies in exactly `w k` of the
sets: a letter of weight `0` lies in none of them. -/
theorem zeroOneMatrixCount_eq_card {τ : Type*} [Fintype τ] [DecidableEq τ] (μ ν : n.Partition)
    {g : Fin ν.parts.card → τ} (hg : Function.Injective g) {w : τ → ℕ}
    (hw : ∀ j, w (g j) = (YoungDiagram.ofPartition ν).rowLen j)
    (hw₀ : ∀ k, k ∉ Set.range g → w k = 0) :
    zeroOneMatrixCount μ ν = #{A ∈ Fintype.piFinset fun i : Fin μ.parts.card =>
      powersetCard ((YoungDiagram.ofPartition μ).rowLen i) univ | ∀ k, #{i | k ∈ A i} = w k} := by
  -- In such a family every set consists of letters naming parts of `ν`, as a letter of weight
  -- `0` lies in none of the sets, so each set is the image of the parts whose letters it holds.
  have hmap {A : Fin μ.parts.card → Finset τ} (hA : ∀ k, #{i | k ∈ A i} = w k)
      (i : Fin μ.parts.card) : ({j | g j ∈ A i} : Finset _).map ⟨g, hg⟩ = A i := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨_, hj, hjk⟩ => hjk ▸ hj, fun hk => ?_⟩
    by_cases h : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := h
      exact ⟨j, hk, rfl⟩
    · have hzero := (hA k).trans (hw₀ k h)
      rw [Finset.card_eq_zero, filter_eq_empty_iff] at hzero
      exact absurd hk (hzero (mem_univ i))
  rw [zeroOneMatrixCount_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun B := ⟨fun i => ({j | B.val i j} : Finset _).map ⟨g, hg⟩, ?_⟩
      invFun A := ⟨fun i j => decide (g j ∈ A.val i), ?_⟩
      left_inv B := ?_
      right_inv A := ?_ }
  · obtain ⟨B, hrow, hcol⟩ := B
    simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard_univ, card_map, hrow,
      implies_true, true_and]
    intro k
    by_cases hk : k ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hk
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, hg.eq_iff,
        exists_eq_right, hw j, hcol j]
    · rw [hw₀ k hk, Finset.card_eq_zero, filter_eq_empty_iff]
      simp only [mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      exact fun i _ j _ hj => hk ⟨j, hj⟩
  · obtain ⟨A, hA⟩ := A
    simp only [mem_filter, Fintype.mem_piFinset, mem_powersetCard_univ] at hA
    refine ⟨fun i => ?_, fun j => by simp only [decide_eq_true_eq, hA.2, hw j]⟩
    rw [← hA.1 i, ← hmap hA.2 i, card_map]
    simp only [decide_eq_true_eq]
  · ext i j
    simp
  · obtain ⟨A, hA⟩ := A
    simp only [mem_filter] at hA
    ext1
    funext i
    simpa only [decide_eq_true_eq] using hmap hA.2 i

/-- Transposition matches the matrices counted by `M_{μν}` with those counted by `M_{νμ}`. -/
theorem zeroOneMatrixCount_comm (μ ν : n.Partition) :
    zeroOneMatrixCount μ ν = zeroOneMatrixCount ν μ :=
  Nat.card_congr
    { toFun A := ⟨fun j i => A.val i j, A.property.2, A.property.1⟩
      invFun A := ⟨fun i j => A.val j i, A.property.2, A.property.1⟩ }

/-- **The Gale–Ryser theorem for `M_{μν}`.** There is a `0`-`1` matrix with row sums the parts of
`μ` and column sums the parts of `ν` exactly when `μᵗ` dominates `ν`. -/
theorem zeroOneMatrixCount_ne_zero_iff {μ ν : n.Partition} :
    zeroOneMatrixCount μ ν ≠ 0 ↔ μ.conjugate.Dominates ν := by
  rw [zeroOneMatrixCount_def, Nat.card_ne_zero, ← exists_card_eq_rowLen_iff]
  exact ⟨fun ⟨⟨⟨B, hB⟩⟩, _⟩ => ⟨B, hB⟩, fun ⟨B, hB⟩ => ⟨⟨⟨B, hB⟩⟩, inferInstance⟩⟩

/-- `M_{μν}` is positive exactly when `μᵗ` dominates `ν`. -/
theorem zeroOneMatrixCount_pos_iff {μ ν : n.Partition} :
    0 < zeroOneMatrixCount μ ν ↔ μ.conjugate.Dominates ν :=
  Nat.pos_iff_ne_zero.trans zeroOneMatrixCount_ne_zero_iff

/-- **`M_{μμᵗ} = 1`**: the indicator matrix of the Young diagram of `μ` is the only `0`-`1` matrix
with row sums the parts of `μ` and column sums the parts of `μᵗ`. -/
@[simp]
theorem zeroOneMatrixCount_conjugate (μ : n.Partition) :
    zeroOneMatrixCount μ μ.conjugate = 1 := by
  rw [zeroOneMatrixCount_def, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun A B => Subtype.ext ((eq_diagramMatrix A.property.1 A.property.2).trans
      (eq_diagramMatrix B.property.1 B.property.2).symm)⟩,
    ⟨⟨diagramMatrix μ, card_diagramMatrix_row μ, card_diagramMatrix_col μ⟩⟩⟩

end Nat.Partition
