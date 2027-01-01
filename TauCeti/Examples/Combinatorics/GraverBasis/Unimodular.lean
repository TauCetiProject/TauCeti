/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.GraverBasis
import Mathlib.Basic.Real.Basic
import TauCeti.Combinatorics.GraverBasis.Unimodular
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Rank
import TauCeti.Combinatorics.SimpleGraph.IncMatrix.TotallyUnimodular
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Examples of Graver bases of unimodular matrices

These examples exercise the results of `TauCeti.Combinatorics.GraverBasis.Unimodular`.

* The matrices `(2 2)` and `(1 1 0; 1 -1 2)` have all maximal minors in `{0, 2, -2}`, and each has
  a minor of absolute value `2`, so their Graver bases are their sets of circuits.
* The incidence matrix of a finite bipartite graph is totally unimodular, so its Graver basis is
  its set of circuits. If the graph is connected with `n` vertices, the matrix has rank `n - 1`, and
  any `n - 1` of its rows satisfy the hypotheses of the theorem on maximal minors with `δ = 1`.
* The matrix of row and column sums of `2 × 3` tables has five rows. Its rank is `4`, and any four
  of its rows are linearly independent, over every field, over `ℤ` and over `ℕ`.
* The matrix `(1 1 1 1; 0 1 2 3; 0 1 2 3)` has rank `2`, and `(1, -1, -1, 1)` is a Graver element
  but not a circuit. The last two rows have only zero minors of size `2`, so a nonzero minor is
  needed. The first row has only minors `1`, so at least as many rows as the rank are needed.
-/

public section

open Function Matrix

namespace TauCeti.Examples.GraverBasisUnimodular

-- The theorem for a choice of `d` rows, where `d` is the rank of `A` over the real numbers.
example {κ ι : Type*} [Fintype ι] (A : Matrix κ ι ℤ) {d : ℕ}
    (hrank : (A.map ((↑) : ℤ → ℝ)).rank = d) (ρ : Fin d → κ) (δ : ℤ)
    (hdet : ∀ e : Fin d → ι, (A.submatrix ρ e).det ∈ ({0, δ, -δ} : Set ℤ))
    (hne : ∃ e : Fin d → ι, (A.submatrix ρ e).det ≠ 0) : A.graverBasis = A.circuits :=
  graverBasis_eq_circuits A (by simpa using hrank.le) ρ δ hdet hne

-- The incidence matrix of a finite bipartite graph.
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) : (G.incMatrix ℤ).graverBasis = (G.incMatrix ℤ).circuits :=
  hG.isTotallyUnimodular_incMatrix.graverBasis_eq_circuits

-- For a connected bipartite graph with `n` vertices, any `n - 1` rows of the incidence matrix
-- satisfy the hypotheses of the theorem with `δ = 1`: the rank is `n - 1`, the minors lie in
-- `{0, 1, -1}`, and one of them is nonzero.
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) (hc : G.Connected) (z : V) :
    ((G.incMatrix ℤ).map ((↑) : ℤ → ℚ)).rank = Fintype.card {v // v ≠ z} ∧
      (∀ e : {v // v ≠ z} → Sym2 V,
        ((G.incMatrix ℤ).submatrix Subtype.val e).det ∈ ({0, 1, -1} : Set ℤ)) ∧
      ∃ e : {v // v ≠ z} → Sym2 V, ((G.incMatrix ℤ).submatrix Subtype.val e).det ≠ 0 := by
  refine ⟨?_, fun e => ?_, ?_⟩
  · have hmap : (G.incMatrix ℤ).map ((↑) : ℤ → ℚ) = G.incMatrix ℚ := by
      ext v e
      simp [SimpleGraph.incMatrix_apply']
    rw [hmap, hG.rank_incMatrix ℚ, SimpleGraph.card_connectedComponent_eq_one_iff.2 hc]
    simp
  · obtain ⟨t, ht⟩ := (isTotallyUnimodular_iff_fintype (G.incMatrix ℤ)).1
      hG.isTotallyUnimodular_incMatrix {v // v ≠ z} Subtype.val e
    rw [← ht]
    cases t <;> simp
  · have hli := hc.preconnected.linearIndepOn_row_incMatrix_compl_singleton (R := ℤ) z
    rw [LinearIndepOn] at hli
    -- The rows of the submatrix are the rows of the whole matrix at the vertices other than `z`.
    have hrow : LinearIndependent ℤ
        ((G.incMatrix ℤ).submatrix (Subtype.val : {v // v ≠ z} → V) id).row := by
      convert hli.comp (fun v : {v // v ≠ z} ↦ ⟨v, Set.mem_compl_singleton_iff.2 v.property⟩)
        fun v w h ↦ Subtype.ext (congrArg Subtype.val h) using 1
      funext v
      rw [row_submatrix_eq_comp, Function.comp_id, Function.comp_apply]
    obtain ⟨e, he⟩ := linearIndependent_row_iff_exists_det_submatrix_ne_zero.1 hrow
    exact ⟨e, by simpa using he⟩

-- The matrix of row and column sums of `2 × 3` tables has rank `4`, and any four of its five rows
-- are linearly independent.
example (R : Type*) [Semiring R] [IsCancelAdd R] [StrongRankCondition R] :
    let A : Matrix (Fin 2 ⊕ Fin 3) (Fin 2 × Fin 3) R :=
      fromRows ((1 : Matrix (Fin 2) (Fin 2) R).submatrix id Prod.fst)
        ((1 : Matrix (Fin 3) (Fin 3) R).submatrix id Prod.snd)
    A.rank = 4 ∧ ∀ z, LinearIndepOn R A.row {z}ᶜ :=
  ⟨by simp [rank_fromRows_one_submatrix_fst_snd],
    linearIndepOn_row_fromRows_one_submatrix_fst_snd R⟩

-- The minors of `(2 2)` are `2`, so the theorem applies with `δ = 2`.
example : !![(2 : ℤ), 2].graverBasis = !![(2 : ℤ), 2].circuits := by
  refine graverBasis_eq_circuits (K := ℚ) _ (rank_le_card_height _) id 2 (fun e => ?_) ⟨0, by simp⟩
  rw [det_fin_one, submatrix_apply]
  generalize e 0 = i
  fin_cases i <;> simp

-- The maximal minors of `(1 1 0; 1 -1 2)` are `0`, `2` and `-2`, so again `δ = 2`.
example : !![(1 : ℤ), 1, 0; 1, -1, 2].graverBasis = !![(1 : ℤ), 1, 0; 1, -1, 2].circuits := by
  refine graverBasis_eq_circuits (K := ℚ) _ (rank_le_card_height _) id 2 (fun e => ?_)
    ⟨![0, 1], by simp [det_fin_two]⟩
  simp only [det_fin_two, submatrix_apply]
  generalize e 0 = i, e 1 = j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix `(1 1 1 1; 0 1 2 3; 0 1 2 3)`. -/
def repeatedRowMatrix : Matrix (Fin 3) (Fin 4) ℤ := !![1, 1, 1, 1; 0, 1, 2, 3; 0, 1, 2, 3]

theorem repeatedRowMatrix_def : repeatedRowMatrix = !![1, 1, 1, 1; 0, 1, 2, 3; 0, 1, 2, 3] := (rfl)

/-- The vector `(1, -1, -1, 1)` is a Graver element of `(1 1 1 1; 0 1 2 3; 0 1 2 3)`. -/
theorem mem_graverBasis_repeatedRowMatrix : ![1, -1, -1, 1] ∈ repeatedRowMatrix.graverBasis := by
  rw [repeatedRowMatrix_def]
  refine mem_graverBasis.2 ⟨by decide, by decide, fun h h0 hA hh => ?_⟩
  have h₀ : h 0 + h 1 + h 2 + h 3 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hA 0
  have h₁ : h 1 + 2 * h 2 + 3 * h 3 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_four] using congrFun hA 1
  rw [isConformal_iff_toNat_le] at hh
  have hh' : _ ∧ _ ∧ _ ∧ _ := ⟨hh 0, hh 1, hh 2, hh 3⟩
  simp only [cons_val_zero, cons_val_one, cons_val] at hh'
  have hne : h 0 ≠ 0 := fun h00 => h0 (funext fun j => by fin_cases j <;> simp <;> omega)
  exact funext fun j => by fin_cases j <;> simp <;> omega

/-- The Graver basis of `(1 1 1 1; 0 1 2 3; 0 1 2 3)` is not its set of circuits. -/
theorem graverBasis_repeatedRowMatrix_ne_circuits :
    repeatedRowMatrix.graverBasis ≠ repeatedRowMatrix.circuits := fun heq => by
  -- The support of the move `(1, -2, 1, 0)` is smaller than that of `(1, -1, -1, 1)`.
  have hsupp := support_eq_of_mem_circuits (heq ▸ mem_graverBasis_repeatedRowMatrix)
    (h := ![1, -2, 1, 0]) (by decide) (by rw [repeatedRowMatrix_def]; decide)
    fun j _ => by fin_cases j <;> simp
  exact absurd (hsupp.ge (by simp : (3 : Fin 4) ∈ support ![(1 : ℤ), -1, -1, 1])) (by simp)

-- A nonzero minor is needed: the `2 × 2` minors of the last two rows are `0`; the rank is `≤ 2`.
example : (repeatedRowMatrix.map ((↑) : ℤ → ℚ)).rank ≤ 2 ∧
    (∀ e : Fin 2 → Fin 4, (repeatedRowMatrix.submatrix ![1, 2] e).det = 0) ∧
    repeatedRowMatrix.graverBasis ≠ repeatedRowMatrix.circuits := by
  refine ⟨?_, fun e => ?_, graverBasis_repeatedRowMatrix_ne_circuits⟩
  · have h : repeatedRowMatrix.map ((↑) : ℤ → ℚ) =
        !![(1 : ℚ), 0; 0, 1; 0, 1] * !![(1 : ℚ), 1, 1, 1; 0, 1, 2, 3] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [repeatedRowMatrix_def]
    rw [h]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · exact det_zero_of_row_eq (i := 0) (j := 1) (by decide) (by ext k; simp [repeatedRowMatrix_def])

-- At least as many rows as the rank are needed: every minor of size `1` of the first row is `1`.
example : (∀ e : Fin 1 → Fin 4, (repeatedRowMatrix.submatrix ![0] e).det = 1) ∧
    repeatedRowMatrix.graverBasis ≠ repeatedRowMatrix.circuits := by
  refine ⟨fun e => ?_, graverBasis_repeatedRowMatrix_ne_circuits⟩
  rw [det_fin_one, submatrix_apply, repeatedRowMatrix_def]
  generalize e 0 = i
  fin_cases i <;> simp

end TauCeti.Examples.GraverBasisUnimodular
