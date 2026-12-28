/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Combinatorics.GraverBasis
import TauCeti.LinearAlgebra.Matrix.Adjugate.Cramer.Inverse
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Graver bases of unimodular matrices

Let `A` be an integer matrix with finitely many columns; it may have infinitely many rows. Every
circuit of `A` is a Graver element. This file proves the converse in the unimodular case: if, for
finitely many chosen rows, at least as many as the rank of `A` over a field of characteristic zero,
all the maximal minors lie in `{0, δ, -δ}` and one of them is nonzero, then the Graver basis of `A`
is its set of circuits (`Matrix.graverBasis_eq_circuits`). The same holds if `A` is totally
unimodular (`Matrix.IsTotallyUnimodular.graverBasis_eq_circuits`).

In both cases the entries of a circuit `c` are `0`, `1` or `-1` (`Matrix.abs_le_one_of_mem_circuits`
and `Matrix.IsTotallyUnimodular.abs_le_one_of_mem_circuits`). For `j₀` in the support of `c`, the
other columns in the support are independent, so they lie among the columns of a nonzero minor. By
Cramer's rule `c j₀` then divides every entry of `c`, hence is a unit. For a Graver element `g`
there is a circuit `c` with support in that of `g` and `0 ≤ c j * g j` for all `j`, so `c = g`.

## References

* B. Sturmfels, *Gröbner Bases and Convex Polytopes*, University Lecture Series **8**, American
  Mathematical Society, 1996, Proposition 8.11, cited here through C. Tatakis, *Unimodular toric
  ideals of graphs*, arXiv:2510.12544, Proposition 3.5.
* A. Conca, *A universal tale of determinants and Gröbner bases*, arXiv:2403.07098, (8), p. 6,
  which states the theorem without proof.
-/

public section

open Function

namespace Matrix

variable {κ ι : Type*} [Fintype ι] {A : Matrix κ ι ℤ} {c : ι → ℤ}

section Minors

variable {m K : Type*} [Fintype m] [DecidableEq m] [Field K] [CharZero K]

/-- **Circuits of unimodular matrices.** Let `ρ` be a choice of rows of `A`, at least as many as
the rank of `A` over a field of characteristic zero. If every maximal minor of the chosen rows lies
in `{0, δ, -δ}` and one of them is nonzero, then every entry of a circuit of `A` is at most `1` in
absolute value. -/
theorem abs_le_one_of_mem_circuits (hrank : (A.map ((↑) : ℤ → K)).rank ≤ Fintype.card m)
    {ρ : m → κ} {δ : ℤ} (hdet : ∀ e : m → ι, (A.submatrix ρ e).det ∈ ({0, δ, -δ} : Set ℤ))
    (hne : ∃ e : m → ι, (A.submatrix ρ e).det ≠ 0) (hc : c ∈ A.circuits) (j : ι) : |c j| ≤ 1 := by
  by_cases hj : c j = 0
  · simp [hj]
  obtain ⟨e, he⟩ := hne
  have hρ := (linearIndependent_row_iff_exists_det_submatrix_ne_zero (A := A.submatrix ρ id)).2
    ⟨⟨e, injective_col_indices_of_det_submatrix_ne_zero he⟩, by simpa using he⟩
  have hc' : c ∈ (A.submatrix ρ id).circuits := by
    simpa only [mem_circuits, submatrix_mulVec_eq_zero_iff_of_rank_le_of_linearIndependent (K := K)
      (by simpa using hrank) hρ] using hc
  obtain ⟨Q, hsupp, hQ⟩ := hρ.exists_subset_range_det_submatrix_ne_zero
    (linearIndepOn_col_of_mem_circuits hc' (Set.sdiff_singleton_ssubset.2 (mem_support.2 hj)))
  rw [submatrix_submatrix, comp_id, id_comp] at hQ
  refine (Int.isUnit_iff_abs_eq.1 <| isUnit_of_dvd_of_mem_circuits hc <| apply_dvd_apply_of_det_dvd
    (mem_nonZeroDivisors_of_ne_zero hQ) (fun a => ?_) (mulVec_eq_zero_of_mem_circuits hc') hsupp).le
  rcases (hdet Q).resolve_left hQ with hδ | hδ <;> rcases hdet (update Q a j) with h | h | h <;>
    simp_all

/-- **Graver bases of unimodular matrices.** Let `ρ` be a choice of rows of `A`, at least as many
as the rank of `A` over a field of characteristic zero. If every maximal minor of the chosen rows
lies in `{0, δ, -δ}` and one of them is nonzero, then the circuits of `A` form its Graver basis. -/
theorem graverBasis_eq_circuits (A : Matrix κ ι ℤ)
    (hrank : (A.map ((↑) : ℤ → K)).rank ≤ Fintype.card m) (ρ : m → κ) (δ : ℤ)
    (hdet : ∀ e : m → ι, (A.submatrix ρ e).det ∈ ({0, δ, -δ} : Set ℤ))
    (hne : ∃ e : m → ι, (A.submatrix ρ e).det ≠ 0) : A.graverBasis = A.circuits :=
  graverBasis_eq_circuits_of_forall_abs_le_one fun _ hc =>
    abs_le_one_of_mem_circuits hrank hdet hne hc

end Minors

/-- Every entry of a circuit of a totally unimodular matrix is at most `1` in absolute value. -/
theorem IsTotallyUnimodular.abs_le_one_of_mem_circuits (hA : A.IsTotallyUnimodular)
    (hc : c ∈ A.circuits) (j : ι) : |c j| ≤ 1 := by
  classical
  by_cases hj : c j = 0
  · simp [hj]
  -- The columns in the support of `c` other than `j` have a nonzero minor on some rows `P` of `A`.
  let Q : ↥(support c \ {j}) ↪ ι := .subtype _
  have hcol : (A.submatrix id Q).col = fun k : ↥(support c \ {j}) => A.col k :=
    funext fun k => by rw [col_submatrix_eq_comp, comp_id, Embedding.subtype_apply]
  have hT := linearIndepOn_col_of_mem_circuits hc (Set.sdiff_singleton_ssubset.2 (mem_support.2 hj))
  rw [← linearIndependent_set_coe_iff, ← hcol] at hT
  obtain ⟨P, hP⟩ := hT.exists_det_submatrix_ne_zero_of_col
  rw [submatrix_submatrix, comp_id, id_comp] at hP
  exact (Int.isUnit_iff_abs_eq.1 <| isUnit_of_dvd_of_mem_circuits hc <| apply_dvd_apply_of_det_dvd
    (mem_nonZeroDivisors_of_ne_zero hP) (fun _ => (hA.isUnit_det_submatrix hP).dvd)
    (by rw [submatrix_id_mulVec, mulVec_eq_zero_of_mem_circuits hc, Pi.zero_comp])
    fun k hk => ⟨⟨k, hk⟩, Embedding.subtype_apply _⟩).le

/-- The Graver basis of a totally unimodular matrix is its set of circuits. -/
theorem IsTotallyUnimodular.graverBasis_eq_circuits (hA : A.IsTotallyUnimodular) :
    A.graverBasis = A.circuits :=
  graverBasis_eq_circuits_of_forall_abs_le_one fun _ => hA.abs_le_one_of_mem_circuits

end Matrix
