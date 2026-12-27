/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Equiangular.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Equiangular lines from a Seidel matrix

Let `G` be a graph on `n` vertices with real Seidel matrix `S`, and let `θ < 0` be such that
`S - θ I` is positive semidefinite, that is, every eigenvalue of `S` is at least `θ`. If `θ` has
multiplicity `m` as an eigenvalue of `S` (with `m = 0` when it is not an eigenvalue), there are
`n` unit vectors spanning `ℝ^(n - m)` whose inner products are `-θ⁻¹ S i j` for `i ≠ j`
(`SimpleGraph.exists_equiangular_of_posSemidef`). They form an equiangular family with angle
`-1/θ` whose sign graph is `G` (`SimpleGraph.exists_isEquiangular_and_signGraph_eq`).

This is the converse of the passage from lines to Seidel matrices
(`TauCeti.IsEquiangular.gram_eq`, `TauCeti.IsEquiangular.posSemidef_seidelMatrix_add_inv_smul_one`
and `TauCeti.IsEquiangular.finrank_eigenspace_seidelMatrix`). On at least two vertices the Seidel
matrix is nonzero with trace zero, so its least eigenvalue is negative; taking it for `θ` shows
that every graph on at least two vertices is the sign graph of an equiangular family of unit
vectors.

The matrix `I - θ⁻¹ S = (-θ)⁻¹ (S - θ I)` is positive semidefinite with unit diagonal, and its
rank is `n - m`, since its kernel is the eigenspace of `θ` (`Matrix.finrank_eigenspace_toLin'`).
So it is the Gram matrix of `n` unit vectors spanning `ℝ^(n - m)`
(`Matrix.PosSemidef.exists_eq_gram_and_span_eq_top`).

## Main results

* `SimpleGraph.exists_equiangular_of_posSemidef`: from Seidel matrices to lines.
* `SimpleGraph.exists_isEquiangular_and_signGraph_eq`: the lines are equiangular with angle
  `-1/θ` and their sign graph is `G`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of graphs*, Springer, 2012, §10.6.1.
* P. W. H. Lemmens, J. J. Seidel, *Equiangular lines*, J. Algebra 24 (1973), 494–512.
-/

public section

open Matrix Module TauCeti

open scoped InnerProductSpace

namespace SimpleGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj] {θ : ℝ}

/-- **From Seidel matrices to lines.** Let `S` be the real Seidel matrix of a graph `G` on `n`
vertices, and let `θ < 0` be such that `S - θ I` is positive semidefinite. If `θ` has multiplicity
`m` as an eigenvalue of `S`, there are `n` unit vectors spanning `ℝ^(n - m)` whose inner products
are `-θ⁻¹ S i j` for `i ≠ j`. -/
theorem exists_equiangular_of_posSemidef (hθ : θ < 0)
    (hS : (G.seidelMatrix ℝ - θ • 1).PosSemidef) :
    ∃ x : ι → EuclideanSpace ℝ
        (Fin (Fintype.card ι - finrank ℝ (Module.End.eigenspace (toLin' (G.seidelMatrix ℝ)) θ))),
      (∀ i, ‖x i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = -θ⁻¹ * G.seidelMatrix ℝ i j) ∧
        Submodule.span ℝ (Set.range x) = ⊤ := by
  set S := G.seidelMatrix ℝ
  -- The matrix `I - θ⁻¹ S` is a positive multiple of `S - θ I`.
  have hB : (1 - θ⁻¹ • S : Matrix ι ι ℝ) = (-θ)⁻¹ • (S - θ • 1) := by
    match_scalars <;> field_simp [hθ.ne]
  have hpsd : (1 - θ⁻¹ • S).PosSemidef := hB ▸ hS.smul (inv_nonneg.2 (neg_nonneg.2 hθ.le))
  -- Its rank is `n - m`.
  have hrank : (1 - θ⁻¹ • S).rank =
      Fintype.card (Fin (Fintype.card ι - finrank ℝ (Module.End.eigenspace (toLin' S) θ))) := by
    rw [Fintype.card_fin, finrank_eigenspace_toLin', hB,
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by simpa using hθ.ne))]
    have := (S - θ • 1).rank_le_card_width
    omega
  obtain ⟨x, hx, hspan⟩ := hpsd.exists_eq_gram_and_span_eq_top hrank
  have hinner (i j : ι) : ⟪x i, x j⟫_ℝ = (1 - θ⁻¹ • S) i j := by
    rw [hx, gram_apply]
  refine ⟨x, fun i ↦ ?_, fun i j hij ↦ ?_, hspan⟩
  · have h := hinner i i
    rw [real_inner_self_eq_norm_sq] at h
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    simpa [S] using h
  · rw [hinner]
    simp [one_apply_ne hij]

/-- If `S` is the Seidel matrix of a graph `G`, `θ < 0` and `S - θ I` is positive semidefinite,
then `G` is the sign graph of an equiangular family of unit vectors: when the eigenspace of `S` at
`θ` has dimension `m`, there is an equiangular family of `n` unit vectors with angle `-1/θ`
spanning `ℝ^(n - m)` whose sign graph is `G`. -/
theorem exists_isEquiangular_and_signGraph_eq (hθ : θ < 0)
    (hS : (G.seidelMatrix ℝ - θ • 1).PosSemidef) :
    ∃ x : ι → EuclideanSpace ℝ
        (Fin (Fintype.card ι - finrank ℝ (Module.End.eigenspace (toLin' (G.seidelMatrix ℝ)) θ))),
      IsEquiangular ℝ x (-θ⁻¹) ∧ signGraph x = G ∧ Submodule.span ℝ (Set.range x) = ⊤ := by
  obtain ⟨x, hnorm, hinner, hspan⟩ := G.exists_equiangular_of_posSemidef hθ hS
  have hpos : 0 < -θ⁻¹ := neg_pos.2 (inv_lt_zero.2 hθ)
  refine ⟨x, ⟨hnorm, fun i j hij ↦ ?_⟩, ?_, hspan⟩
  · rw [hinner i j hij, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    by_cases hadj : G.Adj i j
    · simp [seidelMatrix_apply_of_adj ℝ G hadj]
    · simp [seidelMatrix_apply_of_ne_of_not_adj ℝ G hij hadj]
  · ext i j
    rw [signGraph_adj]
    by_cases hij : i = j
    · simp [hij]
    rw [hinner i j hij]
    by_cases hadj : G.Adj i j
    · simp [hij, hadj, hθ]
    · simp [hij, hadj, hθ.le]

end SimpleGraph
