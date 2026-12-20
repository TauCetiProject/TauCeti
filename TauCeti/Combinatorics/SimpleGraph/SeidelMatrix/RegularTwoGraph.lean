/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.TwoGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import TauCeti.Combinatorics.SimpleGraph.SeidelMatrix.TwoGraph
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.RestrictedEigenvalues

/-!
# Regular graphs in regular two-graphs

Let `G` be a regular graph of degree `k` on `n` vertices, neither complete nor edgeless, with
adjacency matrix `A` and Seidel matrix `S = J - I - 2A`. The two-graph of odd triples of `G` is
regular exactly when `S` is annihilated by a quadratic `(S - ρ₁ I) (S - ρ₂ I)`. The values of `S`
are `n - 1 - 2k` on the all-ones vector and `-1 - 2θ` for the restricted eigenvalues `θ` of `G`.
There are at least two restricted eigenvalues, and exactly two when `G` is strongly regular. So
the two-graph is regular exactly when `G` is strongly regular and `n - 1 - 2k = -1 - 2θ` for a
restricted eigenvalue, that is `θ = k - n / 2`.

## Main results

* `SimpleGraph.IsRegularOfDegree.exists_isRegularTwoGraph_oddTripleSet_iff`: a regular graph of
  degree `k` that is neither complete nor edgeless has a regular two-graph exactly when it is
  strongly regular and `k - n / 2` is an eigenvalue of its adjacency matrix.

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer, 2001, Theorem 11.7.1, p. 258.
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- If the Seidel matrix is annihilated by `(S - ρ₁ I) (S - ρ₂ I)` and has an eigenvector for `σ`,
then `σ` is `ρ₁` or `ρ₂`. -/
private theorem eq_or_eq_of_seidelMatrix_mulVec_eq_smul {ρ₁ ρ₂ σ : ℝ}
    (h : (G.seidelMatrix ℝ - ρ₁ • 1) * (G.seidelMatrix ℝ - ρ₂ • 1) = 0) {x : V → ℝ} (hx : x ≠ 0)
    (hσ : G.seidelMatrix ℝ *ᵥ x = σ • x) : σ = ρ₁ ∨ σ = ρ₂ := by
  have h0 := congr($h *ᵥ x)
  have hsub (ρ : ℝ) : (G.seidelMatrix ℝ - ρ • 1) *ᵥ x = (σ - ρ) • x := by
    rw [sub_mulVec, hσ, smul_mulVec, one_mulVec, sub_smul]
  rw [← mulVec_mulVec, hsub, mulVec_smul, hsub, smul_smul, zero_mulVec,
    smul_eq_zero_iff_left hx, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
  exact h0.symm

/-- For a regular graph with `(A - r I) (A - s I) = c J`, the product `(S + (1 + 2r) I)
(S + (1 + 2s) I)` vanishes when `k - n / 2` is `r` or `s`. -/
private theorem IsRegularOfDegree.seidelMatrix_sub_mul_sub_eq_zero (hk : G.IsRegularOfDegree k)
    {r s c : ℝ} (h : (G.adjMatrix ℝ - r • 1) * (G.adjMatrix ℝ - s • 1) = c • of fun _ _ ↦ 1)
    (hrs : (k : ℝ) - (Fintype.card V : ℝ) / 2 = r ∨ (k : ℝ) - (Fintype.card V : ℝ) / 2 = s) :
    (G.seidelMatrix ℝ - (-1 - 2 * r) • 1) * (G.seidelMatrix ℝ - (-1 - 2 * s) • 1) = 0 := by
  rcases isEmpty_or_nonempty V with _ | _
  · exact Subsingleton.elim _ _
  set A := G.adjMatrix ℝ
  set J : Matrix V V ℝ := of fun _ _ ↦ 1
  have hS (t : ℝ) : G.seidelMatrix ℝ - (-1 - 2 * t) • 1 = J - (2 : ℝ) • (A - t • 1) := by
    rw [seidelMatrix_eq_of_one_sub_one_sub_two_nsmul_adjMatrix]
    change J - 1 - 2 • A - _ = _
    module
  have hJJ : J * J = (Fintype.card V : ℝ) • J := by ext; simp [J, Matrix.mul_apply]
  have hAJ : A * J = (k : ℝ) • J := by
    ext u v
    simp [A, J, hk.degree_eq u]
  have hJA : J * A = (k : ℝ) • J := by
    ext u v
    simp [A, J, hk.degree_eq v]
  have hAtJ (t : ℝ) : (A - t • 1) * J = (k - t) • J := by
    rw [sub_mul, hAJ, smul_mul, one_mul, sub_smul]
  have hJAt (t : ℝ) : J * (A - t • 1) = (k - t) • J := by
    rw [mul_sub, hJA, Matrix.mul_smul, mul_one, sub_smul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hJ0 : J ≠ 0 := fun h0 ↦ by
    obtain ⟨v⟩ := ‹Nonempty V›
    simpa [J] using congr($h0 v v)
  -- Multiplying the hypothesis by `J` determines `c`.
  have hc : (k - r) * (k - s) = c * Fintype.card V := by
    have h' := congr($h * J)
    rw [mul_assoc, hAtJ, Matrix.mul_smul, hAtJ, smul_mul, hJJ, smul_smul, smul_smul] at h'
    rw [mul_comm]
    exact smul_left_injective ℝ hJ0 h'
  have hm : (Fintype.card V : ℝ) - 2 * (k - s) - 2 * (k - r) + 4 * c = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hn
    rcases hrs with rfl | rfl <;> linear_combination -4 * hc
  calc
    _ = J * J - (2 : ℝ) • (J * (A - s • 1)) - (2 : ℝ) • ((A - r • 1) * J) +
        (4 : ℝ) • ((A - r • 1) * (A - s • 1)) := by
      rw [hS, hS, sub_mul, mul_sub, mul_sub, Matrix.mul_smul, smul_mul, smul_mul,
        Matrix.mul_smul, smul_smul]
      norm_num
      abel
    _ = ((Fintype.card V : ℝ) - 2 * (k - s) - 2 * (k - r) + 4 * c) • J := by
      rw [hJJ, hJAt, hAtJ, h]
      module
    _ = 0 := by rw [hm, zero_smul]

/-- **Regular graphs in regular two-graphs.** A regular graph of degree `k` on `n` vertices that is
neither complete nor edgeless has a regular two-graph exactly when it is strongly regular and
`k - n / 2` is an adjacency eigenvalue. The complete and the edgeless graphs have regular
two-graphs, but there `k - n / 2` is not an eigenvalue when `n ≥ 1`. -/
theorem IsRegularOfDegree.exists_isRegularTwoGraph_oddTripleSet_iff (hk : G.IsRegularOfDegree k)
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) :
    (∃ a, TauCeti.IsRegularTwoGraph G.oddTripleSet a) ↔
      (∃ ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ) ∧
        (k : ℝ) - (Fintype.card V : ℝ) / 2 ∈ G.adjSpectrum := by
  have hV : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact htop (Subsingleton.elim _ _)
  rw [SimpleGraph.exists_isRegularTwoGraph_oddTripleSet_iff, mem_adjSpectrum_iff]
  constructor
  · rintro ⟨ρ₁, ρ₂, h⟩
    have hsub : G.restrictedEigenvalues ⊆ {(-1 - ρ₁) / 2, (-1 - ρ₂) / 2} := fun θ hθ ↦ by
      obtain ⟨x, hx, hsum, hAx⟩ := mem_restrictedEigenvalues_iff.1 hθ
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine (eq_or_eq_of_seidelMatrix_mulVec_eq_smul h hx
        (seidelMatrix_mulVec_eq_smul_of_adjMatrix_mulVec_eq_smul ℝ hAx hsum)).imp ?_ ?_ <;>
      · rintro rfl
        ring
    refine ⟨hk.exists_isSRGWith_of_restrictedEigenvalues_subset hsub,
      restrictedEigenvalues_subset_spectrum ?_⟩
    -- Both values are restricted eigenvalues, and the value of `S` on constants gives one of them.
    obtain ⟨c, hc⟩ := hk.restrictedEigenvalues_subset_pair_iff.1 hsub
    rw [restrictedEigenvalues_eq_pair_of_mul_eq_smul htop hbot hc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have hone : Function.const V (1 : ℝ) ≠ 0 := fun h0 ↦ by
      obtain ⟨v⟩ := hV
      simpa using congrFun h0 v
    refine (eq_or_eq_of_seidelMatrix_mulVec_eq_smul h hone
      (σ := (Fintype.card V : ℝ) - 1 - 2 * k) ?_).imp ?_ ?_
    · rw [hk.seidelMatrix_mulVec_const ℝ]
      ext
      simp
    all_goals
      rintro rfl
      ring
  · rintro ⟨⟨ℓ, μ, hG⟩, hmem⟩
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    obtain ⟨c, hc⟩ := hk.restrictedEigenvalues_subset_pair_iff.1
      (hG.restrictedEigenvalues_eq htop hbot).subset
    rw [hG.spectrum_adjMatrix htop hbot] at hmem
    refine ⟨_, _, hk.seidelMatrix_sub_mul_sub_eq_zero hc (hmem.resolve_left fun h ↦ hn ?_)⟩
    linarith

end SimpleGraph
