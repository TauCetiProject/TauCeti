/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.ExpanderMixing

/-!
# Rotation maps of simple graphs

Let `G` be a simple graph on `V` and let `R : V × P → V × P` be a rotation map whose adjacency
counts are the adjacency matrix of `G`. Then `G` is regular of degree `d = Fintype.card P`
(`TauCeti.isRegularOfDegree_of_adjCount_eq_adjMatrix`), and `d` times the spectral parameter
`λ(R)` is the nontrivial spectral radius of `G`, the largest absolute value of an adjacency
eigenvalue after the first entry of the sorted list
(`TauCeti.card_mul_secondEigenvalue_eq_nontrivialSpectralRadius`). Equivalently, `d λ(R)` is the
larger of `|θ₂|` and `|θₙ|` for the sorted adjacency eigenvalues `θ₁ ≥ θ₂ ≥ ⋯ ≥ θₙ`
(`TauCeti.card_mul_secondEigenvalue_eq`). Involutivity of `R` is not assumed: the adjacency
matrix of `G` is symmetric. Every `d`-regular simple graph has such an `R`, involutive, by
`TauCeti.exists_involutive_adjCount_eq`.

The proof compares quadratic forms, since the adjacency matrix is `d` times the normalized
adjacency matrix of `R`. In the regular graph `G`, the adjacency form on vectors of coordinate sum
zero is bounded by the nontrivial spectral radius, which gives `d λ(R) ≤ ρ`. Conversely, take an
orthonormal eigenbasis `u₁, …, uₙ` of the adjacency matrix ordered as the sorted eigenvalues. For
`i ≥ 2`, either `uᵢ` has coordinate sum zero, or its eigenvalue is the degree `d = θ₁`, and then
a combination of `u₁` and `uᵢ` is a nonzero eigenvector for `θᵢ = d` with coordinate sum zero. In
both cases `|θᵢ| ≤ d λ(R)`.

For the complete graph on `n ≥ 2` vertices this gives `λ(R) = 1/(n - 1)`
(`TauCeti.secondEigenvalue_eq_inv_of_adjCount_eq_adjMatrix_top`), for every labelling of its
edges.

## References

* S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*,
  Bull. Amer. Math. Soc. 43 (2006), §2.4, p. 455.
* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), Definition 2.2.
-/

public section

open Matrix SimpleGraph

namespace TauCeti

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] {G : SimpleGraph V}
  [DecidableRel G.Adj] {R : V × P → V × P}

/-- If the adjacency counts of `R` are the adjacency matrix of a simple graph `G`, then `G` is
regular of degree the number of ports. -/
theorem isRegularOfDegree_of_adjCount_eq_adjMatrix (h : adjCount R = G.adjMatrix ℕ) :
    G.IsRegularOfDegree (Fintype.card P) := by
  intro v
  have hv := sum_adjCount R v
  rw [h] at hv
  simpa [adjMatrix_apply, Finset.sum_boole, ← G.card_neighborFinset_eq_degree,
    neighborFinset_eq_filter] using hv

omit [Fintype V] in
/-- If the adjacency counts of `R` are the adjacency matrix of `G`, then the real adjacency
matrix of `G` is the number of ports times `normAdj R`, also when there are no ports. -/
private theorem adjMatrix_eq_card_smul_normAdj (h : adjCount R = G.adjMatrix ℕ) :
    G.adjMatrix ℝ = (Fintype.card P : ℝ) • normAdj R := by
  have hmap : (adjCount R).map (Nat.cast : ℕ → ℝ) = G.adjMatrix ℝ := by
    rw [h]
    ext v w
    by_cases hvw : G.Adj v w <;> simp [hvw]
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [← hmap, adjCount_eq_zero_of_isEmpty]
    simp
  · rw [normAdj_eq_inv_card_smul_map_adjCount, hmap, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]

/-- If the adjacency counts of `R` are the adjacency matrix of `G`, then the adjacency form of `G`
is the number of ports times the quadratic form of `normAdj R`. -/
private theorem dotProduct_adjMatrix_mulVec_eq_card_mul (h : adjCount R = G.adjMatrix ℕ)
    (y : V → ℝ) : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = Fintype.card P * (y ⬝ᵥ (normAdj R *ᵥ y)) := by
  rw [adjMatrix_eq_card_smul_normAdj h, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- If the adjacency counts of `R` are the adjacency matrix of `G`, then an adjacency eigenvalue
of `G` with an eigenvector of coordinate sum zero is at most the number of ports times the
spectral parameter of `R` in absolute value. -/
private theorem abs_le_card_mul_secondEigenvalue_of_mulVec_eq_smul
    (h : adjCount R = G.adjMatrix ℕ) {y : V → ℝ} {θ : ℝ} (hy0 : y ≠ 0) (hy : ∑ v, y v = 0)
    (hθ : G.adjMatrix ℝ *ᵥ y = θ • y) : |θ| ≤ Fintype.card P * secondEigenvalue R := by
  have hd0 : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  have hpos : 0 < y ⬝ᵥ y := by simpa using Matrix.dotProduct_self_star_pos_iff.2 hy0
  have hQ := dotProduct_adjMatrix_mulVec_eq_card_mul h y
  rw [hθ, dotProduct_smul, smul_eq_mul] at hQ
  have h₂ : |θ| * (y ⬝ᵥ y) = Fintype.card P * |y ⬝ᵥ (normAdj R *ᵥ y)| := by
    simpa [abs_mul, abs_of_pos hpos] using congrArg abs hQ
  refine le_of_mul_le_mul_right ?_ hpos
  rw [h₂, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_dotProduct_normAdj_mulVec_le_secondEigenvalue_mul R hy) hd0

/-- **Rotation maps of simple graphs.** If the adjacency counts of `R` are the adjacency matrix of
a simple graph `G`, then the number of ports times the spectral parameter of `R` is the
nontrivial spectral radius of `G`, the largest absolute value of an adjacency eigenvalue after the
first entry of the sorted list. -/
theorem card_mul_secondEigenvalue_eq_nontrivialSpectralRadius (h : adjCount R = G.adjMatrix ℕ) :
    (Fintype.card P : ℝ) * secondEigenvalue R = G.nontrivialSpectralRadius := by
  have hd := isRegularOfDegree_of_adjCount_eq_adjMatrix h
  have hd0 : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  refine le_antisymm ?_ ?_
  · -- On vectors of coordinate sum zero, the adjacency form is bounded by the spectral radius.
    rcases hd0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact G.nontrivialSpectralRadius_nonneg
    refine (le_div_iff₀' hpos).1 ((secondEigenvalue_le_iff R).2 fun x hx hx1 ↦ ?_)
    have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
    have hs : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    have hb := abs_dotProduct_mulVec_adjMatrix_le hd
      (fun _ hi ↦ G.abs_adjEigenvalues_le_nontrivialSpectralRadius hi) hx hx
    rw [Real.sqrt_mul_self hs, dotProduct_adjMatrix_mulVec_eq_card_mul h, abs_mul,
      Nat.abs_cast] at hb
    rw [le_div_iff₀' hpos]
    exact hb.trans (mul_le_of_le_one_right G.nontrivialSpectralRadius_nonneg hxx)
  · refine (G.nontrivialSpectralRadius_le_iff
      (mul_nonneg hd0 (secondEigenvalue_nonneg R))).2 fun i hi ↦ ?_
    obtain ⟨y, hy0, hy, hθ⟩ := hd.exists_sum_eq_zero_mulVec_eq_adjEigenvalues_smul hi
    exact abs_le_card_mul_secondEigenvalue_of_mulVec_eq_smul h hy0 hy hθ

/-- **Rotation maps of simple graphs** (Hoory–Linial–Wigderson, §2.4). If the adjacency counts of
`R` are the adjacency matrix of a simple graph `G`, then the number of ports times the spectral
parameter of `R` is the larger of `|θ₂|` and `|θₙ|`, for the sorted adjacency eigenvalues
`θ₁ ≥ θ₂ ≥ ⋯ ≥ θₙ` of `G`. With at least two vertices, `θ₂` and `θₙ` are the entries of index `1`
and `n - 1` of `(G.isHermitian_adjMatrix ℝ).eigenvalues₀` (`SimpleGraph.secondAdjEigenvalue_eq`,
`SimpleGraph.smallestEigenvalue_def`). -/
theorem card_mul_secondEigenvalue_eq [Nonempty V] (h : adjCount R = G.adjMatrix ℕ) :
    (Fintype.card P : ℝ) * secondEigenvalue R =
      max |G.secondAdjEigenvalue| |G.smallestEigenvalue| := by
  rw [card_mul_secondEigenvalue_eq_nontrivialSpectralRadius h, G.nontrivialSpectralRadius_eq_max]

/-- The spectral parameter of a rotation map realizing the complete graph on `n ≥ 2` vertices is
`1/(n - 1)`, whatever the labelling of its edges. -/
theorem secondEigenvalue_eq_inv_of_adjCount_eq_adjMatrix_top [Nontrivial V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (h : adjCount R = (⊤ : SimpleGraph V).adjMatrix ℕ) :
    secondEigenvalue R = ((Fintype.card V : ℝ) - 1)⁻¹ := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hdeg : Fintype.card P = Fintype.card V - 1 := by
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    rw [← (isRegularOfDegree_of_adjCount_eq_adjMatrix h) v]
    convert IsRegularOfDegree.top v
  have key := card_mul_secondEigenvalue_eq_nontrivialSpectralRadius h
  rw [nontrivialSpectralRadius_top, hdeg, Nat.cast_sub (by omega), Nat.cast_one] at key
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, key])

end TauCeti
