/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Spectral
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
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

/-- In a `d`-regular graph, every adjacency eigenvalue after the first entry of the sorted list has
an eigenvector of coordinate sum zero. Take an orthonormal eigenbasis `u₁, …, uₙ` ordered as the
sorted eigenvalues. Either `uᵢ` has coordinate sum zero, or its eigenvalue is the degree `d = θ₁`,
and then the combination `s(uᵢ) u₁ - s(u₁) uᵢ` of coordinate sums `s` is such an eigenvector. -/
private theorem exists_sum_eq_zero_mulVec_eq_adjEigenvalues_smul {d : ℕ}
    (hd : G.IsRegularOfDegree d) {i : Fin (Fintype.card V)} (hi : (i : ℕ) ≠ 0) :
    ∃ y : V → ℝ, y ≠ 0 ∧ ∑ v, y v = 0 ∧ G.adjMatrix ℝ *ᵥ y = G.adjEigenvalues i • y := by
  have : Nonempty V := Fintype.card_pos_iff.1 i.pos
  obtain ⟨u, hu'⟩ :=
    (G.isHermitian_adjMatrix ℝ).exists_orthonormalBasis_mulVec_eq_eigenvalues₀_smul
  have hu (j : Fin (Fintype.card V)) :
      G.adjMatrix ℝ *ᵥ (u j).ofLp = G.adjEigenvalues j • (u j).ofLp := by
    simpa [adjEigenvalues_def] using hu' j
  have hinner (j k : Fin (Fintype.card V)) :
      (u j).ofLp ⬝ᵥ (u k).ofLp = if j = k then 1 else 0 := by
    rw [← orthonormal_iff_ite.1 u.orthonormal j k, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
  by_cases hs : ∑ v, (u i).ofLp v = 0
  · refine ⟨(u i).ofLp, fun h0 ↦ ?_, hs, hu i⟩
    simpa [h0] using hinner i i
  -- Otherwise `uᵢ` is not orthogonal to the constants, so its eigenvalue is the degree.
  have hθ : G.adjEigenvalues i = d := by
    have h₁ : 1 ⬝ᵥ (G.adjMatrix ℝ *ᵥ (u i).ofLp) = G.adjEigenvalues i * ∑ v, (u i).ofLp v := by
      rw [hu i, dotProduct_smul, smul_eq_mul, one_dotProduct]
    rw [(G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hd.adjMatrix_mulVec_one,
      dotProduct_smul, smul_eq_mul, dotProduct_one] at h₁
    exact (mul_right_cancel₀ hs h₁).symm
  set i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hθ₀ : G.adjEigenvalues i₀ = d := by
    rw [← largestEigenvalue_def, hd.largestEigenvalue_eq]
  have hi₀ : i ≠ i₀ := fun h ↦ hi (by rw [h])
  set y := (∑ v, (u i).ofLp v) • (u i₀).ofLp - (∑ v, (u i₀).ofLp v) • (u i).ofLp
  have hy : y ⬝ᵥ (u i₀).ofLp = ∑ v, (u i).ofLp v := by
    simp [y, sub_dotProduct, smul_dotProduct, hinner, hi₀]
  refine ⟨y, fun h0 ↦ hs (by rw [← hy, h0, zero_dotProduct]), ?_, ?_⟩
  · simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, hu i, hu i₀, hθ, hθ₀, smul_sub,
      smul_comm _ _ (u i₀).ofLp, smul_comm _ _ (u i).ofLp]

/-- If the adjacency counts of `R` are the adjacency matrix of `G`, then an adjacency eigenvalue
of `G` with an eigenvector of coordinate sum zero is at most the number of ports times the
spectral parameter of `R` in absolute value. -/
private theorem abs_le_card_mul_secondEigenvalue_of_mulVec_eq_smul
    (h : adjCount R = G.adjMatrix ℕ) {y : V → ℝ} {θ : ℝ} (hy0 : y ≠ 0) (hy : ∑ v, y v = 0)
    (hθ : G.adjMatrix ℝ *ᵥ y = θ • y) : |θ| ≤ Fintype.card P * secondEigenvalue R := by
  have hd0 : (0 : ℝ) ≤ Fintype.card P := Nat.cast_nonneg _
  have hpos : 0 < y ⬝ᵥ y := by simpa using Matrix.dotProduct_self_star_pos_iff.2 hy0
  have hQ : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = Fintype.card P * (y ⬝ᵥ (normAdj R *ᵥ y)) := by
    rw [adjMatrix_eq_card_smul_normAdj h, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h₂ : |θ| * (y ⬝ᵥ y) = Fintype.card P * |y ⬝ᵥ (normAdj R *ᵥ y)| := by
    rw [← abs_of_nonneg hd0, ← abs_mul, ← hQ, hθ, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos hpos]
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
    rw [mul_comm, ← le_div_iff₀ hpos, secondEigenvalue_le_iff]
    intro x hx hx1
    have hxx : x ⬝ᵥ x ≤ 1 := by simpa only [dotProduct, sq] using hx1
    have hs : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_self_star_nonneg x
    have hb := abs_dotProduct_mulVec_adjMatrix_le hd
      (fun _ hi ↦ G.abs_adjEigenvalues_le_nontrivialSpectralRadius hi) hx hx
    rw [Real.sqrt_mul_self hs, adjMatrix_eq_card_smul_normAdj h, smul_mulVec, dotProduct_smul,
      smul_eq_mul, abs_mul, abs_of_pos hpos] at hb
    rw [le_div_iff₀ hpos, mul_comm]
    exact hb.trans (mul_le_of_le_one_right G.nontrivialSpectralRadius_nonneg hxx)
  · refine (G.nontrivialSpectralRadius_le_iff
      (mul_nonneg hd0 (secondEigenvalue_nonneg R))).2 fun i hi ↦ ?_
    obtain ⟨y, hy0, hy, hθ⟩ := exists_sum_eq_zero_mulVec_eq_adjEigenvalues_smul hd hi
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
    have hk : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by simp
    obtain ⟨v⟩ := ‹Nontrivial V›.to_nonempty
    rw [← (isRegularOfDegree_of_adjCount_eq_adjMatrix h) v, hk v]
  have hρ : (⊤ : SimpleGraph V).nontrivialSpectralRadius = 1 := by
    refine le_antisymm (((⊤ : SimpleGraph V).nontrivialSpectralRadius_le_iff zero_le_one).2
      fun i hi ↦ by rw [adjEigenvalues_top_of_ne_zero hi, abs_neg, abs_one]) ?_
    have := (⊤ : SimpleGraph V).abs_adjEigenvalues_le_nontrivialSpectralRadius
      (i := ⟨1, h2⟩) one_ne_zero
    rwa [adjEigenvalues_top_of_ne_zero one_ne_zero, abs_neg, abs_one] at this
  have key := card_mul_secondEigenvalue_eq_nontrivialSpectralRadius h
  rw [hρ, hdeg, Nat.cast_sub (by omega), Nat.cast_one] at key
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm, key])

end TauCeti
