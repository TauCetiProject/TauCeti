/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedGraph.SpectralGap
import TauCeti.Combinatorics.WeightedGraph.Laplacian.Spectrum

/-!
# The normalized Laplacian of a simple graph: trace and extreme eigenvalues

For a simple graph `G` on `n` vertices, the normalized Laplacian is
`𝓛 = TauCeti.WeightedGraph.normalizedLaplacian (G.adjMatrix ℝ)`. When every degree is positive
and `n ≥ 2`, its second smallest eigenvalue is the spectral gap
`λ₁ = TauCeti.WeightedGraph.fiedlerValue (G.adjMatrix ℝ)`. For `n < 2`, the spectral gap is `0`.

## Main results

* `SimpleGraph.fiedlerValue_adjMatrix_le_one`: a graph that is not complete has `λ₁ ≤ 1`.
* `SimpleGraph.fiedlerValue_adjMatrix_top`: the complete graph on `n` vertices has
  `λ₁ = n / (n - 1)`.
* `SimpleGraph.normalizedLaplacian_bounds`: for a graph without isolated vertices on `n`
  vertices, `tr 𝓛 = n`; `λ₁ = n / (n - 1)` exactly for the complete graph; `λ₁ ≤ 1` otherwise;
  and the largest eigenvalue of `𝓛` is at least `n / (n - 1)`.

The statement of `SimpleGraph.normalizedLaplacian_bounds` is adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), `ASGT/SpanningTreesAndResistance/RandomWalk.lean`
(`normalizedLaplacian_bounds`).

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997: Lemma 1.7(i)–(iii), pp. 6–7.
* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press, 2010: Theorem 7.7.2,
  pp. 213–214.
-/

public section

open Finset Matrix TauCeti TauCeti.WeightedGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple graph that is not complete has spectral gap at most `1`
(Chung, Lemma 1.7(iii)). -/
theorem fiedlerValue_adjMatrix_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G ≠ ⊤) :
    fiedlerValue (G.adjMatrix ℝ) ≤ 1 := by
  obtain ⟨s, t, hst, hadj⟩ := ne_top_iff_exists_not_adj.1 hG
  exact fiedlerValue_le_one G.isWeightedGraph_adjMatrix hst (by simp [hadj])

/-- The complete graph on `n` vertices has spectral gap `n / (n - 1)`
(Chung, Lemma 1.7(ii)); for `n ≤ 1` both sides are `0`. -/
@[simp↓] theorem fiedlerValue_adjMatrix_top :
    fiedlerValue ((⊤ : SimpleGraph V).adjMatrix ℝ) =
      Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · rw [fiedlerValue_eq_zero_of_card_lt_two hV]
    have hc : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
    rcases hc with hc | hc <;> simp [hc]
  have hn : (1 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have hdeg (i : V) :
      WeightedGraph.degree ((⊤ : SimpleGraph V).adjMatrix ℝ) i = Fintype.card V - 1 := by
    rw [degree_adjMatrix, complete_graph_degree, Nat.cast_sub (by omega), Nat.cast_one]
  -- Every admissible function has Rayleigh quotient `n / (n - 1)`.
  have hray (g : V → ℝ) (hg : g ≠ 0)
      (hgd : ∑ i, WeightedGraph.degree ((⊤ : SimpleGraph V).adjMatrix ℝ) i * g i = 0) :
      g ⬝ᵥ (laplacian ((⊤ : SimpleGraph V).adjMatrix ℝ) *ᵥ g) /
        ∑ i, WeightedGraph.degree ((⊤ : SimpleGraph V).adjMatrix ℝ) i * g i ^ 2 =
        Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
    have hsum : ∑ i, g i = 0 := by
      simp only [hdeg, ← mul_sum] at hgd
      exact (mul_eq_zero.1 hgd).resolve_left (sub_pos.2 hn).ne'
    have hsq : ∑ i, g i ^ 2 ≠ 0 := by
      simpa [dotProduct, pow_two] using dotProduct_self_eq_zero.not.2 hg
    have hJ : (of (1 : V → V → ℝ)) *ᵥ g = 0 := by
      funext i
      simpa [mulVec, dotProduct] using hsum
    have hL : laplacian ((⊤ : SimpleGraph V).adjMatrix ℝ) *ᵥ g = (Fintype.card V : ℝ) • g := by
      rw [laplacian_adjMatrix, lapMatrix_top, sub_mulVec, hJ, sub_zero, natCast_mulVec]
    have hnum : g ⬝ᵥ (laplacian ((⊤ : SimpleGraph V).adjMatrix ℝ) *ᵥ g) =
        Fintype.card V * ∑ i, g i ^ 2 := by
      rw [hL, dotProduct_smul]
      simp [dotProduct, pow_two]
    simp only [hdeg, ← mul_sum]
    rw [hnum, mul_div_mul_right _ _ hsq]
  obtain ⟨s, t, hst⟩ := Fintype.exists_pair_of_one_lt_card hV
  have hg0 : (Pi.single s (1 : ℝ) - Pi.single t 1 : V → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 s
    simp [hst] at this
  have hgd0 : ∑ i, WeightedGraph.degree ((⊤ : SimpleGraph V).adjMatrix ℝ) i *
      (Pi.single s (1 : ℝ) - Pi.single t 1 : V → ℝ) i = 0 := by
    rw [← dotProduct]
    simp only [dotProduct_sub, dotProduct_single, hdeg, mul_one, sub_self]
  exact le_antisymm
    ((fiedlerValue_le (isWeightedGraph_adjMatrix _) hg0 hgd0).trans_eq (hray _ hg0 hgd0))
    (le_fiedlerValue hg0 hgd0 fun g hg hgd ↦ (hray g hg hgd).ge)

/-- A complete graph on `n` vertices has spectral gap `n / (n - 1)`, for every decidability
instance on its adjacency relation. -/
theorem fiedlerValue_adjMatrix_of_eq_top {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G = ⊤) :
    fiedlerValue (G.adjMatrix ℝ) = Fintype.card V / ((Fintype.card V : ℝ) - 1) := by
  subst hG
  convert @fiedlerValue_adjMatrix_top V _ ‹DecidableEq V›

/-- **The trace and the extreme normalized eigenvalues** (Chung, Lemma 1.7(i)–(iii);
Cvetković–Rowlinson–Simić, Theorem 7.7.2). For a simple graph `G` without isolated vertices on
`n` vertices, with normalized Laplacian `𝓛` and spectral gap `λ₁`: the trace of `𝓛` is `n`;
`λ₁ = n / (n - 1)` exactly when `G` is complete; `λ₁ ≤ 1` when `G` is not complete; and the
largest eigenvalue of `𝓛` is at least `n / (n - 1)`. A graph without isolated vertices has
`n = 0` or `n ≥ 2`. For `n = 0`, the graph is complete, the spectral gap, trace and
supremum are `0`, and the assertion for noncomplete graphs holds vacuously. -/
theorem normalizedLaplacian_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, 0 < G.degree v) :
    (normalizedLaplacian (G.adjMatrix ℝ)).trace = Fintype.card V ∧
      (fiedlerValue (G.adjMatrix ℝ) = Fintype.card V / ((Fintype.card V : ℝ) - 1) ↔ G = ⊤) ∧
      (G ≠ ⊤ → fiedlerValue (G.adjMatrix ℝ) ≤ 1) ∧
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
        ⨆ i, (isHermitian_normalizedLaplacian (G.isSymm_adjMatrix)).eigenvalues i) := by
  have hdeg (i : V) : 0 < WeightedGraph.degree (G.adjMatrix ℝ) i := by
    rw [degree_adjMatrix]
    exact_mod_cast h i
  have hloop (i : V) : G.adjMatrix ℝ i i = 0 := by simp
  refine ⟨trace_normalizedLaplacian_eq_card hdeg hloop,
    ⟨fun heq ↦ ?_, fiedlerValue_adjMatrix_of_eq_top⟩, G.fiedlerValue_adjMatrix_le_one,
    card_div_le_iSup_eigenvalues_normalizedLaplacian G.isSymm_adjMatrix hdeg hloop⟩
  by_contra hG
  obtain ⟨s, t, hst, -⟩ := ne_top_iff_exists_not_adj.1 hG
  have hn : (1 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.one_lt_card_iff.2 ⟨s, t, hst⟩
  have hle := G.fiedlerValue_adjMatrix_le_one hG
  rw [heq, div_le_one (sub_pos.2 hn)] at hle
  linarith

end SimpleGraph
