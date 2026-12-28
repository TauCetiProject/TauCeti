/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Period
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# When adjacency eigenvalues fail to detect an odd cycle

A triangle makes a graph nonbipartite. Adding a disjoint component illustrates three
limitations of the period and eigenvalue criteria for bipartiteness in Brouwer and Haemers,
*Spectra of Graphs*, §3.4, p. 46, Proposition 3.4.1 and the preceding paragraph.

* A single edge has period two at both ends even in the presence of the triangle.
* A square supplies the eigenvalue `-2`, the negative of the Perron root of the whole graph.
* A hexagon makes the set of eigenvalues symmetric about zero. The multiplicities still
  detect the triangle, since `2` occurs twice and `-2` only once.

The last computation combines `SimpleGraph.adjSpectrum_sum` with the Fourier formula
`SimpleGraph.adjSpectrum_cycleGraph` for the eigenvalues of a cycle.
-/

public section

open SimpleGraph Matrix Real Polynomial

namespace TauCeti.BipartiteSpectrumExample

/-- The triangle obstructs a two-colouring whatever the other component is. -/
private theorem not_isBipartite_triangle_sum {V : Type*} {G : SimpleGraph V} :
    ¬ (cycleGraph 3 ⊕g G).IsBipartite := by
  intro h
  have ht : (cycleGraph 3).IsBipartite := Colorable.of_sum_left h
  exact (by decide : ¬ (Even 3 ∨ 3 = 1)) (isBipartite_cycleGraph_iff.mp ht)

/-- Without connectedness, period two at a vertex need not imply bipartiteness.
Here `cycleGraph 2` is a single edge. -/
theorem not_isBipartite_and_period_eq_two_triangle_sum_edge :
    let G := cycleGraph 3 ⊕g cycleGraph 2
    ¬ G.IsBipartite ∧ ∀ v : Fin 2, (G.adjMatrix ℝ).period (.inr v) = 2 := by
  refine ⟨not_isBipartite_triangle_sum, fun v ↦ ?_⟩
  have h : ((cycleGraph 3 ⊕g cycleGraph 2).adjMatrix ℝ).returnLengths (.inr v) =
      ((cycleGraph 2).adjMatrix ℝ).returnLengths v := by
    ext k
    simp [adjMatrix_sum, fromBlocks_diagonal_pow]
  rw [period_def, h, ← period_def]
  exact (connected_cycleGraph_add_one (n := 1)).period_adjMatrix_eq_two
    (isBipartite_cycleGraph_iff.mpr (.inl (by decide))) v

/-- The triangle and square together are two-regular. -/
theorem isRegularOfDegree_triangle_sum_square
    {_ : (cycleGraph 3 ⊕g cycleGraph 4).LocallyFinite} :
    (cycleGraph 3 ⊕g cycleGraph 4).IsRegularOfDegree 2 := by
  rintro (v | v)
  · rw [degree_sum_inl]
    exact isRegularOfDegree_cycleGraph (by decide) v
  · rw [degree_sum_inr]
    exact isRegularOfDegree_cycleGraph (by decide) v

/-- The all-ones vector is a positive eigenvector for `2`, yet `-2` also occurs despite
the triangle. Thus connectedness matters in the criterion using the negative Perron root. -/
theorem not_isBipartite_and_neg_two_mem_spectrum_triangle_sum_square :
    let G := cycleGraph 3 ⊕g cycleGraph 4
    ¬ G.IsBipartite ∧ G.adjMatrix ℝ *ᵥ 1 = (2 : ℝ) • 1 ∧ -2 ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  refine ⟨not_isBipartite_triangle_sum, ?_, ?_⟩
  · simpa using isRegularOfDegree_triangle_sum_square.adjMatrix_mulVec_one (R := ℝ)
  · rw [← mem_adjSpectrum_iff, adjSpectrum_sum, Multiset.mem_add]
    right
    have hb : (cycleGraph 4).IsBipartite := isBipartite_cycleGraph_iff.mpr (.inl (by decide))
    have h := (connected_cycleGraph_add_one (n := 3)).isBipartite_iff_smallestEigenvalue_eq
      (isRegularOfDegree_cycleGraph (by decide)) |>.mp hb
    simpa [h] using (cycleGraph 4).smallestEigenvalue_mem_adjSpectrum

/-- The adjacency eigenvalues of the hexagon, listed by decreasing Fourier index. -/
theorem adjSpectrum_hexagon :
    (cycleGraph 6).adjSpectrum = 1 ::ₘ -1 ::ₘ -2 ::ₘ -1 ::ₘ 1 ::ₘ 2 ::ₘ 0 := by
  rw [adjSpectrum_cycleGraph (by decide)]
  have hr : Multiset.range 6 = 5 ::ₘ 4 ::ₘ 3 ::ₘ 2 ::ₘ 1 ::ₘ 0 ::ₘ 0 := by
    simp [Multiset.range_succ]
  rw [hr]
  norm_num [show 2 * π * 5 / 6 = 2 * π - π / 3 by ring,
    show 2 * π * 4 / 6 = π / 3 + π by ring, show 2 * π * 3 / 6 = π by ring,
    show 2 * π * 2 / 6 = π - π / 3 by ring, show 2 * π / 6 = π / 3 by ring,
    cos_two_pi_sub, cos_add_pi, cos_pi_sub, cos_pi_div_three]

/-- The triangle adds another copy of `2` and two copies of `-1` to the hexagon's spectrum. -/
theorem adjSpectrum_triangle_sum_hexagon :
    (cycleGraph 3 ⊕g cycleGraph 6).adjSpectrum =
      2 ::ₘ -1 ::ₘ -1 ::ₘ 1 ::ₘ -1 ::ₘ -2 ::ₘ -1 ::ₘ 1 ::ₘ 2 ::ₘ 0 := by
  have e : cycleGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) := by
    rw [cycleGraph_three_eq_top]
  rw [adjSpectrum_sum, adjSpectrum_hexagon, e.adjSpectrum_eq, adjSpectrum_top]
  norm_num [-Multiset.add_cons, Multiset.cons_add]

/-- The factored characteristic polynomial displays the asymmetric multiplicities. -/
theorem charpoly_triangle_sum_hexagon :
    ((cycleGraph 3 ⊕g cycleGraph 6).adjMatrix ℝ).charpoly =
      (X - 2) ^ 2 * (X + 2) * (X - 1) ^ 2 * (X + 1) ^ 4 := by
  rw [charpoly_adjMatrix_eq_prod, adjSpectrum_triangle_sum_hexagon]
  simp [C_ofNat]
  ring

/-- The two extreme eigenvalues have different algebraic multiplicities. -/
theorem rootMultiplicity_triangle_sum_hexagon :
    let p := ((cycleGraph 3 ⊕g cycleGraph 6).adjMatrix ℝ).charpoly
    p.rootMultiplicity 2 = 2 ∧ p.rootMultiplicity (-2) = 1 := by
  dsimp only
  simp only [← count_roots, ← adjSpectrum_eq_roots_charpoly, adjSpectrum_triangle_sum_hexagon]
  norm_num [Multiset.count_cons]

/-- Symmetry of the set of eigenvalues alone does not imply bipartiteness. -/
theorem not_isBipartite_and_spectrum_symmetric_triangle_sum_hexagon :
    let G := cycleGraph 3 ⊕g cycleGraph 6
    ¬ G.IsBipartite ∧ ∀ μ : ℝ, -μ ∈ spectrum ℝ (G.adjMatrix ℝ) ↔
      μ ∈ spectrum ℝ (G.adjMatrix ℝ) := by
  refine ⟨not_isBipartite_triangle_sum, fun μ ↦ ?_⟩
  simp [← mem_adjSpectrum_iff, adjSpectrum_triangle_sum_hexagon, neg_eq_iff_eq_neg]
  tauto

end TauCeti.BipartiteSpectrumExample
