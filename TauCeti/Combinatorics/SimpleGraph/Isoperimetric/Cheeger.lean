/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.FiedlerValue
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.WeightedGraph.Cheeger

/-!
# The Cheeger inequality for finite simple graphs

For a finite simple graph `G` on `n` vertices with maximum degree `Δ`, algebraic connectivity
`a(G) = ν_{n-1}` and isoperimetric constant `h(G)`, the Cheeger inequality says
`a(G) / 2 ≤ h(G) ≤ √(2 Δ a(G))`. For a `k`-regular graph `a(G) = k - θ₂`, so
`(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`. Hence a family of connected `k`-regular graphs whose
orders tend to infinity is an expander family exactly when its spectral gaps `k - θ₂` are bounded
away from `0`. No connectedness and no lower bound on the number of vertices is needed for the
general bound `a(G) / 2 ≤ h(G) ≤ √(2 Δ a(G))`: a disconnected graph, and a graph on at most one
vertex, has `a(G) = 0 = h(G)`. The `k`-regular form needs a nonempty vertex type, since
`a(G) = k - θ₂` fails for the empty graph.

The inequality is deduced from the Cheeger inequality for weighted graphs,
`TauCeti.WeightedGraph.cheeger_inequality`. The adjacency matrix `A` of `G` counts the edges
leaving a set of vertices as its cut weight (`SimpleGraph.cutWeight_adjMatrix`), and loops change
neither the cut weights nor the Laplacian. So `W = A + diag(Δ - deg)`, the adjacency matrix
with a loop of weight `Δ - deg v` at each vertex `v`, is a weighted graph in which every vertex
has degree `Δ`, whose Laplacian is `G.lapMatrix ℝ` and whose cut weights are the boundary sizes.
For a weight of constant degree `k ≥ 0` whose cut weights are the boundary sizes, the Cheeger
constant is `h(G) / k` (`SimpleGraph.cheegerConstant_eq_isoperimetricConstant_div`), and the
spectral gap is `a(G) / k` when the Laplacian is `G.lapMatrix ℝ`
(`SimpleGraph.fiedlerValue_eq_algebraicConnectivity_div`). The weighted bounds `λ₁ ≤ 2 h` and
`h² / 2 ≤ λ₁` for `W` are then the two bounds for `G`.

## Main results

* `SimpleGraph.cutWeight_adjMatrix`: the cut weight of `S` for the adjacency matrix is `|∂S|`.
* `SimpleGraph.cheegerConstant_eq_isoperimetricConstant_div`: a weight matrix of constant degree
  `k ≥ 0` whose cut weights are the boundary sizes of `G` has Cheeger constant `h(G) / k`.
* `SimpleGraph.algebraicConnectivity_le_two_mul_isoperimetricConstant`: `a(G) ≤ 2 h(G)`.
* `SimpleGraph.isoperimetricConstant_sq_le_two_mul_maxDegree_mul_algebraicConnectivity`:
  `h(G)² ≤ 2 Δ a(G)`.
* `SimpleGraph.isoperimetricConstant_bounds`: **the Cheeger inequality**,
  `a(G) / 2 ≤ h(G) ≤ √(2 Δ a(G))`.
* `SimpleGraph.IsRegularOfDegree.isoperimetricConstant_bounds`: for a `k`-regular graph,
  `(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`.
* `SimpleGraph.isExpanderFamily_iff_spectralGap`: a family of connected `k`-regular graphs whose
  orders tend to infinity is an expander family if and only if its spectral gaps `k - θ₂` are
  bounded below by one positive constant.

## References

* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics (2018),
  Theorem 11.7, p. 116, and Theorem 11.15, p. 118.
* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory and Ramanujan
  Graphs*, London Math. Soc. Student Texts 55, Cambridge University Press (2003),
  Theorem 1.2.3, p. 13, and Corollary 1.2.4, p. 18.
* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, §2.2.
-/

public section

open Finset Matrix Filter TauCeti.WeightedGraph

namespace SimpleGraph

section Cheeger

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The weighted dictionary -/

/-- The cut weight of a set of vertices for the adjacency matrix of a simple graph is the size
of its edge boundary. -/
@[simp] theorem cutWeight_adjMatrix (S : Finset V) :
    cutWeight (G.adjMatrix ℝ) S = #(G.edgeBoundary S) := by
  rw [cutWeight_def, edgeBoundary_def, card_interedges_eq_sum, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [adjMatrix_apply, sum_boole]

/-- **The Cheeger constant of a weight with constant degree.** If every degree of the weight
matrix `W` is the same `k ≥ 0` and the cut weights of `W` are the sizes of the edge boundaries of
`G`, then the Cheeger constant of `W` is the isoperimetric constant of `G` divided by `k`. (For
`k = 0`, and on at most one vertex, both sides are `0`.) -/
theorem cheegerConstant_eq_isoperimetricConstant_div {W : Matrix V V ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hD : TauCeti.WeightedGraph.degree W = fun _ ↦ k)
    (hcut : ∀ S, cutWeight W S = #(G.edgeBoundary S)) :
    cheegerConstant W = G.isoperimetricConstant / k := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [cheegerConstant_of_subsingleton, G.isoperimetricConstant_of_card_lt_two
      ((Fintype.card_le_one_iff_subsingleton.2 hV).trans_lt one_lt_two), zero_div]
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.2 hV
  -- The conductance of `S` is `|∂S| / (k min (|S|, |Sᶜ|))`.
  have hcond (S : Finset V) :
      conductance W S = #(G.edgeBoundary S) / (k * min (#S : ℝ) (#Sᶜ : ℝ)) := by
    simp only [conductance_def, hcut, graphVolume_def, hD, sum_const, nsmul_eq_mul,
      mul_min_of_nonneg _ _ hk, mul_comm k]
  -- For an admissible set `S`, `2 |S| ≤ n`, this is `(|∂S| / |S|) / k`.
  have hadm (S : Finset V) (hS : 2 * #S ≤ Fintype.card V) :
      conductance W S = #(G.edgeBoundary S) / #S / k := by
    rw [hcond, min_eq_left (Nat.cast_le.2 (by rw [card_compl]; omega)), div_div, mul_comm k]
  refine le_antisymm ?_ (le_cheegerConstant fun S hS hSu ↦ ?_)
  · -- A set attaining the isoperimetric constant has conductance `h(G) / k`.
    obtain ⟨S, hS, hS2, hh⟩ := G.exists_isoperimetricConstant_eq hn
    have hSu : S ≠ univ := by
      rintro rfl
      rw [card_univ] at hS2
      omega
    exact (cheegerConstant_le_conductance W hS hSu).trans_eq (by rw [hadm S hS2, hh])
  · -- Every nonempty proper set, or its complement, is admissible with the same boundary size.
    rcases le_total (2 * #S) (Fintype.card V) with h | h
    · rw [hadm S h]
      gcongr
      exact G.isoperimetricConstant_le hS h
    · have hc : 2 * #Sᶜ ≤ Fintype.card V := by
        rw [card_compl]
        omega
      have hSc : Sᶜ.Nonempty := (compl_ne_univ_iff_nonempty Sᶜ).1 (by rwa [compl_compl])
      rw [hcond, min_eq_right (Nat.cast_le.2 (by rw [card_compl]; omega)),
        ← G.card_edgeBoundary_compl S, mul_comm k, ← div_div]
      gcongr
      exact G.isoperimetricConstant_le hSc hc

/-! ### The Cheeger inequality -/

/-- The weight `A + diag(Δ - deg)`, the adjacency matrix with a loop of weight `Δ - deg v` at each
vertex `v`, has every degree equal to the maximum degree `Δ` of `G`. -/
private theorem degree_adjMatrix_add_diagonal_maxDegree :
    TauCeti.WeightedGraph.degree
        (G.adjMatrix ℝ + diagonal fun v ↦ (G.maxDegree - G.degree v : ℝ)) =
      fun _ ↦ (G.maxDegree : ℝ) := by
  ext v
  simp

/-- The weight `A + diag(Δ - deg)` is a weighted graph: its loop weights are nonnegative. -/
private theorem isWeightedGraph_adjMatrix_add_diagonal_maxDegree :
    TauCeti.IsWeightedGraph
      (G.adjMatrix ℝ + diagonal fun v ↦ (G.maxDegree - G.degree v : ℝ)) :=
  G.isWeightedGraph_adjMatrix.add_diagonal fun v ↦
    sub_nonneg.2 (Nat.cast_le.2 (G.degree_le_maxDegree v))

/-- The spectral gap of the weight `A + diag(Δ - deg)` is `a(G) / Δ`. -/
private theorem fiedlerValue_adjMatrix_add_diagonal_maxDegree :
    fiedlerValue (G.adjMatrix ℝ + diagonal fun v ↦ (G.maxDegree - G.degree v : ℝ)) =
      G.algebraicConnectivity / G.maxDegree :=
  G.fiedlerValue_eq_algebraicConnectivity_div (Nat.cast_nonneg _)
    G.degree_adjMatrix_add_diagonal_maxDegree (by simp)

/-- The Cheeger constant of the weight `A + diag(Δ - deg)` is `h(G) / Δ`. -/
private theorem cheegerConstant_adjMatrix_add_diagonal_maxDegree :
    cheegerConstant (G.adjMatrix ℝ + diagonal fun v ↦ (G.maxDegree - G.degree v : ℝ)) =
      G.isoperimetricConstant / G.maxDegree :=
  G.cheegerConstant_eq_isoperimetricConstant_div (Nat.cast_nonneg _)
    G.degree_adjMatrix_add_diagonal_maxDegree fun S ↦ by simp

/-- A graph of maximum degree `0` has algebraic connectivity `0` and isoperimetric constant `0`:
it has no edges, so on two or more vertices it is disconnected. -/
private theorem algebraicConnectivity_eq_zero_and_isoperimetricConstant_eq_zero
    (h : G.maxDegree = 0) : G.algebraicConnectivity = 0 ∧ G.isoperimetricConstant = 0 := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · exact ⟨G.algebraicConnectivity_of_lt_two hV, G.isoperimetricConstant_of_card_lt_two hV⟩
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card V)
  have hh : G.isoperimetricConstant = 0 := le_antisymm
    ((G.isoperimetricConstant_le_degree v).trans (by simpa [h] using G.degree_le_maxDegree v))
    G.isoperimetricConstant_nonneg
  refine ⟨le_antisymm (not_lt.1 fun ha ↦ ?_) G.algebraicConnectivity_nonneg, hh⟩
  have := (G.isoperimetricConstant_pos_iff_connected hV).2
    ((G.algebraicConnectivity_pos_iff_connected hV).1 ha)
  rw [hh] at this
  exact lt_irrefl 0 this

/-- **The Cheeger inequality, lower bound.** The algebraic connectivity of a finite simple graph
is at most twice its isoperimetric constant. -/
theorem algebraicConnectivity_le_two_mul_isoperimetricConstant :
    G.algebraicConnectivity ≤ 2 * G.isoperimetricConstant := by
  rcases (Nat.zero_le G.maxDegree).eq_or_lt with h | h
  · obtain ⟨ha, hh⟩ := G.algebraicConnectivity_eq_zero_and_isoperimetricConstant_eq_zero h.symm
    rw [ha, hh, mul_zero]
  have := fiedlerValue_le_two_mul_cheegerConstant
    G.isWeightedGraph_adjMatrix_add_diagonal_maxDegree
  rwa [G.fiedlerValue_adjMatrix_add_diagonal_maxDegree,
    G.cheegerConstant_adjMatrix_add_diagonal_maxDegree, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (Nat.cast_pos.2 h)] at this

/-- **The Cheeger inequality, upper bound.** The square of the isoperimetric constant of a finite
simple graph is at most twice its maximum degree times its algebraic connectivity. -/
theorem isoperimetricConstant_sq_le_two_mul_maxDegree_mul_algebraicConnectivity :
    G.isoperimetricConstant ^ 2 ≤ 2 * G.maxDegree * G.algebraicConnectivity := by
  rcases (Nat.zero_le G.maxDegree).eq_or_lt with h | h
  · obtain ⟨ha, hh⟩ := G.algebraicConnectivity_eq_zero_and_isoperimetricConstant_eq_zero h.symm
    simp [ha, hh]
  have hΔ : (0 : ℝ) < G.maxDegree := Nat.cast_pos.2 h
  have := cheegerConstant_sq_div_two_le_fiedlerValue
    G.isWeightedGraph_adjMatrix_add_diagonal_maxDegree
  rw [G.fiedlerValue_adjMatrix_add_diagonal_maxDegree,
    G.cheegerConstant_adjMatrix_add_diagonal_maxDegree] at this
  field_simp at this
  nlinarith

/-- **The Cheeger inequality.** A finite simple graph with maximum degree `Δ`, algebraic
connectivity `a(G) = ν_{n-1}` and isoperimetric constant `h(G)` has
`a(G) / 2 ≤ h(G) ≤ √(2 Δ a(G))`. -/
theorem isoperimetricConstant_bounds :
    G.algebraicConnectivity / 2 ≤ G.isoperimetricConstant ∧
      G.isoperimetricConstant ≤ √(2 * G.maxDegree * G.algebraicConnectivity) :=
  ⟨by linarith [G.algebraicConnectivity_le_two_mul_isoperimetricConstant],
    Real.le_sqrt_of_sq_le
      G.isoperimetricConstant_sq_le_two_mul_maxDegree_mul_algebraicConnectivity⟩

variable {G} in
/-- **The Cheeger inequality for regular graphs.** A `k`-regular graph on a nonempty vertex type
with second adjacency eigenvalue `θ₂` and isoperimetric constant `h(G)` has
`(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`. -/
theorem IsRegularOfDegree.isoperimetricConstant_bounds [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    (k - G.secondAdjEigenvalue) / 2 ≤ G.isoperimetricConstant ∧
      G.isoperimetricConstant ≤ √(2 * k * (k - G.secondAdjEigenvalue)) := by
  have := G.isoperimetricConstant_bounds
  rwa [hG.algebraicConnectivity_eq, hG.maxDegree_eq] at this

end Cheeger

/-! ### The spectral characterization of expander families -/

/-- **Expander families are spectral.** A family of connected `k`-regular graphs whose orders tend
to infinity is an expander family if and only if its spectral gaps `k - θ₂` are bounded below by
one positive constant on the members with at least two vertices. -/
theorem isExpanderFamily_iff_spectralGap {k : ℕ} {V : ℕ → Type*} [∀ m, Fintype (V m)]
    [∀ m, DecidableEq (V m)] {X : ∀ m, SimpleGraph (V m)} [∀ m, DecidableRel (X m).Adj]
    (hc : ∀ m, (X m).Connected) (hr : ∀ m, (X m).IsRegularOfDegree k)
    (hn : Tendsto (fun m ↦ Fintype.card (V m)) atTop atTop) :
    IsExpanderFamily k X ↔
      ∃ ε > 0, ∀ m, 2 ≤ Fintype.card (V m) → ε ≤ k - (X m).secondAdjEigenvalue := by
  constructor
  · -- `ε ≤ h ≤ √(2 k (k - θ₂))` gives `ε² / (2 k) ≤ k - θ₂`.
    intro hX
    obtain ⟨ε, hε, h⟩ := hX.exists_pos_le
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 hX.pos
    refine ⟨ε ^ 2 / (2 * k), by positivity, fun m hm ↦ ?_⟩
    have : Nonempty (V m) := (hc m).nonempty
    have hε2 := (Real.le_sqrt' hε).1 ((h m hm).trans (hr m).isoperimetricConstant_bounds.2)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · -- `ε ≤ k - θ₂ ≤ 2 h` gives `ε / 2 ≤ h`.
    rintro ⟨ε, hε, h⟩
    refine ⟨hc, hr, hn, ε / 2, by positivity, fun m hm ↦ ?_⟩
    have : Nonempty (V m) := (hc m).nonempty
    linarith [h m hm, (hr m).isoperimetricConstant_bounds.1]

end SimpleGraph
