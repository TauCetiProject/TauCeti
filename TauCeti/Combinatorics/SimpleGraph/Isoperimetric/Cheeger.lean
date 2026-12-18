/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric.ExpanderFamily
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.FiedlerValue
public import TauCeti.Combinatorics.WeightedGraph.Cheeger
import TauCeti.Combinatorics.SimpleGraph.Spectrum

/-!
# The Cheeger inequality for the isoperimetric constant of a graph

For a finite simple graph `G` on `n` vertices with maximum degree `d`, isoperimetric constant
`h(G)` (`SimpleGraph.isoperimetricConstant`) and algebraic connectivity `a(G) = ν_{n-1}`
(`SimpleGraph.algebraicConnectivity`), the Cheeger inequality reads
`a(G) / 2 ≤ h(G) ≤ √(2 d a(G))`. Connectedness is not needed, and on at most one vertex all three
quantities are `0`.

The proof goes through the weighted Cheeger inequality `TauCeti.WeightedGraph.cheeger_inequality`
for the weight matrix `W = A + diag(d - deg)`, where `A` is the adjacency matrix of `G`. The loops
`diag(d - deg)` make every weighted degree equal to `d` without changing the Laplacian or any cut
weight, so the spectral gap of `W` is `a(G) / d`
(`SimpleGraph.fiedlerValue_eq_algebraicConnectivity_div`) and its Cheeger constant is `h(G) / d`.

For a `k`-regular graph `a(G) = k - θ₂`, so a family of connected `k`-regular graphs whose orders
tend to infinity is an expander family exactly when its spectral gaps `k - θ₂` are bounded away
from `0`.

## Main results

* `SimpleGraph.cutWeight_adjMatrix`: the cut weight of `S` for the adjacency matrix is the size
  `|∂S|` of the edge boundary.
* `SimpleGraph.cutWeight_adjMatrix_add_diagonal`: for `W = A + diag(c)`, the weighted degree is
  `deg + c`, the Laplacian is `G.lapMatrix ℝ`, and every cut weight is `|∂S|`.
* `SimpleGraph.cheegerConstant_eq_isoperimetricConstant_div`: a weight matrix of constant degree
  `k ≥ 0` whose cut weights are the boundary sizes of `G` has Cheeger constant `h(G) / k`.
* `SimpleGraph.isoperimetricConstant_bounds`: the Cheeger inequality
  `a(G) / 2 ≤ h(G) ≤ √(2 d a(G))`.
* `SimpleGraph.isoperimetricConstant_bounds_of_isRegularOfDegree`: for a `k`-regular graph on a
  nonempty vertex type, `(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`, where `θ₂` is the second largest
  adjacency eigenvalue.
* `SimpleGraph.isExpanderFamily_iff_spectralGap`: a family of connected `k`-regular graphs whose
  orders tend to infinity is an expander family if and only if its spectral gaps `k - θ₂` are
  bounded below by one positive constant.

## References

* G. Davidoff, P. Sarnak and A. Valette, *Elementary Number Theory, Group Theory, and Ramanujan
  Graphs*, London Mathematical Society Student Texts 55, Cambridge University Press, 2003,
  Definition 1.2.1, p. 12, Theorem 1.2.3, p. 13, and Corollary 1.2.4, p. 18.
* B. Nica, *A Brief Introduction to Spectral Graph Theory*, EMS Textbooks in Mathematics,
  European Mathematical Society, 2018, Theorem 11.7, p. 116, and Theorem 11.15, p. 118.

The proofs were written with AI assistance (Claude).
-/

public section

open Finset Matrix Filter TauCeti.WeightedGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The cut weight of a set `S` for the adjacency matrix of `G` is the size `|∂S|` of its edge
boundary. -/
@[simp]
theorem cutWeight_adjMatrix (S : Finset V) :
    cutWeight (G.adjMatrix ℝ) S = #(G.edgeBoundary S) := by
  rw [cutWeight_def, edgeBoundary_def, interedges, Rel.interedges, card_filter, sum_product]
  push_cast
  simp only [adjMatrix_apply]

/-- **The weighted dictionary.** For the weight matrix `A + diag(c)`, where `A` is the adjacency
matrix of `G`, the weighted degree is `deg + c`, the Laplacian is `G.lapMatrix ℝ`, and the cut
weight of every set `S` is the size `|∂S|` of its edge boundary. -/
theorem cutWeight_adjMatrix_add_diagonal (c : V → ℝ) :
    TauCeti.WeightedGraph.degree (G.adjMatrix ℝ + diagonal c) =
        (fun x ↦ (G.degree x : ℝ) + c x) ∧
      laplacian (G.adjMatrix ℝ + diagonal c) = G.lapMatrix ℝ ∧
      ∀ S : Finset V, cutWeight (G.adjMatrix ℝ + diagonal c) S = #(G.edgeBoundary S) :=
  ⟨by rw [degree_add, degree_diagonal]; exact funext fun x ↦ by rw [Pi.add_apply, degree_adjMatrix],
    by rw [laplacian_add_diagonal, laplacian_adjMatrix],
    fun S ↦ by rw [cutWeight_add_diagonal, cutWeight_adjMatrix]⟩

/-- **The Cheeger constant of a weight with constant degree.** If every weighted degree of `W` is
the same `k ≥ 0` and the cut weights of `W` are the boundary sizes `|∂S|` of `G`, then the Cheeger
constant of `W` is `h(G) / k`. (For `k = 0` both sides are `0`, and on at most one vertex both
sides are `0` as well.) -/
theorem cheegerConstant_eq_isoperimetricConstant_div {W : Matrix V V ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hD : TauCeti.WeightedGraph.degree W = fun _ ↦ k)
    (hcut : ∀ S, cutWeight W S = #(G.edgeBoundary S)) :
    cheegerConstant W = G.isoperimetricConstant / k := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    rw [cheegerConstant_of_subsingleton, G.isoperimetricConstant_of_card_lt_two hV, zero_div]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hvol (T : Finset V) : graphVolume W T = k * #T := by
    rw [graphVolume_def, hD, sum_const, nsmul_eq_mul, mul_comm]
  -- A set `T` with `2 |T| ≤ n` has conductance `|∂T| / (k |T|)`.
  have hcond (T : Finset V) (hT : 2 * #T ≤ Fintype.card V) :
      conductance W T = #(G.edgeBoundary T) / #T / k := by
    have hTc : (#T : ℝ) ≤ #Tᶜ := by
      rw [card_compl]
      exact_mod_cast (by omega : #T ≤ Fintype.card V - #T)
    rw [conductance_def, hvol, hvol, min_eq_left (mul_le_mul_of_nonneg_left hTc hk), hcut,
      div_div, mul_comm k]
  have hcompl (T : Finset V) : conductance W Tᶜ = conductance W T := by
    rw [conductance_def, conductance_def, hcut, hcut, card_edgeBoundary_compl, compl_compl,
      min_comm]
  refine le_antisymm ?_ (le_cheegerConstant fun S hS hSu ↦ ?_)
  · obtain ⟨S, hS, hS2, hh⟩ := G.exists_isoperimetricConstant_eq hV
    have hSu : S ≠ univ := by
      rintro rfl
      rw [card_univ] at hS2
      omega
    rw [hh, ← hcond S hS2]
    exact cheegerConstant_le_conductance W hS hSu
  · rcases le_or_gt (2 * #S) (Fintype.card V) with h2 | h2
    · rw [hcond S h2]
      gcongr
      exact G.isoperimetricConstant_le hS h2
    · have h2' : 2 * #Sᶜ ≤ Fintype.card V := by
        rw [card_compl]
        omega
      have hSc : Sᶜ.Nonempty := (compl_ne_univ_iff_nonempty Sᶜ).1 (by rwa [compl_compl])
      rw [← hcompl, hcond Sᶜ h2']
      gcongr
      exact G.isoperimetricConstant_le hSc h2'

/-- **The Cheeger inequality.** A finite simple graph with maximum degree `d`, isoperimetric
constant `h(G)` and algebraic connectivity `a(G)` satisfies `a(G) / 2 ≤ h(G) ≤ √(2 d a(G))`. The
graph need not be connected; on at most one vertex all three quantities are `0`. -/
theorem isoperimetricConstant_bounds :
    G.algebraicConnectivity / 2 ≤ G.isoperimetricConstant ∧
      G.isoperimetricConstant ≤ √(2 * G.maxDegree * G.algebraicConnectivity) := by
  rcases lt_or_ge (Fintype.card V) 2 with hV | hV
  · simp [G.algebraicConnectivity_of_lt_two hV, G.isoperimetricConstant_of_card_lt_two hV]
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rcases (Nat.zero_le G.maxDegree).eq_or_lt with hd | hd
  · -- Without edges, `a(G) ≤ n deg v / (n - 1) = 0` and `h(G) ≤ deg v = 0`.
    have hv : G.degree v = 0 := by
      have := G.degree_le_maxDegree v
      omega
    have ha := G.algebraicConnectivity_le_card_mul_degree_div v
    have hh := G.isoperimetricConstant_le_degree v
    rw [hv, Nat.cast_zero, mul_zero, zero_div] at ha
    rw [hv, Nat.cast_zero] at hh
    rw [← hd, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero]
    exact ⟨by linarith [G.isoperimetricConstant_nonneg], hh⟩
  have hd' : (0 : ℝ) < G.maxDegree := by exact_mod_cast hd
  obtain ⟨hD, hL, hcut⟩ :=
    G.cutWeight_adjMatrix_add_diagonal fun v ↦ (G.maxDegree : ℝ) - G.degree v
  have hD' : TauCeti.WeightedGraph.degree
      (G.adjMatrix ℝ + diagonal fun v ↦ (G.maxDegree : ℝ) - G.degree v) =
        fun _ ↦ (G.maxDegree : ℝ) := by
    rw [hD]
    exact funext fun v ↦ add_sub_cancel _ _
  obtain ⟨h1, h2, -⟩ := cheeger_inequality ((isWeightedGraph_adjMatrix G).add_diagonal fun v ↦
    sub_nonneg.2 (Nat.cast_le.2 (G.degree_le_maxDegree v)))
  rw [G.fiedlerValue_eq_algebraicConnectivity_div hd'.le hD' hL,
    G.cheegerConstant_eq_isoperimetricConstant_div hd'.le hD' hcut] at h1 h2
  constructor
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hd'] at h1
    linarith
  · rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hd'] at h2
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    refine le_of_mul_le_mul_right ?_ hd'
    linear_combination h2

variable {G} in
/-- **The Cheeger inequality for regular graphs.** A `k`-regular graph on a nonempty vertex type,
with second largest adjacency eigenvalue `θ₂`, satisfies
`(k - θ₂) / 2 ≤ h(G) ≤ √(2 k (k - θ₂))`. (On one vertex, `k = 0` and all quantities are `0`.) -/
theorem isoperimetricConstant_bounds_of_isRegularOfDegree [Nonempty V] {k : ℕ}
    (hG : G.IsRegularOfDegree k) :
    (k - G.secondAdjEigenvalue) / 2 ≤ G.isoperimetricConstant ∧
      G.isoperimetricConstant ≤ √(2 * k * (k - G.secondAdjEigenvalue)) := by
  rw [← hG.algebraicConnectivity_eq, ← hG.maxDegree_eq]
  exact G.isoperimetricConstant_bounds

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
    have hε2 := (Real.le_sqrt' hε).1
      ((h m hm).trans (isoperimetricConstant_bounds_of_isRegularOfDegree (hr m)).2)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · -- `ε ≤ k - θ₂ ≤ 2 h` gives `ε / 2 ≤ h`.
    rintro ⟨ε, hε, h⟩
    refine ⟨hc, hr, hn, ε / 2, by positivity, fun m hm ↦ ?_⟩
    have : Nonempty (V m) := (hc m).nonempty
    linarith [h m hm, (isoperimetricConstant_bounds_of_isRegularOfDegree (hr m)).1]

end SimpleGraph
