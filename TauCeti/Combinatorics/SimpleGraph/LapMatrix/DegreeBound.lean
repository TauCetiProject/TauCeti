/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Analysis.Matrix.Eigenvalues.DiagonalSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.QuadraticForm
import TauCeti.Data.Matrix.DotProduct

/-!
# Grone's bound on partial sums of Laplacian eigenvalues

Let `G` be a finite simple graph with Laplacian eigenvalues `ν₁ ≥ ν₂ ≥ ⋯`, and let `Z` be a set of
`m` vertices. Let `h` be the number of connected components of the subgraph induced on `Z` that
have an edge leaving `Z` (`SimpleGraph.componentsAdjCompl`). Then

`h + ∑_{z ∈ Z} d(z) ≤ ν₁ + ⋯ + νₘ`

(`SimpleGraph.card_add_sum_degree_le`). The components counted by `h` are those that are not
connected components of `G`. If some edge leaves `Z` then `h ≥ 1`
(`SimpleGraph.one_add_sum_degree_le_of_adj`); in a connected graph this holds for every nonempty
proper `Z`, and taking for `Z` the `m` vertices of largest degree gives Grone's inequality
`1 + d₁ + ⋯ + dₘ ≤ ν₁ + ⋯ + νₘ` for `1 ≤ m < n`
(`SimpleGraph.Preconnected.one_add_sum_degree_le`). The term `h` cannot be replaced by the number
of all components of the induced subgraph: for `Z` the whole vertex set both sums are twice the
number of edges. The prefix sum of length one is the largest eigenvalue
(`SimpleGraph.prefixSum_one_lapEigenvalues`).

## Proof outline

Let `L` be the Laplacian. Without the term `h` the bound is Schur's inequality for the diagonal
entries `d(z)` of `L`. The refinement
`Matrix.PosSemidef.sum_re_diag_add_sum_compl_le_prefixSum_eigenvalues₀` is applied to the indicator
vectors `1_C` of the components `C` counted by `h`. No edge joins two components, so these vectors
are orthogonal for the form of `L`. At a vertex `v` outside `Z` the vector `L 1_C` is `-x_v`, where
`x_v` is the number of neighbours of `v` in `C`, and the form of `L` at `1_C` is the number
`b = ∑_{v ∉ Z} x_v > 0` of edges leaving `C`. The contribution of `C` is therefore
`∑_{v ∉ Z} x_v² / b ≥ ∑_{v ∉ Z} x_v / b = 1`.

Brouwer and Haemers factor `L` in blocks and estimate the trace of `B⁻¹ D`, for the principal block
`B` of `L` on `Z`, after reducing to connected graphs. The projection argument here needs neither
the reduction nor the inverse. It was first formalized by Vasily Ilin in Tau Ceti pull request
55462, for the columns of the positive square root of `L`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 3.10.1 and its second proof, pp. 58–59.
* R. Grone, *Eigenvalues and the degree sequences of graphs*, Linear and Multilinear Algebra 39
  (1995), 133–136.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- The components of the subgraph induced on `s` that have an edge to a vertex outside `s`. -/
def componentsAdjCompl (s : Set V) : Set (G.induce s).ConnectedComponent :=
  {c | ∃ v : s, (G.induce s).connectedComponentMk v = c ∧ ∃ w ∉ s, G.Adj v w}

theorem mem_componentsAdjCompl {s : Set V} {c : (G.induce s).ConnectedComponent} :
    c ∈ G.componentsAdjCompl s ↔
      ∃ v : s, (G.induce s).connectedComponentMk v = c ∧ ∃ w ∉ s, G.Adj v w :=
  Iff.rfl

section Finite

variable [Finite V] {Z : Finset V}

private theorem vertsFinset_subset (c : (G.induce (Z : Set V)).ConnectedComponent) :
    c.vertsFinset ⊆ Z :=
  coe_subset.mp c.coe_vertsFinset_subset

/-- A vertex of `Z` outside a component `c` of the induced subgraph has no neighbour in `c`. -/
private theorem card_filter_adj_vertsFinset_eq_zero [DecidableRel G.Adj]
    {c : (G.induce (Z : Set V)).ConnectedComponent} {v : V} (hvZ : v ∈ Z)
    (hv : v ∉ c.vertsFinset) : #{w ∈ c.vertsFinset | G.Adj v w} = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ hw ↦
    ConnectedComponent.not_adj_of_mem_vertsFinset (mem_coe.mpr hvZ) hv hw)

end Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Z : Finset V}

variable (G) in
/-- The prefix sum of length one of the Laplacian eigenvalues is the largest eigenvalue. -/
theorem prefixSum_one_lapEigenvalues [Nonempty V] :
    TauCeti.prefixSum 1 G.lapEigenvalues = G.largestLapEigenvalue := by
  rw [← zero_add 1, TauCeti.prefixSum_succ Fintype.card_pos, TauCeti.prefixSum_zero, zero_add,
    largestLapEigenvalue_def]

/-- The indicator vectors of two components of an induced subgraph are orthogonal for the
Laplacian form. -/
private theorem indicator_vertsFinset_dotProduct_mulVec_eq_zero
    {c d : (G.induce (Z : Set V)).ConnectedComponent} (hcd : c ≠ d) :
    (c.vertsFinset : Set V).indicator 1 ⬝ᵥ
      (G.lapMatrix ℝ *ᵥ (d.vertsFinset : Set V).indicator 1) = 0 := by
  rw [indicator_one_dotProduct]
  refine sum_eq_zero fun v hv ↦ ?_
  have hvd : v ∉ d.vertsFinset := fun h ↦
    hcd (ConnectedComponent.eq_of_mem_image_val_supp (ConnectedComponent.mem_vertsFinset.mp hv)
      (ConnectedComponent.mem_vertsFinset.mp h))
  rw [G.lapMatrix_mulVec_indicator_apply_of_notMem hvd,
    card_filter_adj_vertsFinset_eq_zero (vertsFinset_subset c hv) hvd, Nat.cast_zero,
    neg_zero]

/-- The Laplacian form at the indicator vector of a component of the induced subgraph counts the
edges from outside `Z` to the component. -/
private theorem indicator_vertsFinset_dotProduct_mulVec_self
    (c : (G.induce (Z : Set V)).ConnectedComponent) :
    (c.vertsFinset : Set V).indicator 1 ⬝ᵥ
        (G.lapMatrix ℝ *ᵥ (c.vertsFinset : Set V).indicator 1) =
      ∑ v ∈ Zᶜ, (#{w ∈ c.vertsFinset | G.Adj v w} : ℝ) := by
  rw [dotProduct_mulVec_lapMatrix_indicator, card_interedges_comm, card_interedges_eq_sum,
    Nat.cast_sum]
  refine (sum_subset (compl_subset_compl.mpr (vertsFinset_subset c)) fun v hv hvZ ↦ ?_).symm
  rw [card_filter_adj_vertsFinset_eq_zero (by simpa using hvZ) (mem_compl.mp hv),
    Nat.cast_zero]

/-- A component of the induced subgraph with an edge leaving `Z` contributes at least one. -/
private theorem one_le_sum_compl_sq_div {c : (G.induce (Z : Set V)).ConnectedComponent} {v w : V}
    (hv : v ∈ c.vertsFinset) (hw : w ∉ Z) (hvw : G.Adj v w) :
    1 ≤ ∑ u ∈ Zᶜ, (#{x ∈ c.vertsFinset | G.Adj u x} : ℝ) ^ 2 /
      ∑ u ∈ Zᶜ, (#{x ∈ c.vertsFinset | G.Adj u x} : ℝ) := by
  have hpos : 0 < ∑ u ∈ Zᶜ, (#{x ∈ c.vertsFinset | G.Adj u x} : ℝ) :=
    sum_pos' (fun _ _ ↦ Nat.cast_nonneg _) ⟨w, mem_compl.mpr hw,
      Nat.cast_pos.mpr (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hvw.symm⟩⟩)⟩
  rw [← sum_div, one_le_div hpos]
  exact sum_le_sum fun u _ ↦ mod_cast Nat.le_self_pow two_ne_zero _

variable (G)

/-- **Grone's degree bound**, in the form of Brouwer and Haemers. For a set `Z` of vertices, the
number of components of the subgraph induced on `Z` that have an edge to a vertex outside `Z`, plus
the sum of the degrees of the vertices of `Z`, is at most the sum of the `#Z` largest Laplacian
eigenvalues. -/
theorem card_add_sum_degree_le (Z : Finset V) :
    ((G.componentsAdjCompl (Z : Set V)).ncard : ℝ) + ∑ z ∈ Z, (G.degree z : ℝ) ≤
      TauCeti.prefixSum #Z G.lapEigenvalues := by
  set ι := G.componentsAdjCompl (Z : Set V)
  have := Fintype.ofFinite ι
  have h := (G.posSemidef_lapMatrix ℝ).sum_re_diag_add_sum_compl_le_prefixSum_eigenvalues₀ Z
    (f := fun c : ι ↦ (c.val.vertsFinset : Set V).indicator 1)
    (fun c v hv ↦ Set.indicator_of_notMem (fun h ↦ hv (vertsFinset_subset c.val h)) _)
    (fun c d hcd ↦ by
      simpa using indicator_vertsFinset_dotProduct_mulVec_eq_zero (Subtype.coe_ne_coe.mpr hcd))
  simp only [RCLike.re_to_real, lapMatrix_apply_self, star_trivial,
    indicator_vertsFinset_dotProduct_mulVec_self] at h
  rw [add_comm, lapEigenvalues_def]
  refine (add_le_add_right ?_ _).trans h
  rw [sum_comm, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← card_univ, ← nsmul_one]
  refine card_nsmul_le_sum _ _ _ fun ⟨c, ⟨v, hvZ⟩, hvc, w, hw, hvw⟩ _ ↦ ?_
  have hv : v ∈ c.vertsFinset :=
    ConnectedComponent.mem_vertsFinset.mpr
      (ConnectedComponent.mem_image_val_supp_iff.mpr ⟨hvZ, hvc⟩)
  refine (one_le_sum_compl_sq_div hv hw hvw).trans_eq (sum_congr rfl fun u hu ↦ ?_)
  rw [G.lapMatrix_mulVec_indicator_apply_of_notMem
      fun h ↦ mem_compl.mp hu (vertsFinset_subset c h), norm_neg, Real.norm_natCast]

variable {G}

/-- If an edge joins a vertex of `Z` to a vertex outside `Z`, then one plus the sum of the degrees
of the vertices of `Z` is at most the sum of the `#Z` largest Laplacian eigenvalues. -/
theorem one_add_sum_degree_le_of_adj {v w : V} (hv : v ∈ Z) (hw : w ∉ Z) (hvw : G.Adj v w) :
    1 + ∑ z ∈ Z, (G.degree z : ℝ) ≤ TauCeti.prefixSum #Z G.lapEigenvalues := by
  refine (add_le_add_left ?_ _).trans (G.card_add_sum_degree_le Z)
  have : (G.componentsAdjCompl (Z : Set V)).Nonempty := ⟨_, ⟨v, hv⟩, rfl, w, hw, hvw⟩
  exact mod_cast this.ncard_pos (Set.toFinite _)

/-- **Grone's inequality** for connected graphs: for every nonempty proper set `Z` of vertices, one
plus the sum of the degrees of the vertices of `Z` is at most the sum of the `#Z` largest Laplacian
eigenvalues. For `Z` the `m` vertices of largest degree this is
`1 + d₁ + ⋯ + dₘ ≤ ν₁ + ⋯ + νₘ`. -/
theorem Preconnected.one_add_sum_degree_le (hG : G.Preconnected) (hZ : Z.Nonempty)
    (hZu : Z ≠ univ) :
    1 + ∑ z ∈ Z, (G.degree z : ℝ) ≤ TauCeti.prefixSum #Z G.lapEigenvalues := by
  obtain ⟨v, hv⟩ := hZ
  obtain ⟨w, hw⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hZu)
  obtain ⟨a, ha, b, hb, hab⟩ := hG.exists_adj_of_mem_of_notMem (mem_coe.mpr hv) (mem_coe.not.mpr hw)
  exact one_add_sum_degree_le_of_adj (mem_coe.mp ha) (mem_coe.not.mp hb) hab

end SimpleGraph
