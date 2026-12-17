/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Data.Fintype.Fiber
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Disjoint unions of complete graphs are determined by their spectra

A graph is a disjoint union of complete graphs when adjacency is transitive on distinct vertices,
that is, when its complement is complete multipartite. Two vertices are then adjacent exactly when
they are distinct and in the same connected component. So `A + I = Nᵀ N`, where `A` is the
adjacency matrix and `N` is the incidence matrix of components and vertices, and `N Nᵀ` is the
diagonal matrix of the sizes of the components. Two facts follow.

* `A + I` is positive semidefinite. Conversely, if `A + I` is positive semidefinite, then so is
  its principal submatrix at `u`, `v`, `w` with `u ∼ v ∼ w`, which has determinant `-1` unless
  `u = w` or `u ∼ w`. So disjoint unions of complete graphs are the graphs with all adjacency
  eigenvalues at least `-1`.
* The nonzero eigenvalues of `A + I` are the sizes of the components. So the adjacency spectrum
  determines these sizes, hence the graph.

## Main results

* `SimpleGraph.isCompleteMultipartite_compl_iff_forall_neg_one_le_adjEigenvalues`: the complement
  of `G` is complete multipartite exactly when all adjacency eigenvalues of `G` are at least `-1`.
* `SimpleGraph.isDeterminedByAdjSpectrum_of_isCompleteMultipartite_compl`: disjoint unions of
  complete graphs are determined by their adjacency spectra.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Proposition 14.4.5, p. 208.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### The incidence matrix of components and vertices -/

open scoped Classical in
/-- The incidence matrix of the connected components and the vertices of a graph. -/
private noncomputable def componentIncMatrix (G : SimpleGraph V) :
    Matrix G.ConnectedComponent V ℝ :=
  Matrix.of fun c v ↦ if G.connectedComponentMk v = c then 1 else 0

open scoped Classical in
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem componentIncMatrix_apply (c : G.ConnectedComponent) (v : V) :
    componentIncMatrix G c v = if G.connectedComponentMk v = c then 1 else 0 := by
  rw [componentIncMatrix, of_apply]

/-- For a disjoint union of complete graphs, `A + I = Nᵀ N`. -/
private theorem adjMatrix_add_one_eq (h : Gᶜ.IsCompleteMultipartite) :
    G.adjMatrix ℝ + (1 : ℝ) • 1 = (componentIncMatrix G)ᵀ * componentIncMatrix G := by
  classical
  ext u v
  rw [Matrix.mul_apply]
  simp only [transpose_apply, componentIncMatrix_apply, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true, ConnectedComponent.eq, one_smul]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hadj : G.Adj u v ↔ G.Reachable u v := by
      simp [adj_iff_ne_and_reachable_of_isCompleteMultipartite_compl h, huv]
    simp [huv, hadj]

omit [DecidableEq V] in
/-- The product `N Nᵀ` is the diagonal matrix of the sizes of the components. -/
private theorem componentIncMatrix_mul_transpose (G : SimpleGraph V)
    [DecidableEq G.ConnectedComponent] :
    componentIncMatrix G * (componentIncMatrix G)ᵀ =
      diagonal fun c ↦ (Nat.card {v // G.connectedComponentMk v = c} : ℝ) := by
  classical
  ext c d
  rw [Matrix.mul_apply]
  simp only [transpose_apply, componentIncMatrix_apply, diagonal_apply]
  split_ifs with hcd
  · subst hcd
    simp [← ite_and, Fintype.card_subtype]
  · refine sum_eq_zero fun v _ ↦ ?_
    by_cases hv : G.connectedComponentMk v = c <;> simp_all

/-- **Disjoint unions of complete graphs are the graphs with all adjacency eigenvalues at least
`-1`.** -/
theorem isCompleteMultipartite_compl_iff_forall_neg_one_le_adjEigenvalues :
    Gᶜ.IsCompleteMultipartite ↔ ∀ i, -1 ≤ G.adjEigenvalues i := by
  rw [forall_le_adjEigenvalues_iff_posSemidef, neg_smul, sub_neg_eq_add]
  refine ⟨fun h ↦ ?_, fun h ↦ isCompleteMultipartite_compl_iff.2 fun u v w huv hvw hne ↦ ?_⟩
  · rw [adjMatrix_add_one_eq h, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  · by_contra huw
    have hdet := (h.submatrix ![u, v, w]).det_nonneg
    rw [det_fin_three] at hdet
    simp [huv, hvw, huw, huv.symm, hvw.symm, huv.ne, hvw.ne, hne, huv.ne',
      hvw.ne', hne.symm, G.adj_comm w u] at hdet
    norm_num at hdet

/-- For a disjoint union of complete graphs, the sizes of the components are the nonzero
eigenvalues of `A + I`. -/
private theorem map_card_component_eq_filter (h : Gᶜ.IsCompleteMultipartite) :
    univ.val.map (fun c : G.ConnectedComponent ↦
        (Nat.card {v // G.connectedComponentMk v = c} : ℝ)) =
      (G.adjSpectrum.map (· + 1)).filter (· ≠ 0) := by
  classical
  have hdiag (d : G.ConnectedComponent → ℝ) : (∏ c, (X - C (d c))).roots = univ.val.map d := by
    simpa only [Multiset.map_map, Function.comp_def, prod_map_val] using
      roots_multiset_prod_X_sub_C (univ.val.map d)
  -- `Nᵀ N` and `N Nᵀ` have the same nonzero eigenvalues.
  have hfilter :=
    charpoly_roots_filter_ne_zero_mul_eq (componentIncMatrix G)ᵀ (componentIncMatrix G)
  rw [← adjMatrix_add_one_eq h, componentIncMatrix_mul_transpose,
    roots_charpoly_adjMatrix_add_smul_one, charpoly_diagonal, hdiag] at hfilter
  rw [hfilter, Multiset.filter_eq_self.2]
  intro x hx
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
  induction c using ConnectedComponent.ind with | _ v => ?_
  have : Nonempty {w // G.connectedComponentMk w = G.connectedComponentMk v} := ⟨⟨v, rfl⟩⟩
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-! ### Spectral determination -/

/-- **Disjoint unions of complete graphs are determined by their adjacency spectra**: these are
the graphs whose complement is complete multipartite. -/
theorem isDeterminedByAdjSpectrum_of_isCompleteMultipartite_compl
    (hG : Gᶜ.IsCompleteMultipartite) : G.IsDeterminedByAdjSpectrum := by
  classical
  rw [isDeterminedByAdjSpectrum_iff]
  intro H _ h
  have hH : Hᶜ.IsCompleteMultipartite := by
    rw [isCompleteMultipartite_compl_iff_forall_neg_one_le_adjEigenvalues] at hG ⊢
    have hmem : ∀ θ ∈ G.adjSpectrum, -1 ≤ θ := by simpa [adjSpectrum_def] using hG
    rw [← h] at hmem
    exact fun i ↦ hmem _ (H.adjSpectrum_def ▸ Multiset.mem_map_of_mem _ (mem_univ_val i))
  obtain ⟨σ, hσ⟩ := Function.exists_equiv_of_map_univ_eq <|
    (map_card_component_eq_filter hH).trans (h ▸ (map_card_component_eq_filter hG).symm)
  exact nonempty_iso_of_card_component_eq hH hG σ fun c ↦
    Nat.cast_injective (R := ℝ) (congrFun hσ c)

end SimpleGraph
