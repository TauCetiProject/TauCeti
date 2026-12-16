/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import TauCeti.Combinatorics.SimpleGraph.SpectralDetermination
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Data.Fintype.Fiber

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

* `SimpleGraph.isCompleteMultipartite_compl_iff`: the complement of `G` is complete multipartite
  exactly when adjacency in `G` is transitive on distinct vertices.
* `SimpleGraph.IsCompleteMultipartite.adj_iff_ne_and_reachable`: if the complement of `G` is
  complete multipartite, then distinct reachable vertices of `G` are adjacent.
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

/-! ### Transitive adjacency -/

section Transitive

variable {V : Type*} {G : SimpleGraph V}

/-- The complement of `G` is complete multipartite exactly when adjacency in `G` is transitive on
distinct vertices: `G` is a disjoint union of complete graphs. -/
theorem isCompleteMultipartite_compl_iff :
    Gᶜ.IsCompleteMultipartite ↔ ∀ ⦃u v w⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := by
  have hcompl (u v : V) : ¬Gᶜ.Adj u v ↔ u = v ∨ G.Adj u v := by
    rw [compl_adj]
    tauto
  refine ⟨fun h u v w huv hvw hne ↦ ?_, fun h ↦ ⟨fun u v w huv hvw ↦ ?_⟩⟩
  · exact ((hcompl u w).1 (h.trans u v w ((hcompl u v).2 (.inr huv))
      ((hcompl v w).2 (.inr hvw)))).resolve_left hne
  · rw [hcompl] at huv hvw ⊢
    grind

/-- If the complement of `G` is complete multipartite, then two vertices of `G` are adjacent
exactly when they are distinct and in the same connected component. -/
theorem IsCompleteMultipartite.adj_iff_ne_and_reachable (h : Gᶜ.IsCompleteMultipartite) {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ G.Reachable u v := by
  refine ⟨fun huv ↦ ⟨huv.ne, huv.reachable⟩, fun ⟨hne, ⟨p⟩⟩ ↦ ?_⟩
  have key {a b : V} (p : G.Walk a b) : a ≠ b → G.Adj a b := by
    induction p with
    | nil => exact fun h ↦ (h rfl).elim
    | @cons a c b hac _ ih =>
      intro hab
      rcases eq_or_ne c b with rfl | hcb
      · exact hac
      · exact isCompleteMultipartite_compl_iff.1 h hac (ih hcb) hab
  exact key p hne

end Transitive

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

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
  · have hadj : G.Adj u v ↔ G.Reachable u v := by simp [h.adj_iff_ne_and_reachable, huv]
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
  have hA := G.isHermitian_adjMatrix ℝ
  have hA1 : (G.adjMatrix ℝ + (1 : ℝ) • 1).IsHermitian :=
    hA.add (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hL : (G.adjMatrix ℝ + (1 : ℝ) • 1).charpoly.roots = G.adjSpectrum.map (· + 1) := by
    rw [hA1.roots_charpoly_eq_eigenvalues₀, hA.eigenvalues₀_add_smul_one 1 hA1, adjSpectrum_def,
      adjEigenvalues_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ ↦ by simp [Pi.add_apply]
  have hdiag (d : G.ConnectedComponent → ℝ) : (∏ c, (X - C (d c))).roots = univ.val.map d := by
    simpa only [Multiset.map_map, Function.comp_def, prod_map_val] using
      roots_multiset_prod_X_sub_C (univ.val.map d)
  -- `Nᵀ N` and `N Nᵀ` have the same nonzero eigenvalues.
  have hroots := congrArg roots
    (charpoly_mul_comm' (componentIncMatrix G)ᵀ (componentIncMatrix G))
  rw [← adjMatrix_add_one_eq h, componentIncMatrix_mul_transpose,
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    roots_X_pow, roots_X_pow, hL, charpoly_diagonal, hdiag] at hroots
  have hfilter := congrArg (Multiset.filter (· ≠ 0)) hroots
  have hzero (m : ℕ) : (m • ({0} : Multiset ℝ)).filter (· ≠ 0) = 0 := by
    simp [Multiset.nsmul_singleton, Multiset.filter_eq_nil, Multiset.mem_replicate]
  rw [Multiset.filter_add, Multiset.filter_add, hzero, hzero, zero_add, zero_add] at hfilter
  rw [hfilter, Multiset.filter_eq_self.2]
  intro x hx
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx
  induction c using ConnectedComponent.ind with | _ v => ?_
  have : Nonempty {w // G.connectedComponentMk w = G.connectedComponentMk v} := ⟨⟨v, rfl⟩⟩
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-! ### Spectral determination -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype W] [DecidableEq W]
  [DecidableRel H.Adj] in
/-- Two disjoint unions of complete graphs are isomorphic when their components correspond with
equal sizes. -/
private theorem nonempty_iso_of_card_component_eq [Finite V] [Finite W]
    (hG : Gᶜ.IsCompleteMultipartite) (hH : Hᶜ.IsCompleteMultipartite)
    (σ : G.ConnectedComponent ≃ H.ConnectedComponent)
    (hσ : ∀ c, Nat.card {w // H.connectedComponentMk w = σ c} =
      Nat.card {v // G.connectedComponentMk v = c}) : Nonempty (G ≃g H) := by
  let e (c : G.ConnectedComponent) :
      {v // G.connectedComponentMk v = c} ≃ {w // H.connectedComponentMk w = σ c} :=
    (Finite.card_eq.1 (hσ c).symm).some
  let φ : V ≃ W := (Equiv.sigmaFiberEquiv G.connectedComponentMk).symm.trans
    ((σ.sigmaCongr e).trans (Equiv.sigmaFiberEquiv H.connectedComponentMk))
  have hφ (v : V) : H.connectedComponentMk (φ v) = σ (G.connectedComponentMk v) :=
    (e (G.connectedComponentMk v) ⟨v, rfl⟩).property
  refine ⟨⟨φ, fun {u v} ↦ ?_⟩⟩
  rw [hG.adj_iff_ne_and_reachable, hH.adj_iff_ne_and_reachable, φ.injective.ne_iff,
    ← ConnectedComponent.eq, ← ConnectedComponent.eq, hφ, hφ, σ.injective.eq_iff]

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
