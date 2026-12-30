/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.PowersetCard
public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Minor
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Weighted
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.Order.Hom.PowersetCard

/-!
# The rooted-forest theorem

For real edge weights `w` on a finite simple graph `G` and a set `R` of vertices, the principal
minor of the weighted Laplacian `L_w` on the vertices off `R` is the total weight of the spanning
forests rooted at `R`, the forests in which every component contains exactly one vertex of `R`:

`det L_w[V ∖ R] = ∑_{F rooted at R} ∏_{e ∈ F} w e`.

No sign condition on the weights and no connectivity of `G` is needed. For `R = univ` both sides
are `1`, the empty determinant and the weight of the empty forest; for `R = ∅` on a nonempty
vertex type both sides are `0`. For a single root `R = {q}` the forests rooted at `R` are the
spanning trees (`SimpleGraph.rootedForests_singleton`). With unit weights `L_w` is the Laplacian
of `G`, whose principal minor off `R` therefore counts the forests rooted at `R`, over every
commutative ring; deleting the row and the column of a single vertex, it counts the spanning trees
of `G` (Kirchhoff's matrix-tree theorem).

## Main results

* `SimpleGraph.det_submatrix_laplacian_weightMatrix`: the rooted-forest theorem.
* `SimpleGraph.det_submatrix_lapMatrix`: its case of unit weights, counting rooted forests, over
  every commutative ring.
* `SimpleGraph.det_submatrix_lapMatrix_eq_numSpanningTrees`: Kirchhoff's matrix-tree theorem, over
  every commutative ring.
* `SimpleGraph.sum_powersetCard_ite_mem_rootedForests`: a sum over the forests rooted at `R`, as a
  sum over the sets of `n - #R` chosen darts of an orientation.

## Implementation notes

The proof orients `G`, factors `L_w = B diag(w) Bᵀ` through the oriented incidence matrix `B`
(`SimpleGraph.orientedIncMatrix_mul_diagonal_mul_transpose`), and expands the principal minor by
the weighted Cauchy–Binet formula (`Matrix.det_mul_diagonal_mul_transpose_eq_sum_plucker_sq`) over
the sets `T` of `n - #R` chosen darts. The term of `T` is the square of the minor of `B` on the
rows off `R` and the columns `T`, times the weight of the edges under `T`; that square is `1` when
these edges form a forest rooted at `R` and `0` otherwise
(`SimpleGraph.det_submatrix_orientedIncMatrix_sq`). Every forest rooted at `R` has `n - #R` edges,
so it lies under exactly one such `T`. This expansion holds for weights in any commutative ring;
the unit-weight case applies it to `L = B Bᵀ` (`SimpleGraph.orientedIncMatrix_mul_transpose`).

## References

* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, Theorem 4.7, for unit weights and
  a nonempty proper set of roots.
* S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Algebraic
  Discrete Methods 3 (1982), 319–329.
-/

public section

open Finset Matrix TauCeti TauCeti.WeightedGraph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {K : Type*} [CommRing K]

/-- The weighted Cauchy–Binet term of a set `T` of `k` chosen darts in the expansion of the
principal minor of `B diag(w) Bᵀ` on the `k` vertices off `R` is the weight of the edges under `T`
if they form a forest rooted at `R`, and `0` otherwise. -/
private theorem plucker_sq_mul_prod_eq_ite (O : DoubledQuiver.Orientation G)
    [LinearOrder O.carrier] (w : Sym2 V → K) {R : Finset V} {k : ℕ}
    (e : Fin k ≃ {x // x ∉ R}) (T : Set.powersetCard O.carrier k) :
    plucker ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) id).row T ^ 2 *
        ∏ d ∈ (T : Finset O.carrier), w d.val.edge =
      if (T.val.image fun d => d.val.edge) ∈ G.rootedForests R then
        forestWeight w (T.val.image fun d => d.val.edge) else 0 := by
  rw [forestWeight_def, prod_image fun d _ d' _ h => O.edge_injective h]
  set c := Set.powersetCard.ofFinEmbEquiv.symm T
  -- The darts `c a` enumerate `T`.
  have himage : (univ.image fun i => (c i).val.edge) = T.val.image fun d => d.val.edge := by
    rw [← Set.powersetCard.image_ofFinEmbEquiv_symm_univ T, image_image]
    rfl
  -- The squared Plücker coordinate is the squared minor of `B` on the columns `T`.
  have hsq := det_submatrix_orientedIncMatrix_sq (K := K) e c
  rw [himage] at hsq
  have hminor : plucker ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) id).row T =
      ((G.orientedIncMatrix O K).submatrix (fun i => (e i).val) c).det := by
    rw [plucker_apply]
    refine congrArg det (ext fun i j => ?_)
    simp only [of_apply, row_apply, submatrix_apply, id_eq, c]
  rw [hminor]
  split_ifs at hsq ⊢ <;> linear_combination (∏ d ∈ T.val, w d.val.edge) * hsq

/-- Summing a function `f` of edge sets over the sets of `n - #R` chosen darts whose edges form a
forest rooted at `R` is summing it over the forests rooted at `R`: such a forest has `n - #R`
edges, and lies under exactly one set of chosen darts. -/
theorem sum_powersetCard_ite_mem_rootedForests {M : Type*} [AddCommMonoid M]
    (O : DoubledQuiver.Orientation G) [Fintype O.carrier] (f : Finset (Sym2 V) → M) {R : Finset V}
    {k : ℕ} (hk : k + #R = Fintype.card V) :
    ∑ T : Set.powersetCard O.carrier k,
        (if (T.val.image fun d => d.val.edge) ∈ G.rootedForests R then
          f (T.val.image fun d => d.val.edge) else 0) =
      ∑ F ∈ G.rootedForests R, f F := by
  classical
  rw [← sum_filter]
  refine sum_bij (fun T _ => T.val.image fun d => d.val.edge) (fun T hT => (mem_filter.1 hT).2)
    (fun T _ T' _ h => Subtype.ext (image_injective O.edge_injective h)) (fun F hF => ?_)
    (fun _ _ => rfl)
  -- The forest `F` lies under the set of chosen darts over its edges.
  have hFE := (mem_rootedForests.1 hF).1
  have himage : ((univ.filter fun d : O.carrier => d.val.edge ∈ F).image
      fun d => d.val.edge) = F := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨_, hd, hdx⟩ => hdx ▸ hd, fun hx => ?_⟩
    refine ⟨O.edgeEquiv.symm ⟨x, mem_edgeFinset.1 (hFE hx)⟩, ?_, ?_⟩ <;>
      simp only [O.edge_edgeEquiv_symm_apply, hx]
  have hcard : #(univ.filter fun d : O.carrier => d.val.edge ∈ F) = k := by
    have h := G.card_add_card_of_mem_rootedForests hF
    rw [← himage, card_image_of_injective _ O.edge_injective] at h
    omega
  exact ⟨⟨_, hcard⟩, mem_filter.2 ⟨mem_univ _, by rwa [himage]⟩, himage⟩

/-- **The weighted rooted-forest expansion.** If `L = B diag(w) Bᵀ` for every orientation of `G`,
`B` the oriented incidence matrix, then the principal minor of `L` on the vertices off `R` is the
total weight of the spanning forests rooted at `R`. -/
private theorem det_submatrix_eq_sum_rootedForests (w : Sym2 V → K) (R : Finset V)
    {L : Matrix V V K} (hL : ∀ (O : DoubledQuiver.Orientation G) [Fintype O.carrier],
      G.orientedIncMatrix O K * diagonal (fun d : O.carrier => w d.val.edge) *
        (G.orientedIncMatrix O K)ᵀ = L) :
    (L.submatrix (fun x : {x // x ∉ R} => x.val) fun x => x.val).det =
      ∑ F ∈ G.rootedForests R, forestWeight w F := by
  classical
  -- Orient `G` along a linear order of the vertices, and order the chosen darts.
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let O := DoubledQuiver.Orientation.ofLinearOrder G
  let := Fintype.ofFinite O.carrier
  let := LinearOrder.lift' (Fintype.equivFin O.carrier) (Fintype.equivFin O.carrier).injective
  have hk : Fintype.card {x // x ∉ R} + #R = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel R.card_le_univ]
  -- Expand `det (B diag(w) Bᵀ)[V ∖ R]` by the Cauchy–Binet formula over the sets of chosen darts.
  let e : Fin (Fintype.card {x // x ∉ R}) ≃ {x // x ∉ R} := (Fintype.equivFin _).symm
  set B := (G.orientedIncMatrix O K).submatrix (fun i => (e i).val) id
  have hB : (G.orientedIncMatrix O K * diagonal (fun d : O.carrier => w d.val.edge) *
      (G.orientedIncMatrix O K)ᵀ).submatrix (fun i => (e i).val) (fun i => (e i).val) =
        B * diagonal (fun d : O.carrier => w d.val.edge) * Bᵀ := by
    rw [transpose_submatrix, submatrix_mul_mul_submatrix]
  rw [← hL O, ← det_submatrix_equiv_self e, submatrix_submatrix, Function.comp_def, hB]
  -- `convert` reconciles the decidable-equality instance on the darts used by `diagonal`.
  convert (det_mul_diagonal_mul_transpose_eq_sum_plucker_sq B _).trans
    ((sum_congr rfl fun T _ => plucker_sq_mul_prod_eq_ite O w e T).trans
      (sum_powersetCard_ite_mem_rootedForests O (forestWeight w) hk))

variable (G)

/-- **The rooted-forest theorem.** For real edge weights `w` and every set `R` of vertices, the
principal minor of the weighted Laplacian `L_w` on the vertices off `R` is the total weight
`∑_F forestWeight w F` of the spanning forests `F` of `G` rooted at `R`, the weight of a forest
being the product `∏_{e ∈ F} w e` of the weights of its edges. -/
theorem det_submatrix_laplacian_weightMatrix (w : Sym2 V → ℝ) (R : Finset V) :
    ((laplacian (G.weightMatrix w)).submatrix (fun x : {x // x ∉ R} => x.val)
        fun x => x.val).det = ∑ F ∈ G.rootedForests R, forestWeight w F :=
  det_submatrix_eq_sum_rootedForests w R fun O _ =>
    orientedIncMatrix_mul_diagonal_mul_transpose O w

/-- **The rooted-forest theorem for unit weights.** Over every commutative ring, the principal minor
of the Laplacian on the vertices off `R` is the number of spanning forests of `G` rooted at `R`. -/
theorem det_submatrix_lapMatrix (K : Type*) [CommRing K] (R : Finset V) :
    ((G.lapMatrix K).submatrix (fun x : {x // x ∉ R} => x.val) fun x => x.val).det =
      #(G.rootedForests R) := by
  rw [det_submatrix_eq_sum_rootedForests (G := G) (fun _ => 1) R fun O _ => by
    rw [diagonal_one, Matrix.mul_one, orientedIncMatrix_mul_transpose]]
  simp

/-- **Kirchhoff's matrix-tree theorem.** Over every commutative ring, deleting the row and the
column of any vertex `q` from the Laplacian leaves a matrix whose determinant is the number of
spanning trees of `G`. -/
theorem det_submatrix_lapMatrix_eq_numSpanningTrees (K : Type*) [CommRing K] (q : V) :
    ((G.lapMatrix K).submatrix (fun x : {x // x ≠ q} => x.val) fun x => x.val).det =
      G.numSpanningTrees := by
  rw [← det_submatrix_equiv_self (Equiv.subtypeEquivRight fun x => by simp :
      {x // x ∉ ({q} : Finset V)} ≃ {x // x ≠ q}), submatrix_submatrix]
  simp only [Function.comp_def, Equiv.subtypeEquivRight_apply_coe]
  rw [G.det_submatrix_lapMatrix K, rootedForests_singleton, numSpanningTrees_def]

end SimpleGraph
