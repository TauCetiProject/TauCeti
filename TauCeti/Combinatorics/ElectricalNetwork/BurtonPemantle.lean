/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.TransferCurrent
public import TauCeti.Combinatorics.ElectricalNetwork.UniformSpanningTree
import TauCeti.Combinatorics.ElectricalNetwork.GroundedIncMatrix
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.ExteriorPower.Plucker.Determinantal

/-!
# The transfer-current theorem

The edges of the weighted uniform spanning tree `N.ust` of a finite connected network `N` form a
determinantal process, whose kernel is the transfer-current matrix `Y`: the probability that the
tree contains distinct edges `e₁, …, e_k`, each given with either orientation, is
`det (Y(e_i, e_j))`. This is the *transfer-current theorem* of Burton and Pemantle. It is proved
here in its generating form, `E ∏_i ([e_i ∈ T] + t_i) = det (Y(e_i, e_j) + diag t)` for all real
`t_i`, which also gives the probabilities of the mixed events in which some edges lie in the tree
and others do not.

Loops and pairs of conductance `0` are allowed among the `e_i`: no spanning tree contains them,
and their columns of `(Y(e_i, e_j))` vanish.

As `Y` has the principal minors of a positive semidefinite matrix, the Hadamard–Fischer inequality
turns the theorem into the *negative correlation* of disjoint edge sets: the probability that the
tree contains `S₁ ∪ S₂` is at most the product of the probabilities that it contains `S₁` and that
it contains `S₂`.

## Main statements

* `TauCeti.ElectricalNetwork.integral_ust_prod_add_eq_det`: the transfer-current theorem in
  generating form.
* `TauCeti.ElectricalNetwork.ust_real_forall_mem_eq_det`: the transfer-current theorem.
* `TauCeti.ElectricalNetwork.ust_real_forall_mem_iff_eq_det`: the probability that exactly the
  prescribed ones among given distinct edges lie in the tree, as a determinant.
* `TauCeti.ElectricalNetwork.ust_real_forall_notMem_eq_det`: the probability that the tree avoids
  distinct edges `e₁, …, e_k` is `det (1 - Y(e_i, e_j))`.
* `TauCeti.ElectricalNetwork.ust_real_mem`: the edge probabilities `P(e ∈ T) = Y(e, e)`.
* `TauCeti.ElectricalNetwork.ust_real_mem_and_mem`: the case of two edges,
  `P(e, f ∈ T) = P(e ∈ T) P(f ∈ T) - Y(e, f) Y(f, e)`.
* `TauCeti.ElectricalNetwork.two_mul_sum_ust_real_mem`: Foster's sum `∑ₑ c(e) R(e)` is the expected
  number of edges of the tree.
* `TauCeti.ElectricalNetwork.ust_real_union_subset_le`: disjoint edge sets are negatively
  correlated, on every network.

## Implementation notes

For an orientation of the graph of `N`, the squared maximal minors of the weighted grounded
incidence matrix are the weights of the spanning trees, so the determinantal identity for
projections `Matrix.sum_plucker_sq_mul_prod_eq` applies to that matrix.

## References

* R. Burton and R. Pemantle, *Local characteristics, entropy and limit theorems for spanning trees
  and domino tilings via transfer-impedances*, Ann. Probab. 21 (1993), 1329–1371, Theorem 1.1.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §4.2, (4.5) and negative correlation, p. 108;
  Exercise 4.41, p. 131.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167–212, §§5–6.
-/

public section

open Finset Matrix MeasureTheory SimpleGraph

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinantal identity for the weighted grounded incidence matrix, read on the spanning
trees: for a set `S` of chosen darts, the weighted sum over the spanning trees `T` of
`∏_{d ∈ S} ([d ∈ T] + x_d)` is `Z det (Y + diag x)_{S, S}`. -/
private theorem sum_prod_edgeCond_mul_prod_dart [Nonempty V] [DecidableRel N.graph.Adj]
    (O : DoubledQuiver.Orientation N.graph) (S : Finset O.carrier) (x : O.carrier → ℝ) :
    ∑ T ∈ N.graph.spanningTrees, (∏ e ∈ T, N.edgeCond e) *
        ∏ d ∈ S, ((if d.val.edge ∈ T then 1 else 0) + x d) =
      (∑ T ∈ N.graph.spanningTrees, ∏ e ∈ T, N.edgeCond e) *
        (((Matrix.of fun d d' : O.carrier => N.transferCurrent d.val.toProd d'.val.toProd) +
          diagonal x).submatrix (fun d : S => d.val) fun d : S => d.val).det := by
  obtain ⟨z⟩ := ‹Nonempty V›
  let := Fintype.ofFinite O.carrier
  let := LinearOrder.lift' (Fintype.equivFin O.carrier) (Fintype.equivFin O.carrier).injective
  let r : Fin (Fintype.card {x // x ≠ z}) ≃ {x // x ≠ z} := (Fintype.equivFin _).symm
  set A := N.groundedIncMatrix O z
  have hk : Fintype.card {x // x ≠ z} + #{z} = Fintype.card V := by
    have := Fintype.card_pos_iff.2 ⟨z⟩
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_unique, card_singleton]
    omega
  -- Enumerating the rows of `A` changes neither its Gram determinant nor its projection.
  have hAA : A.submatrix r id * (A.submatrix r id)ᵀ = (A * Aᵀ).submatrix r r := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  have hQ : (A.submatrix r id)ᵀ * (A.submatrix r id * (A.submatrix r id)ᵀ)⁻¹ * A.submatrix r id =
      Aᵀ * (A * Aᵀ)⁻¹ * A := by
    rw [hAA, inv_submatrix_equiv, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_id_id]
  have h := sum_plucker_sq_mul_prod_eq (A.submatrix r id) S x
  rw [hQ, hAA, det_submatrix_equiv_self, det_groundedIncMatrix_mul_transpose] at h
  rw [← N.det_submatrix_transpose_groundedIncMatrix_mul_inv_mul_add_diagonal O z,
    ← rootedForests_singleton z, ← sum_powersetCard_ite_mem_rootedForests O _ hk,
    rootedForests_singleton]
  -- `convert` and `congr!` reconcile the decidable-equality instances on the darts.
  convert h using 1
  · refine sum_congr rfl fun s _ => ?_
    rw [plucker_groundedIncMatrix_sq, ite_mul, zero_mul]
    simp only [O.edge_injective.mem_finset_image]
    congr!
  · congr!

/-- The transfer-current theorem in generating form for chosen darts of an orientation. -/
private theorem integral_ust_prod_add_eq_det_dart (hN : N.graph.Connected)
    (O : DoubledQuiver.Orientation N.graph) {f : ι → O.carrier} (hf : Function.Injective f)
    (t : ι → ℝ) :
    ∫ T, ∏ i, ((if (f i).val.edge ∈ T then 1 else 0) + t i) ∂N.ust =
      (Matrix.of (fun i j => N.transferCurrent (f i).val.toProd (f j).val.toProd) +
        diagonal t).det := by
  classical
  have := hN.nonempty
  have hx (i : ι) : Function.extend f t 0 (f i) = t i := hf.extend_apply t 0 i
  have h := N.sum_prod_edgeCond_mul_prod_dart O (univ.map ⟨f, hf⟩) (Function.extend f t 0)
  simp only [prod_map, Function.Embedding.coeFn_mk, hx] at h
  let g : ι ≃ univ.map ⟨f, hf⟩ :=
    Equiv.ofBijective (fun i => ⟨f i, by simp⟩)
      ⟨fun i j hij => hf (congrArg Subtype.val hij), fun ⟨d, hd⟩ => by simpa using hd⟩
  have hg (i : ι) : (g i).val = f i := rfl
  rw [← det_submatrix_equiv_self g] at h
  rw [integral_ust]
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← sum_div]
  rw [h, mul_div_cancel_left₀ _ (N.sum_prod_edgeCond_pos_iff.2 hN).ne']
  congr 1
  ext i j
  simp [hg, diagonal_apply, hf.eq_iff, hx]

/-- The transfer-current theorem in generating form for edges of the graph, with arbitrary
orientations: reversing `e i` changes the sign of the row and of the column `i`. -/
private theorem integral_ust_prod_add_eq_det_of_adj (hN : N.graph.Connected) {e : ι → V × V}
    (he : Function.Injective fun i => s((e i).1, (e i).2))
    (hadj : ∀ i, N.graph.Adj (e i).1 (e i).2) (t : ι → ℝ) :
    ∫ T, ∏ i, ((if s((e i).1, (e i).2) ∈ T then 1 else 0) + t i) ∂N.ust =
      (Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t).det := by
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let O := DoubledQuiver.Orientation.ofLinearOrder N.graph
  let f (i : ι) : O.carrier := O.edgeEquiv.symm ⟨s((e i).1, (e i).2), hadj i⟩
  have hf (i : ι) : (f i).val.edge = s((e i).1, (e i).2) := O.edge_edgeEquiv_symm_apply _
  have hinj : Function.Injective f := fun i j h => he <| by
    simpa only [hf] using congrArg (fun d : O.carrier => d.val.edge) h
  -- `e i` is the chosen dart `f i` or its reversal; `ε i` is the corresponding sign.
  have hε (i : ι) : ∃ ε : ℝ, ε * ε = 1 ∧
      (∀ g, N.transferCurrent (e i) g = ε * N.transferCurrent (f i).val.toProd g) ∧
      ∀ g, N.transferCurrent g (e i) = ε * N.transferCurrent g (f i).val.toProd := by
    rcases Sym2.mk_eq_mk_iff.1 (hf i) with h | h
    · exact ⟨1, one_mul 1, by simp [h], by simp [h]⟩
    · refine ⟨-1, by norm_num, fun g => ?_, fun g => ?_⟩
      · rw [h, transferCurrent_swap_left, neg_one_mul, neg_neg]
      · rw [h, transferCurrent_swap_right, neg_one_mul, neg_neg]
  choose ε hsq hleft hright using hε
  have hmat : Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t =
      diagonal ε * (Matrix.of (fun i j =>
        N.transferCurrent (f i).val.toProd (f j).val.toProd) + diagonal t) * diagonal ε := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.add_apply, of_apply, of_apply,
      hleft, hright]
    rcases eq_or_ne i j with rfl | hij
    · rw [diagonal_apply_eq]
      linear_combination -t i * hsq i
    · rw [diagonal_apply_ne _ hij]
      ring
  simp only [← hf]
  rw [N.integral_ust_prod_add_eq_det_dart hN O hinj, hmat, det_mul, det_mul, det_diagonal,
    mul_right_comm, ← prod_mul_distrib, prod_congr rfl fun i _ => hsq i, prod_const_one, one_mul]

/-- **The transfer-current theorem in generating form.** On a connected network, for ordered pairs
`e i` with distinct underlying unordered pairs and every `t : ι → ℝ`, the expectation of
`∏_i ([e i ∈ T] + t i)` under the weighted uniform spanning tree is the determinant of
`(Y(e i, e j)) + diag t`. Orientations are arbitrary, and loops and pairs of conductance `0` are
allowed. -/
theorem integral_ust_prod_add_eq_det (hN : N.graph.Connected) {e : ι → V × V}
    (he : Function.Injective fun i => s((e i).1, (e i).2)) (t : ι → ℝ) :
    ∫ T, ∏ i, ((if s((e i).1, (e i).2) ∈ T then 1 else 0) + t i) ∂N.ust =
      (Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t).det := by
  classical
  let p (i : ι) : Prop := N.graph.Adj (e i).1 (e i).2
  -- The columns of the pairs that are not edges vanish off the diagonal.
  have hcol (i j : ι) (hj : ¬p j) : N.transferCurrent (e i) (e j) = 0 := by
    rcases eq_or_ne (e j).1 (e j).2 with h | h
    · rw [transferCurrent_apply, h, sub_self, mul_zero]
    · exact N.transferCurrent_eq_zero_of_cond_eq_zero (N.cond_eq_zero_of_not_adj h hj) _
  rw [twoBlockTriangular_det' _ p fun i hi j hj => by
    rw [Matrix.add_apply, of_apply, hcol i j hj, diagonal_apply_ne _ (by rintro rfl; exact hj hi),
      add_zero]]
  have hblock : toBlock (Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t)
      (¬p ·) (¬p ·) = diagonal fun i => t i.val := by
    ext i j
    simp [hcol _ _ j.property, diagonal_apply, Subtype.ext_iff]
  have hblock' : toBlock (Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t) p p =
      Matrix.of (fun i j : {i // p i} => N.transferCurrent (e i) (e j)) +
        diagonal fun i => t i.val := by
    ext i j
    simp [diagonal_apply, Subtype.ext_iff]
  rw [hblock, hblock', det_diagonal,
    ← N.integral_ust_prod_add_eq_det_of_adj hN (e := fun i : {i // p i} => e i)
      (he.comp Subtype.val_injective) (fun i => i.property), ← integral_mul_const]
  -- No spanning tree contains a pair that is not an edge.
  refine integral_congr_ae (N.ae_ust_mem_spanningTrees.mono fun T hT => ?_)
  dsimp only
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [ite_eq_right fun h => i.property (mem_edgeFinset.1 ((mem_spanningTrees.1 hT).1 h)), zero_add]

/-- **The transfer-current theorem** (Burton and Pemantle). On a connected network, for ordered
pairs `e i` with distinct underlying unordered pairs, the probability that the weighted uniform
spanning tree contains all of them is the determinant of the transfer-current matrix
`(Y(e i, e j))`. Orientations are arbitrary, and loops and pairs of conductance `0` are allowed. -/
theorem ust_real_forall_mem_eq_det (hN : N.graph.Connected) {e : ι → V × V}
    (he : Function.Injective fun i => s((e i).1, (e i).2)) :
    N.ust.real {T | ∀ i, s((e i).1, (e i).2) ∈ T} =
      (Matrix.of fun i j => N.transferCurrent (e i) (e j)).det := by
  have h := N.integral_ust_prod_add_eq_det hN he 0
  rw [diagonal_zero', add_zero] at h
  rw [← h, ← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun T => ?_)
  simp [Set.indicator_apply, prod_boole]

/-- **Mixed events of the weighted uniform spanning tree.** On a connected network, for ordered
pairs `e i` with distinct underlying unordered pairs, the probability that the weighted uniform
spanning tree contains `e i` exactly for the indices `i` with `p i` is the determinant of the matrix
whose row `i` is the row of the transfer-current matrix `Y = (Y(e i, e j))` if `p i`, and the row of
`1 - Y` otherwise. Orientations are arbitrary, and loops and pairs of conductance `0` are
allowed. -/
theorem ust_real_forall_mem_iff_eq_det (hN : N.graph.Connected) {e : ι → V × V}
    (he : Function.Injective fun i => s((e i).1, (e i).2)) (p : ι → Prop) [DecidablePred p] :
    N.ust.real {T | ∀ i, s((e i).1, (e i).2) ∈ T ↔ p i} =
      (Matrix.of fun i j => if p i then N.transferCurrent (e i) (e j)
        else (1 : Matrix ι ι ℝ) i j - N.transferCurrent (e i) (e j)).det := by
  classical
  -- Take `t i = 0` if `p i` and `t i = -1` otherwise, and change the sign of the latter factors.
  let ε (i : ι) : ℝ := if p i then 1 else -1
  let t (i : ι) : ℝ := if p i then 0 else -1
  have hmat : (Matrix.of fun i j => if p i then N.transferCurrent (e i) (e j)
      else (1 : Matrix ι ι ℝ) i j - N.transferCurrent (e i) (e j)) =
      Matrix.of fun i j => ε i *
        (Matrix.of (fun i j => N.transferCurrent (e i) (e j)) + diagonal t) i j := by
    ext i j
    by_cases hi : p i <;> rcases eq_or_ne i j with rfl | hij <;>
      simp [ε, t, *]
    ring
  rw [hmat, det_mul_column, ← N.integral_ust_prod_add_eq_det hN he, ← integral_const_mul,
    ← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun T => ?_)
  dsimp only
  rw [← prod_mul_distrib, Set.indicator_apply]
  have hfactor (i : ι) : ε i * ((if s((e i).1, (e i).2) ∈ T then 1 else 0) + t i) =
      if s((e i).1, (e i).2) ∈ T ↔ p i then 1 else 0 := by
    by_cases hi : p i <;> by_cases hT : s((e i).1, (e i).2) ∈ T <;> simp [ε, t, hi, hT]
  simp [hfactor, prod_boole]

/-- **Avoiding edges.** On a connected network, for ordered pairs `e i` with distinct underlying
unordered pairs, the probability that the weighted uniform spanning tree contains none of them is
`det (1 - (Y(e i, e j)))`. Orientations are arbitrary, and loops and pairs of conductance `0` are
allowed. -/
theorem ust_real_forall_notMem_eq_det (hN : N.graph.Connected) {e : ι → V × V}
    (he : Function.Injective fun i => s((e i).1, (e i).2)) :
    N.ust.real {T | ∀ i, s((e i).1, (e i).2) ∉ T} =
      (1 - Matrix.of fun i j => N.transferCurrent (e i) (e j)).det := by
  have h := N.ust_real_forall_mem_iff_eq_det hN he fun _ => False
  simp only [iff_false, ite_false] at h
  refine h.trans (congrArg det ?_)
  ext i j
  rw [of_apply, Matrix.sub_apply, of_apply]

/-- **Edge probabilities of the weighted uniform spanning tree.** For every ordered pair `e`,
`P(e ∈ T) = Y(e, e)`, which is `c(e) R(e.1 ↔ e.2)`
(`TauCeti.ElectricalNetwork.transferCurrent_self`). No connectivity is needed: on a disconnected
network both sides are `0`. -/
theorem ust_real_mem (e : V × V) :
    N.ust.real {T | s(e.1, e.2) ∈ T} = N.transferCurrent e e := by
  classical
  simp only [ust_real_apply, Set.mem_ofPred_eq, transferCurrent_self,
    ← sum_prod_edgeCond_mem_div]

/-- On a connected network, the weighted uniform spanning tree avoids an ordered pair `e` with
probability `1 - Y(e, e)`. -/
theorem ust_real_notMem (hN : N.graph.Connected) (e : V × V) :
    N.ust.real {T | s(e.1, e.2) ∉ T} = 1 - N.transferCurrent e e := by
  have := N.isProbabilityMeasure_ust hN
  rw [← ust_real_mem, ← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, Set.compl_ofPred]

/-- **Foster's sum through the weighted uniform spanning tree.** The sum of `c(e) R(e)` over the
edges `e`, written as a sum over ordered pairs of vertices in which every edge appears twice, is
twice the sum of the probabilities that the weighted uniform spanning tree contains the edge `e`. On
a connected network on `n` vertices the latter sum is `n - 1`
(`TauCeti.ElectricalNetwork.sum_ust_real_mem`), which is Foster's theorem. No connectivity is needed
here: on a disconnected network both sides are `0`. -/
theorem two_mul_sum_ust_real_mem [DecidableRel N.graph.Adj] :
    2 * ∑ e ∈ N.graph.edgeFinset, N.ust.real {T | e ∈ T} =
      ∑ x, ∑ y, N.cond x y * N.effResistance x y := by
  classical
  have hcond (x y : V) : N.cond x y * N.effResistance x y =
      if N.graph.Adj x y then N.ust.real {T | s(x, y) ∈ T} else 0 := by
    split_ifs with h
    · rw [N.ust_real_mem (x, y), transferCurrent_self]
    · rcases eq_or_ne x y with rfl | hxy
      · simp
      · rw [N.cond_eq_zero_of_not_adj hxy h, zero_mul]
  simp only [hcond]
  rw [← N.graph.sum_sum_ite_adj_div_two_eq_sum_edgeFinset
    (g := fun x y => N.ust.real {T | s(x, y) ∈ T}) (fun x y _ => by rw [Sym2.eq_swap])
    fun _ _ _ => .inl rfl]
  ring

/-- **Two edges of the weighted uniform spanning tree.** For ordered pairs `e` and `f` with
distinct underlying unordered pairs, `P(e, f ∈ T) = P(e ∈ T) P(f ∈ T) - Y(e, f) Y(f, e)`. No
connectivity is needed: on a disconnected network both sides are `0`. -/
theorem ust_real_mem_and_mem {e f : V × V} (hef : s(e.1, e.2) ≠ s(f.1, f.2)) :
    N.ust.real {T | s(e.1, e.2) ∈ T ∧ s(f.1, f.2) ∈ T} =
      N.ust.real {T | s(e.1, e.2) ∈ T} * N.ust.real {T | s(f.1, f.2) ∈ T} -
        N.transferCurrent e f * N.transferCurrent f e := by
  by_cases hN : N.graph.Connected
  · have h := N.ust_real_forall_mem_eq_det hN (e := ![e, f]) fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    simpa [Fin.forall_fin_two, det_fin_two, ust_real_mem] using h
  · simp [N.ust_eq_zero_of_not_connected hN, N.transferCurrent_eq_zero_of_not_connected hN]

/-- **Negative correlation of disjoint edge sets.** On every network, for disjoint finite sets `S₁`
and `S₂` of unordered pairs, the probability that the weighted uniform spanning tree contains
`S₁ ∪ S₂` is at most the product of the probabilities that it contains `S₁` and that it contains
`S₂`. -/
theorem ust_real_union_subset_le {S₁ S₂ : Finset (Sym2 V)} (h : Disjoint S₁ S₂) :
    N.ust.real {T | S₁ ∪ S₂ ⊆ T} ≤ N.ust.real {T | S₁ ⊆ T} * N.ust.real {T | S₂ ⊆ T} := by
  by_cases hN : N.graph.Connected
  · -- Orient every unordered pair, and read the three probabilities as minors.
    obtain ⟨o, ho⟩ := Sym2.mk_surjective (α := V).hasRightInverse
    have hdet (S : Finset (Sym2 V)) : N.ust.real {T | S ⊆ T} =
        (Matrix.of fun i j : S => N.transferCurrent (o i) (o j)).det := by
      have ho' (e : Sym2 V) : s((o e).1, (o e).2) = e := ho e
      rw [← N.ust_real_forall_mem_eq_det hN (e := fun i : S => o i) fun i j hij =>
        Subtype.ext (by simpa only [ho'] using hij)]
      simp only [ho', Subtype.forall, subset_iff]
    simp only [hdet]
    exact N.det_transferCurrent_union_le o h
  · simp [N.ust_eq_zero_of_not_connected hN]

end TauCeti.ElectricalNetwork
