/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.SimpleGraph.ElementaryEdgeSet
public import TauCeti.Combinatorics.SimpleGraph.OfPerm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Harary's determinant formula and Sachs's coefficient theorem

Let `A` be the adjacency matrix, over a commutative ring, of a finite simple graph `G` on `n`
vertices. An elementary edge set `F` of `G` is a set of edges whose nontrivial components are single
edges and cycles (`SimpleGraph.IsElementary`). Write `c(F)` for the number of these components and
`z(F)` for the number of those that are cycles. For `j ≤ n`, Sachs's theorem says that the
coefficient of `t^(n - j)` in the characteristic polynomial `det(tI - A)` is the sum of
`(-1)^c(F) 2^z(F)` over the elementary edge sets `F` that cover exactly `j` vertices. The case
`j = n` is Harary's formula: `det A` is `(-1)^n` times the same sum over the elementary edge sets
that cover every vertex.

Both come from expanding determinants over permutations. A permutation `σ` contributes only if it
sends every vertex that it moves to a neighbour. The edges `{x, σ x}` then form an elementary edge
set `F` covering the moved vertices, whose components are the nontrivial cycles of `σ`. The sign of
`σ` is `(-1)^(j - c(F))`, where `j` is the number of moved vertices, and `F` arises from `2^z(F)`
permutations, one for each choice of a direction on every cycle of `F`.

## Main results

* `SimpleGraph.coeff_charpoly_adjMatrix_eq_sum_sign`: the coefficients of the characteristic
  polynomial as signed counts of permutations that send every moved vertex to a neighbour.
* `SimpleGraph.coeff_charpoly_adjMatrix`: **Sachs's coefficient theorem**.
* `SimpleGraph.det_adjMatrix`: **Harary's determinant formula**.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Propositions 7.2
  and 7.3, pp. 44–46.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press (2010), Theorem 2.3.2
  and Corollary 2.3.3, p. 36.
-/

public section

open Equiv Equiv.Perm Finset Matrix TauCeti

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The edges of the graph of a permutation -/

/-- The edges of the graph of a permutation cover the points that it moves. -/
theorem edgeSupport_edgeFinset_toSimpleGraph (σ : Perm V) :
    edgeSupport σ.toSimpleGraph.edgeFinset = σ.supportFinset := by
  rw [← coe_inj, coe_edgeSupport fun e he ↦
    σ.toSimpleGraph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)]
  ext x
  simp

/-- The degree of a point in the graph of a permutation. -/
private theorem edgeDegree_edgeFinset_toSimpleGraph (σ : Perm V) (x : V) :
    edgeDegree σ.toSimpleGraph.edgeFinset x = #(({σ x, σ⁻¹ x} : Finset V) \ {x}) := by
  rw [edgeDegree_eq_degree_fromEdgeSet fun e he ↦
    σ.toSimpleGraph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he),
    ← card_neighborFinset_eq_degree]
  congr 1
  rw [← coe_inj, coe_neighborFinset]
  simp [neighborSet_toSimpleGraph]

/-- A point has degree `1` in the graph of a permutation exactly when it lies on a cycle of
length `2`. -/
private theorem edgeDegree_edgeFinset_toSimpleGraph_eq_one_iff {σ : Perm V} {x : V} :
    edgeDegree σ.toSimpleGraph.edgeFinset x = 1 ↔ σ x ≠ x ∧ σ (σ x) = x := by
  rw [edgeDegree_edgeFinset_toSimpleGraph, eq_comm (a := σ (σ x)), ← inv_eq_iff_eq]
  by_cases hx : σ x = x
  · simp [hx, inv_eq_iff_eq.mpr hx.symm]
  · have hx' : σ⁻¹ x ≠ x := fun h ↦ hx (inv_eq_iff_eq.mp h).symm
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (by
      simpa only [mem_insert, mem_singleton, not_or] using ⟨Ne.symm hx, hx'.symm⟩)]
    by_cases h : σ x = σ⁻¹ x
    · rw [← h, pair_eq_singleton, card_singleton]
      exact iff_of_true rfl ⟨hx, rfl⟩
    · rw [card_pair h]
      exact iff_of_false (by decide) fun h' ↦ h h'.2.symm

variable {G} in
/-- If `σ` sends every vertex that it moves to a neighbour in `G`, then the edges `{x, σ x}` form an
elementary edge set of `G`. -/
theorem isElementary_edgeFinset_toSimpleGraph {σ : Perm V} (hσ : σ.toSimpleGraph ≤ G) :
    G.IsElementary σ.toSimpleGraph.edgeFinset := by
  refine (G.isElementary_iff _).mpr ⟨edgeFinset_mono hσ, fun x ↦ ?_⟩
  refine ⟨?_, fun hx e he hxe y hye ↦ ?_⟩
  · rw [edgeDegree_edgeFinset_toSimpleGraph]
    exact (card_le_card sdiff_subset).trans card_le_two
  · rw [edgeDegree_edgeFinset_toSimpleGraph_eq_one_iff] at hx ⊢
    obtain rfl | hxy := eq_or_ne x y
    · exact hx
    obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hxe, hye⟩
    have hadj : σ.toSimpleGraph.Adj x y := mem_edgeFinset.mp he
    obtain ⟨-, rfl | hyx⟩ := toSimpleGraph_adj.mp hadj
    · exact ⟨fun h ↦ hx.1 (σ.injective h), congrArg σ hx.2⟩
    · exact ⟨fun h ↦ hxy (hyx.symm.trans h), σ.injective (hyx.symm ▸ hyx ▸ hx.2)⟩

/-- The number of nontrivial cycles of `σ` is the number of nontrivial components of its graph, so
it determines the sign of `σ`. -/
private theorem neg_one_pow_mul_sign (R : Type*) [Ring R] (σ : Perm V) :
    (-1 : R) ^ #σ.supportFinset * ((sign σ : ℤ) : R) =
      (-1) ^ elemComponents σ.toSimpleGraph.edgeFinset := by
  have hcount : orbitCount σ + #σ.supportFinset =
      elemComponents σ.toSimpleGraph.edgeFinset + Fintype.card V := by
    have h := σ.toSimpleGraph.natCard_connectedComponent_add_ncard_support
    have hsupp : σ.toSimpleGraph.support = σ.supportFinset := by
      ext x
      simp
    rw [natCard_connectedComponent_toSimpleGraph, hsupp, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card (α := V)] at h
    rw [h, elemComponents_eq_natCard fun e he ↦
      σ.toSimpleGraph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he), coe_edgeFinset,
      fromEdgeSet_edgeSet]
  have hsq (n : ℕ) : (-1 : R) ^ n * (-1) ^ n = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨n, rfl⟩]
  calc (-1 : R) ^ #σ.supportFinset * ((sign σ : ℤ) : R)
      = (-1) ^ #σ.supportFinset * ((-1) ^ Fintype.card V * (-1) ^ orbitCount σ) := by
        rw [← neg_one_pow_card_mul_sign, ← mul_assoc ((-1) ^ Fintype.card V), hsq, one_mul]
    _ = (-1) ^ (orbitCount σ + #σ.supportFinset) * (-1) ^ Fintype.card V := by
        simp only [← pow_add]
        congr 1
        ring
    _ = _ := by rw [hcount, pow_add, mul_assoc, hsq, mul_one]

/-! ### Expansion over permutations -/

/-- A principal minor of the adjacency matrix is the signed number of the permutations that move
exactly the given vertices, each to a neighbour. -/
private theorem det_submatrix_adjMatrix (R : Type*) [CommRing R] (s : Finset V) :
    ((G.adjMatrix R).submatrix (Subtype.val : s → V) Subtype.val).det =
      ∑ σ : Perm V with (∀ x, σ x ≠ x → G.Adj x (σ x)) ∧ σ.supportFinset = s,
        ((sign σ : ℤ) : R) := by
  simp only [det_apply', submatrix_apply, adjMatrix_apply, Fintype.prod_boole, mul_ite, mul_one,
    mul_zero, ← sum_filter]
  -- Extend a permutation of `s` to the vertices outside `s` by the identity.
  refine sum_bij (fun τ _ ↦ ofSubtype τ) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ ofSubtype_injective h) (fun σ hσ ↦ ?_) fun τ _ ↦ by rw [sign_ofSubtype]
  · have hτ (x : s) : G.Adj (τ x) x := (mem_filter.mp hτ).2 x
    have hne (x : V) (hx : x ∈ s) : G.Adj x (ofSubtype τ x) := by
      rw [ofSubtype_apply_of_mem τ hx]
      exact (hτ ⟨x, hx⟩).symm
    refine mem_filter.mpr ⟨mem_univ _, fun x hx ↦ hne x ?_, ?_⟩
    · by_contra hxs
      exact hx (ofSubtype_apply_of_not_mem τ hxs)
    · ext x
      rw [mem_supportFinset_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ (hne x hx).ne'⟩
      by_contra hxs
      exact hx (ofSubtype_apply_of_not_mem τ hxs)
  · obtain ⟨-, hσG, rfl⟩ := mem_filter.mp hσ
    refine ⟨σ.subtypePerm fun _ ↦ apply_mem_supportFinset, mem_filter.mpr ⟨mem_univ _, fun x ↦ ?_⟩,
      ofSubtype_subtypePerm _ fun _ ↦ mem_supportFinset_iff.mpr⟩
    exact (hσG x (mem_supportFinset_iff.mp x.property)).symm

/-- For `j ≤ n`, the coefficient of `t^(n - j)` in the characteristic polynomial of a graph is
`(-1)^j` times the sum of the signs of the permutations that move exactly `j` vertices, each to a
neighbour. -/
theorem coeff_charpoly_adjMatrix_eq_sum_sign (R : Type*) [CommRing R] {j : ℕ}
    (hj : j ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - j) =
      (-1) ^ j * ∑ σ : Perm V with (∀ x, σ x ≠ x → G.Adj x (σ x)) ∧ #σ.supportFinset = j,
        ((sign σ : ℤ) : R) := by
  rw [charpoly_coeff_eq_sum_minors _ _ hj, ← sum_fiberwise_of_maps_to
    (s := {σ : Perm V | (∀ x, σ x ≠ x → G.Adj x (σ x)) ∧ #σ.supportFinset = j})
    (t := univ.powersetCard j) (g := supportFinset)
    fun σ hσ ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hσ).2.2⟩]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [det_submatrix_adjMatrix, filter_filter]
  refine sum_congr (filter_congr fun σ _ ↦ ?_) fun _ _ ↦ rfl
  rw [and_assoc]
  refine and_congr_right fun _ ↦ (and_iff_right_of_imp ?_).symm
  rintro rfl
  exact (mem_powersetCard.mp hs).2

/-! ### The theorems of Sachs and Harary -/

/-- An elementary edge set `F` consists of the edges of the graph of `2 ^ z(F)` permutations. -/
private theorem card_filter_edgeFinset_toSimpleGraph_eq {F : Finset (Sym2 V)}
    (hF : G.IsElementary F) :
    #{σ : Perm V | σ.toSimpleGraph.edgeFinset = F} = 2 ^ elemCycles F := by
  have hiff (σ : Perm V) : σ.toSimpleGraph.edgeFinset = F ↔
      σ.toSimpleGraph = fromEdgeSet (F : Set (Sym2 V)) := by
    rw [← coe_inj, coe_edgeFinset, ← edgeSet_inj,
      edgeSet_fromEdgeSet_of_forall_not_isDiag hF.not_isDiag]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (.subtypeEquivRight hiff),
    natCard_toSimpleGraph_eq, hF.elemCycles_eq_natCard]
  -- A component with at most two vertices is a cycle graph as well.
  intro C
  have hsmall (hC : Nat.card C ≤ 2) : ∃ n, Nonempty (C.toSimpleGraph ≃g cycleGraph n) :=
    ⟨_, C.connected_toSimpleGraph.nonempty_iso_cycleGraph_of_natCard_le_two hC⟩
  by_cases hC : C.supp.Nontrivial
  · obtain h | ⟨n, -, h⟩ := (isElementary_iff_forall_connectedComponent.mp hF).2 C hC
    · exact hsmall h.le
    · exact ⟨n, h⟩
  · refine hsmall (le_trans ?_ one_le_two)
    have := (Set.not_nontrivial_iff.mp hC).coe_sort
    exact Finite.card_le_one_iff_subsingleton.mpr this

/-- **Sachs's coefficient theorem.** For `j ≤ n`, the coefficient of `t^(n - j)` in the
characteristic polynomial of a graph on `n` vertices is the sum of `(-1)^c(F) 2^z(F)` over the
elementary edge sets `F` that cover exactly `j` vertices, where `c(F)` is the number of nontrivial
components of `F` and `z(F)` is the number of those that are cycles. -/
theorem coeff_charpoly_adjMatrix (R : Type*) [CommRing R] {j : ℕ} (hj : j ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - j) =
      ∑ F ∈ G.edgeFinset.powerset with G.IsElementary F ∧ #(edgeSupport F) = j,
        ((-1) ^ elemComponents F * 2 ^ elemCycles F : R) := by
  rw [coeff_charpoly_adjMatrix_eq_sum_sign G R hj, mul_sum,
    ← sum_fiberwise_of_maps_to (g := fun σ : Perm V ↦ σ.toSimpleGraph.edgeFinset)]
  · refine sum_congr rfl fun F hF ↦ ?_
    obtain ⟨-, hF, hFj⟩ := mem_filter.mp hF
    -- The permutations with edge set `F` move `j` vertices, each to a neighbour.
    have hiff (σ : Perm V) : ((∀ x, σ x ≠ x → G.Adj x (σ x)) ∧ #σ.supportFinset = j) ∧
        σ.toSimpleGraph.edgeFinset = F ↔ σ.toSimpleGraph.edgeFinset = F := by
      refine and_iff_right_of_imp ?_
      rintro rfl
      exact ⟨toSimpleGraph_le_iff.mp (edgeFinset_subset_edgeFinset.mp hF.subset_edgeFinset),
        edgeSupport_edgeFinset_toSimpleGraph σ ▸ hFj⟩
    have hsign (σ : Perm V) (hσ : σ.toSimpleGraph.edgeFinset = F) :
        (-1 : R) ^ j * ((sign σ : ℤ) : R) = (-1) ^ elemComponents F := by
      subst hσ
      rw [← neg_one_pow_mul_sign, ← edgeSupport_edgeFinset_toSimpleGraph, hFj]
    rw [filter_filter, filter_congr fun σ _ ↦ hiff σ,
      sum_congr rfl fun σ hσ ↦ hsign σ (mem_filter.mp hσ).2, sum_const,
      card_filter_edgeFinset_toSimpleGraph_eq G hF, nsmul_eq_mul, mul_comm, Nat.cast_pow,
      Nat.cast_ofNat]
  · intro σ hσ
    obtain ⟨-, hσ, hσj⟩ := mem_filter.mp hσ
    replace hσ := toSimpleGraph_le_iff.mpr hσ
    exact mem_filter.mpr ⟨mem_powerset.mpr (edgeFinset_mono hσ),
      isElementary_edgeFinset_toSimpleGraph hσ, by rwa [edgeSupport_edgeFinset_toSimpleGraph]⟩

/-- **Harary's determinant formula.** The determinant of the adjacency matrix of a graph on `n`
vertices is `(-1)^n` times the sum of `(-1)^c(F) 2^z(F)` over the elementary edge sets `F` that
cover every vertex, where `c(F)` is the number of components of `F` and `z(F)` is the number of
those that are cycles. -/
theorem det_adjMatrix (R : Type*) [CommRing R] :
    (G.adjMatrix R).det = (-1) ^ Fintype.card V *
      ∑ F ∈ G.edgeFinset.powerset with G.IsElementary F ∧ edgeSupport F = univ,
        ((-1) ^ elemComponents F * 2 ^ elemCycles F : R) := by
  have h := coeff_charpoly_adjMatrix G R le_rfl
  simp only [Nat.sub_self, card_eq_iff_eq_univ] at h
  rw [det_eq_sign_charpoly_coeff, h]

end SimpleGraph
