/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Cycle
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Elementary edge sets

A finite set `F` of edges of a graph `G` is *elementary* when every nontrivial connected component
of the spanning graph `(V, F)` is a single edge or a cycle. The definition here is the local form:
every vertex has degree at most `2` in `F`, and the ends of an edge of `F` at a vertex of degree `1`
both have degree `1`. The elementary edge sets index the terms of Harary's formula for the
determinant of the adjacency matrix and of Sachs's formula for the coefficients of its
characteristic polynomial, with a weight that depends on the number of components and the number of
cycles.

Let `S` be the set of vertices covered by `F`, let `c` be the number of components of `(V, F)`,
isolated vertices included, and let `n` be the number of vertices. The number of nontrivial
components is `c - (n - |S|)`. For an elementary `F` the number of components that are single edges
is `|S| - |F|`, since a single edge has two vertices and one edge and a cycle has as many edges as
vertices, and so the number of cycles is `c - (n - |S|) - (|S| - |F|)`.

## Main definitions

* `SimpleGraph.edgeDegree`: the number of edges of `F` at a vertex.
* `SimpleGraph.edgeSupport`: the set of vertices covered by `F`.
* `SimpleGraph.IsElementary`: `F` is an elementary set of edges of `G`.
* `SimpleGraph.elemComponents`, `SimpleGraph.elemCycles`: the numbers `c - (n - |S|)` and
  `c - (n - |S|) - (|S| - |F|)`.

## Main results

* `SimpleGraph.isElementary_iff_forall_connectedComponent`: a set of edges of `G` is elementary
  exactly when each of its nontrivial components is a single edge or a cycle.
* `SimpleGraph.elemComponents_eq_natCard`: for a set without loops, `elemComponents` is the number
  of nontrivial components.
* `SimpleGraph.IsElementary.card_edgeSupport_sub_card_eq_natCard`: for an elementary set,
  `|S| - |F|` is the number of components that are single edges.
* `SimpleGraph.IsElementary.elemCycles_eq_natCard`: for an elementary set, `elemCycles` is the
  number of components that are cycles.
* `SimpleGraph.IsElementary.card_le_card_edgeSupport`: the resulting inequalities
  `|F| ≤ |S| ≤ 2|F|` and `|S| - |F| ≤ elemComponents F`.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge University Press (1993), Definition 7.1,
  p. 44.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press (2010), §2.3, p. 36.
* The definitions follow B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
  `ASGT/GraphPolynomials/Characteristic.lean`. The proofs here are new.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Degrees and covered vertices -/

/-- The number of edges of `F` containing the vertex `x`. A loop at `x` counts once. -/
def edgeDegree (F : Finset (Sym2 V)) (x : V) : ℕ :=
  #(F.filter fun e ↦ x ∈ e)

/-- The defining formula of `SimpleGraph.edgeDegree`. -/
theorem edgeDegree_def (F : Finset (Sym2 V)) (x : V) : edgeDegree F x = #{e ∈ F | x ∈ e} := (rfl)

/-- The empty edge set has degree `0` at every vertex. -/
@[simp]
theorem edgeDegree_empty (x : V) : edgeDegree ∅ x = 0 := by
  simp [edgeDegree_def]

/-- The set of vertices covered by the edges of `F`. -/
def edgeSupport (F : Finset (Sym2 V)) : Finset V :=
  F.biUnion Sym2.toFinset

/-- A vertex is covered by `F` exactly when it lies on an edge of `F`. -/
theorem mem_edgeSupport_iff {F : Finset (Sym2 V)} {x : V} :
    x ∈ edgeSupport F ↔ ∃ e ∈ F, x ∈ e := by
  simp [edgeSupport]

/-- The covered vertices are those of positive degree. -/
@[simp]
theorem edgeDegree_pos_iff {F : Finset (Sym2 V)} {x : V} :
    0 < edgeDegree F x ↔ x ∈ edgeSupport F := by
  simp [edgeDegree_def, mem_edgeSupport_iff, card_pos, Finset.Nonempty]

/-- The empty edge set covers no vertex. -/
@[simp]
theorem edgeSupport_empty : edgeSupport (∅ : Finset (Sym2 V)) = ∅ := by
  simp [edgeSupport]

/-- A set of edges covers at most twice as many vertices as it has edges. -/
theorem card_edgeSupport_le (F : Finset (Sym2 V)) : #(edgeSupport F) ≤ 2 * #F := by
  rw [mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun e _ ↦ ?_
  rw [Sym2.card_toFinset]
  split_ifs <;> omega

/-- For a set without loops the edge degree of a vertex is its degree in the spanning graph. -/
theorem edgeDegree_eq_degree_fromEdgeSet {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) (x : V)
    [Fintype ((fromEdgeSet (F : Set (Sym2 V))).neighborSet x)] :
    edgeDegree F x = (fromEdgeSet (F : Set (Sym2 V))).degree x := by
  rw [edgeDegree_def, ← card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [mem_incidenceFinset, incidenceSet, edgeSet_fromEdgeSet_of_forall_not_isDiag hF]
  simp

/-- For a set without loops the edge degree of a vertex is its degree in its component of the
spanning graph. -/
theorem edgeDegree_eq_degree_toSimpleGraph {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent) (v : C)
    [Fintype (C.toSimpleGraph.neighborSet v)] :
    edgeDegree F v = C.toSimpleGraph.degree v := by
  -- The neighbours of `v` in the spanning graph all lie in `C`.
  have : Fintype ((fromEdgeSet (F : Set (Sym2 V))).neighborSet v) :=
    (((C.toSimpleGraph.neighborSet v).toFinite.image Subtype.val).subset fun w hw ↦
      ⟨⟨w, (C.mem_supp_congr_adj hw).mp v.property⟩, hw, rfl⟩).fintype
  -- `C.toSimpleGraph` is by definition the graph induced on the support of `C`.
  let : Fintype (((fromEdgeSet (F : Set (Sym2 V))).induce C.supp).neighborSet v) :=
    inferInstanceAs (Fintype (C.toSimpleGraph.neighborSet v))
  rw [edgeDegree_eq_degree_fromEdgeSet hF]
  exact (C.degree_induce_supp v).symm

/-- For a set without loops the covered vertices are the support of the spanning graph. -/
theorem coe_edgeSupport {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (edgeSupport F : Set V) = (fromEdgeSet (F : Set (Sym2 V))).support := by
  ext x
  simp only [mem_coe, mem_edgeSupport_iff, mem_support, fromEdgeSet_adj]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact ⟨w, he, fun h ↦ hF _ he (Sym2.mk_isDiag_iff.mpr h)⟩
  · rintro ⟨w, hw, -⟩
    exact ⟨_, hw, Sym2.mem_mk_left x w⟩

/-! ### Component counts -/

section Counts

variable [Fintype V]

/-- The number of components of the spanning graph `(V, F)`, isolated vertices included, minus the
number of vertices that `F` does not cover. For a set without loops this is the number of nontrivial
components (`SimpleGraph.elemComponents_eq_natCard`). -/
noncomputable def elemComponents (F : Finset (Sym2 V)) : ℕ :=
  numComponents (F : Set (Sym2 V)) - (Fintype.card V - #(edgeSupport F))

/-- The defining formula of `SimpleGraph.elemComponents`. -/
theorem elemComponents_def (F : Finset (Sym2 V)) :
    elemComponents F = numComponents (F : Set (Sym2 V)) - (Fintype.card V - #(edgeSupport F)) :=
  (rfl)

/-- The number `elemComponents F` minus the difference between the number of covered vertices and
the number of edges. For an elementary set this is the number of components that are cycles
(`SimpleGraph.IsElementary.elemCycles_eq_natCard`). -/
noncomputable def elemCycles (F : Finset (Sym2 V)) : ℕ :=
  elemComponents F - (#(edgeSupport F) - #F)

/-- The defining formula of `SimpleGraph.elemCycles`. -/
theorem elemCycles_def (F : Finset (Sym2 V)) :
    elemCycles F = elemComponents F - (#(edgeSupport F) - #F) := (rfl)

/-- **The nontrivial components.** For a set without loops, `elemComponents F` is the number of
components of the spanning graph `(V, F)` with at least two vertices. -/
theorem elemComponents_eq_natCard {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    elemComponents F = Nat.card
      {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // C.supp.Nontrivial} := by
  have h := (fromEdgeSet (F : Set (Sym2 V))).natCard_connectedComponent_add_ncard_support
  rw [← coe_edgeSupport hF, Set.ncard_coe_finset, ← numComponents_def,
    Nat.card_eq_fintype_card (α := V)] at h
  have := card_le_univ (edgeSupport F)
  rw [elemComponents_def]
  omega

/-- The empty edge set has no nontrivial component. -/
@[simp]
theorem elemComponents_empty : elemComponents (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemComponents_def]

/-- The empty edge set has no cycle component. -/
@[simp]
theorem elemCycles_empty : elemCycles (∅ : Finset (Sym2 V)) = 0 := by
  simp [elemCycles_def]

end Counts

/-! ### Elementary edge sets -/

section IsElementary

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite set `F` of edges of `G` is **elementary** when every vertex has degree at most `2` in
`F`, and the ends of an edge of `F` at a vertex of degree `1` both have degree `1`. Equivalently,
every nontrivial component of the spanning graph `(V, F)` is a single edge or a cycle
(`SimpleGraph.isElementary_iff_forall_connectedComponent`). -/
def IsElementary (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ x, edgeDegree F x ≤ 2 ∧
    (edgeDegree F x = 1 → ∀ e ∈ F, x ∈ e → ∀ y ∈ e, edgeDegree F y = 1)

/-- The defining property of `SimpleGraph.IsElementary`. -/
theorem isElementary_iff (F : Finset (Sym2 V)) :
    G.IsElementary F ↔ F ⊆ G.edgeFinset ∧ ∀ x, edgeDegree F x ≤ 2 ∧
      (edgeDegree F x = 1 → ∀ e ∈ F, x ∈ e → ∀ y ∈ e, edgeDegree F y = 1) := (Iff.rfl)

/-- Being elementary is decidable. -/
instance : DecidablePred G.IsElementary := fun F ↦ decidable_of_iff' _ (G.isElementary_iff F)

/-- The empty edge set is elementary. -/
@[simp]
theorem isElementary_empty : G.IsElementary ∅ := by
  simp [isElementary_iff]

variable {G} {F : Finset (Sym2 V)}

namespace IsElementary

/-- An elementary set consists of edges of the graph. -/
theorem subset_edgeFinset (hF : G.IsElementary F) : F ⊆ G.edgeFinset :=
  ((G.isElementary_iff F).mp hF).1

/-- An elementary set contains no loops. -/
theorem not_isDiag (hF : G.IsElementary F) : ∀ e ∈ F, ¬ e.IsDiag := fun _ he ↦
  G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hF.subset_edgeFinset he))

/-- Every vertex has degree at most `2` in an elementary set. -/
theorem edgeDegree_le_two (hF : G.IsElementary F) (x : V) : edgeDegree F x ≤ 2 :=
  (((G.isElementary_iff F).mp hF).2 x).1

/-- Degrees in an elementary set are constant along each component of the spanning graph. -/
theorem edgeDegree_eq_of_reachable (hF : G.IsElementary F) {x y : V}
    (h : (fromEdgeSet (F : Set (Sym2 V))).Reachable x y) : edgeDegree F x = edgeDegree F y := by
  refine h.apply_eq_apply fun x y hxy ↦ ?_
  have he : s(x, y) ∈ F := mod_cast ((fromEdgeSet_adj _).mp hxy).1
  have hx : 0 < edgeDegree F x :=
    edgeDegree_pos_iff.mpr (mem_edgeSupport_iff.mpr ⟨_, he, Sym2.mem_mk_left x y⟩)
  have hy : 0 < edgeDegree F y :=
    edgeDegree_pos_iff.mpr (mem_edgeSupport_iff.mpr ⟨_, he, Sym2.mem_mk_right x y⟩)
  have hx1 := (((G.isElementary_iff F).mp hF).2 x).2
  have hy1 := (((G.isElementary_iff F).mp hF).2 y).2
  have := hF.edgeDegree_le_two x
  have := hF.edgeDegree_le_two y
  by_cases hx' : edgeDegree F x = 1
  · rw [hx', hx1 hx' _ he (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)]
  · have := mt (hy1 · _ he (Sym2.mem_mk_right x y) x (Sym2.mem_mk_left x y)) hx'
    omega

/-- Each component of the spanning graph of an elementary set is regular, of the degree in the set
of any of its vertices. -/
theorem isRegularOfDegree_toSimpleGraph (hF : G.IsElementary F)
    {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent} [C.toSimpleGraph.LocallyFinite]
    {v : V} (hv : v ∈ C) : C.toSimpleGraph.IsRegularOfDegree (edgeDegree F v) := by
  intro w
  rw [hF.edgeDegree_eq_of_reachable (C.reachable_of_mem_supp hv w.property),
    edgeDegree_eq_degree_toSimpleGraph hF.not_isDiag C w]

/-- A component of the spanning graph of an elementary set is a single edge, that is it has two
vertices, exactly when its vertices have degree `1`. -/
theorem natCard_eq_two_iff (hF : G.IsElementary F)
    {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent} {v : V} (hv : v ∈ C) :
    Nat.card C = 2 ↔ edgeDegree F v = 1 := by
  classical
  rw [← C.connected_toSimpleGraph.isRegularOfDegree_one_iff]
  exact ⟨fun h ↦ (hF.isRegularOfDegree_toSimpleGraph hv ⟨v, hv⟩).symm.trans (h ⟨v, hv⟩),
    fun h ↦ h ▸ hF.isRegularOfDegree_toSimpleGraph hv⟩

/-- A component of the spanning graph of an elementary set is a cycle exactly when its vertices have
degree `2`. -/
theorem exists_iso_cycleGraph_iff (hF : G.IsElementary F)
    {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent} {v : V} (hv : v ∈ C) :
    (∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n)) ↔ edgeDegree F v = 2 := by
  classical
  have hreg := hF.isRegularOfDegree_toSimpleGraph hv
  constructor
  · rintro ⟨n, hn, ⟨φ⟩⟩
    rw [← hreg ⟨v, hv⟩, ← φ.degree_eq, isRegularOfDegree_cycleGraph hn]
  · intro h
    rw [h] at hreg
    obtain ⟨n, ⟨φ⟩⟩ := exists_iso_cycleGraph C.connected_toSimpleGraph hreg
    refine ⟨n, ?_, ⟨φ⟩⟩
    have hlt := (cycleGraph n).degree_lt_card_verts (φ ⟨v, hv⟩)
    rw [φ.degree_eq, hreg, Fintype.card_fin] at hlt
    exact hlt

/-- A component of the spanning graph of an elementary set is nontrivial exactly when its vertices
have degree `1` or `2`. -/
theorem nontrivial_supp_iff (hF : G.IsElementary F)
    {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent} {v : V} (hv : v ∈ C) :
    C.supp.Nontrivial ↔ edgeDegree F v = 1 ∨ edgeDegree F v = 2 := by
  obtain rfl : connectedComponentMk _ v = C := hv
  rw [nontrivial_supp_connectedComponentMk_iff, ← coe_edgeSupport hF.not_isDiag, mem_coe,
    ← edgeDegree_pos_iff]
  have := hF.edgeDegree_le_two v
  omega

/-- The number of vertices of degree `1` in an elementary set is twice the number of components that
are single edges. -/
private theorem card_filter_edgeDegree_eq_one (hF : G.IsElementary F) :
    #{x | edgeDegree F x = 1} = 2 * Nat.card
      {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2} := by
  classical
  -- The component of a vertex of degree `1` is a single edge, and each has two such vertices.
  let e : {x // edgeDegree F x = 1} ≃
      Σ C : {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2}, C.val :=
    { toFun x := ⟨⟨connectedComponentMk _ x, (hF.natCard_eq_two_iff rfl).mpr x.property⟩, ⟨x, rfl⟩⟩
      invFun p := ⟨p.2, (hF.natCard_eq_two_iff p.2.property).mp p.1.property⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨C, hC⟩, x, hx⟩
        obtain rfl : connectedComponentMk _ x = C := hx
        rfl }
  have := Fintype.ofFinite
    {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2}
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_sigma,
    Finset.sum_congr rfl fun C _ ↦ C.property, sum_const, card_univ, Nat.card_eq_fintype_card,
    smul_eq_mul, mul_comm]

/-- In an elementary set the number of edges plus the number of components that are single edges is
the number of covered vertices. -/
theorem card_add_natCard_eq_card_edgeSupport (hF : G.IsElementary F) :
    #F + Nat.card {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2} =
      #(edgeSupport F) := by
  classical
  have hsum := (fromEdgeSet (F : Set (Sym2 V))).sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, coe_edgeFinset,
    edgeSet_fromEdgeSet_of_forall_not_isDiag hF.not_isDiag, Set.ncard_coe_finset] at hsum
  simp only [← edgeDegree_eq_degree_fromEdgeSet hF.not_isDiag] at hsum
  -- A covered vertex has degree `1` or `2`.
  have hdeg (x : V) : edgeDegree F x + (if edgeDegree F x = 1 then 1 else 0) =
      2 * if x ∈ edgeSupport F then 1 else 0 := by
    have := hF.edgeDegree_le_two x
    have := edgeDegree_pos_iff (F := F) (x := x)
    split_ifs <;> grind
  have htot := Finset.sum_congr (rfl : (univ : Finset V) = univ) fun x _ ↦ hdeg x
  rw [sum_add_distrib, hsum, ← card_filter, hF.card_filter_edgeDegree_eq_one, ← mul_sum,
    ← card_filter, filter_univ_mem] at htot
  omega

/-- **The components that are single edges.** For an elementary set they number the covered vertices
minus the edges. -/
theorem card_edgeSupport_sub_card_eq_natCard (hF : G.IsElementary F) :
    #(edgeSupport F) - #F =
      Nat.card {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2} := by
  rw [← hF.card_add_natCard_eq_card_edgeSupport, Nat.add_sub_cancel_left]

/-- The nontrivial components of an elementary set are its single edges and its cycles. -/
private theorem elemComponents_eq_add (hF : G.IsElementary F) :
    elemComponents F =
      Nat.card {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent // Nat.card C = 2} +
      Nat.card {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent //
        ∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n)} := by
  classical
  rw [elemComponents_eq_natCard hF.not_isDiag, ← Nat.card_sum]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun C ↦ ?_).trans
    (subtypeOrEquiv _ _ (Pi.disjoint_iff.mpr fun C ↦ Prop.disjoint_iff.mpr ?_))) <;>
    obtain ⟨v, hv⟩ := C.nonempty_supp
  · rw [hF.natCard_eq_two_iff hv, hF.exists_iso_cycleGraph_iff hv, hF.nontrivial_supp_iff hv]
  · rw [hF.natCard_eq_two_iff hv, hF.exists_iso_cycleGraph_iff hv]
    omega

/-- **The components that are cycles.** For an elementary set, `elemCycles F` is the number of
components of the spanning graph `(V, F)` that are cycles. -/
theorem elemCycles_eq_natCard (hF : G.IsElementary F) :
    elemCycles F = Nat.card {C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent //
      ∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n)} := by
  rw [elemCycles_def, hF.card_edgeSupport_sub_card_eq_natCard, hF.elemComponents_eq_add,
    Nat.add_sub_cancel_left]

/-- **Counting.** An elementary set covers at least as many vertices as it has edges and at most
twice as many, and the difference, the number of components that are single edges, is at most the
number of nontrivial components. -/
theorem card_le_card_edgeSupport (hF : G.IsElementary F) :
    #F ≤ #(edgeSupport F) ∧ #(edgeSupport F) ≤ 2 * #F ∧
      #(edgeSupport F) - #F ≤ elemComponents F := by
  refine ⟨Nat.le.intro hF.card_add_natCard_eq_card_edgeSupport, card_edgeSupport_le F, ?_⟩
  rw [hF.card_edgeSupport_sub_card_eq_natCard, hF.elemComponents_eq_add]
  exact Nat.le_add_right _ _

end IsElementary

/-- **Elementary sets are the disjoint unions of edges and cycles.** A set of edges of `G` is
elementary exactly when every nontrivial component of its spanning graph is a single edge, that is
has two vertices, or a cycle. -/
theorem isElementary_iff_forall_connectedComponent :
    G.IsElementary F ↔ F ⊆ G.edgeFinset ∧
      ∀ C : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent, C.supp.Nontrivial →
        Nat.card C = 2 ∨ ∃ n, 3 ≤ n ∧ Nonempty (C.toSimpleGraph ≃g cycleGraph n) := by
  classical
  constructor
  · refine fun hF ↦ ⟨hF.subset_edgeFinset, fun C hC ↦ ?_⟩
    obtain ⟨v, hv⟩ := C.nonempty_supp
    rwa [hF.natCard_eq_two_iff hv, hF.exists_iso_cycleGraph_iff hv, ← hF.nontrivial_supp_iff hv]
  · rintro ⟨hFG, h⟩
    have hdiag (e) (he : e ∈ F) : ¬ e.IsDiag :=
      G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hFG he))
    -- A component with an edge is regular, of degree `1` or `2`.
    have hreg (x : V) (hx : x ∈ edgeSupport F) : ∃ d, (d = 1 ∨ d = 2) ∧
        ∀ y, (fromEdgeSet (F : Set (Sym2 V))).Reachable x y → edgeDegree F y = d := by
      let C := (fromEdgeSet (F : Set (Sym2 V))).connectedComponentMk x
      obtain ⟨d, hd, hC⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ C.toSimpleGraph.IsRegularOfDegree d := by
        rcases h C (nontrivial_supp_connectedComponentMk_iff.mpr
          (by rwa [← coe_edgeSupport hdiag])) with h1 | ⟨n, hn, ⟨φ⟩⟩
        · exact ⟨1, .inl rfl, C.connected_toSimpleGraph.isRegularOfDegree_one_iff.mpr h1⟩
        · exact ⟨2, .inr rfl, fun y ↦
            (φ.degree_eq y).symm.trans (isRegularOfDegree_cycleGraph hn _)⟩
      exact ⟨d, hd, fun y hy ↦ (edgeDegree_eq_degree_toSimpleGraph hdiag C
        ⟨y, (ConnectedComponent.sound hy).symm⟩).trans (hC _)⟩
    refine (G.isElementary_iff F).mpr ⟨hFG, fun x ↦ ?_⟩
    by_cases hx : x ∈ edgeSupport F
    · obtain ⟨d, hd, hy⟩ := hreg x hx
      rw [hy x .rfl]
      refine ⟨by omega, fun hd1 e he hxe y hye ↦ (hy y ?_).trans hd1⟩
      rcases eq_or_ne x y with rfl | hxy
      · rfl
      · obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hxe, hye⟩
        exact ((fromEdgeSet_adj _).mpr ⟨he, hxy⟩).reachable
    · rw [← edgeDegree_pos_iff] at hx
      omega

end IsElementary

end SimpleGraph
