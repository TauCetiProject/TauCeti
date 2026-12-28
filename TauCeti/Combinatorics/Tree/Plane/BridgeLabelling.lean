/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.BridgeTuple
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Bridge labellings of plane trees

A bridge labelling of a plane tree `t` is an integer label function `ℓ : List ℕ → ℤ` on
Ulam–Harris addresses with root label `0` which vanishes off the vertices of `t` and satisfies the
following condition at every vertex `u` with children `u ++ [1], …, u ++ [k]`: the labels of the
children minus the label of `u` form a bridge tuple (`TauCeti.IsBridgeTuple`). In other words, the
labels `ℓ u, ℓ (u ++ [1]), …, ℓ (u ++ [k])` go down by at most `1` at each step, and if `u` has a
child then the last child has the label of `u` (`TauCeti.PlaneTree.isBridgeLabelling_iff`). These
are the labels of the one-type trees that encode pointed bipartite planar maps through the
Bouttier–Di Francesco–Guitter and Janson–Stefánsson bijections. They differ from the labellings of
the Cori–Vauquelin–Schaeffer bijection (`TauCeti.PlaneTree.IsLabelling`), where the labels of a
vertex and of each of its children differ by at most `1`.

The bridge tuples at distinct vertices can be chosen independently
(`TauCeti.PlaneTree.bridgeLabellingEquiv`). Hence the number of bridge labellings of `t` is the
product of `(2 * k - 1).choose (k - 1)` over the numbers of children `k` of the vertices of `t`
(`TauCeti.PlaneTree.natCard_bridgeLabelling`), where the factor is `1` for `k = 0`. It depends
only on how many vertices have each number of children, which gives the number of bridge-labelled
trees with prescribed numbers of children
(`Finsupp.mul_natCard_bridgeLabelledTree_count_degrees`).

## References

* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), 448–503, https://arxiv.org/abs/1612.08618v2, §2.2, p. 7,
  and Remark 2, p. 13.
* C. Marzouk, *On scaling limits of planar maps with stable face-degrees*, ALEA Lat. Am. J.
  Probab. Math. Stat. 15 (2018), 1089–1122, https://arxiv.org/abs/1803.07899v1, §2.2, (1), p. 6,
  and §2.4, p. 9.
* J. Bouttier, P. Di Francesco and E. Guitter, *Planar maps as labeled mobiles*, Electron. J.
  Combin. 11 (2004), R69, https://arxiv.org/abs/math/0405099v3, §2, for the first bijection.
* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), 1045–1081, https://arxiv.org/abs/1212.5072v2, §3, for the second.
-/

public section

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-- A bridge labelling of a plane tree: the root has label `0`, the labels of the children of a
vertex `u` minus the label of `u` form a bridge tuple, and the label function vanishes off the
vertices. -/
def IsBridgeLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 0 ∧
    (∀ u ∈ t.vertices, IsBridgeTuple fun j : Fin (t.degreeAt u) ↦ ℓ (u ++ [j.val + 1]) - ℓ u) ∧
    ∀ u ∉ t.vertices, ℓ u = 0

theorem isBridgeLabelling_def (t : PlaneTree α) (ℓ : List ℕ → ℤ) :
    t.IsBridgeLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ u ∈ t.vertices,
        IsBridgeTuple fun j : Fin (t.degreeAt u) ↦ ℓ (u ++ [j.val + 1]) - ℓ u) ∧
      ∀ u ∉ t.vertices, ℓ u = 0 :=
  Iff.rfl

/-- A bridge labelling in terms of the labels: the root has label `0`, and at every address `u` with
`k ≥ 1` children, which is then a vertex, the labels `ℓ u, ℓ (u ++ [1]), …, ℓ (u ++ [k])` go down
by at most `1` at each step and the last one is `ℓ u`. Off the vertices the label function
vanishes. -/
theorem isBridgeLabelling_iff {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsBridgeLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ u, 1 ≤ t.degreeAt u → ℓ u - 1 ≤ ℓ (u ++ [1]) ∧
        (∀ j, 1 ≤ j → j < t.degreeAt u → ℓ (u ++ [j]) - 1 ≤ ℓ (u ++ [j + 1])) ∧
        ℓ (u ++ [t.degreeAt u]) = ℓ u) ∧
      ∀ u ∉ t.vertices, ℓ u = 0 := by
  rw [isBridgeLabelling_def]
  refine and_congr_right' (and_congr_left' (forall_congr' fun u ↦ ?_))
  rcases Nat.eq_zero_or_pos (t.degreeAt u) with h | h
  · rw [h]
    simp
  · have hu : u ∈ t.vertices := by_contra fun hu ↦ h.ne' (degreeAt_eq_zero_of_notMem hu)
    rw [imp_iff_right hu, imp_iff_right (Nat.succ_le_of_lt h)]
    exact isBridgeTuple_sub_iff h (ℓ u) fun j ↦ ℓ (u ++ [j])

namespace IsBridgeLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a bridge-labelled tree has label `0`. -/
theorem apply_nil (h : t.IsBridgeLabelling ℓ) : ℓ [] = 0 :=
  h.1

/-- The labels of the children of a vertex minus the label of the vertex form a bridge tuple. For
an address `u` which is not a vertex, this is the empty tuple. -/
theorem isBridgeTuple (h : t.IsBridgeLabelling ℓ) (u : List ℕ) :
    IsBridgeTuple fun j : Fin (t.degreeAt u) ↦ ℓ (u ++ [j.val + 1]) - ℓ u := by
  by_cases hu : u ∈ t.vertices
  · exact h.2.1 u hu
  · rw [degreeAt_eq_zero_of_notMem hu]
    exact isBridgeTuple_fin_zero _

/-- A bridge labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsBridgeLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2 u hu

/-- The label of the first child of `u` is at least the label of `u` minus `1`. -/
theorem sub_one_le_apply_append_one (h : t.IsBridgeLabelling ℓ) {u : List ℕ}
    (hu : u ++ [1] ∈ t.vertices) : ℓ u - 1 ≤ ℓ (u ++ [1]) :=
  ((isBridgeLabelling_iff.1 h).2.1 u (append_singleton_mem_vertices_iff.1 hu).2).1

/-- From a child of a vertex to the next child, the label goes down by at most `1`. -/
theorem sub_one_le_apply_append_succ (h : t.IsBridgeLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hj : 1 ≤ j) (hu : u ++ [j + 1] ∈ t.vertices) : ℓ (u ++ [j]) - 1 ≤ ℓ (u ++ [j + 1]) := by
  have := (append_singleton_mem_vertices_iff.1 hu).2
  exact ((isBridgeLabelling_iff.1 h).2.1 u (by omega)).2.1 j hj this

/-- The last child of a vertex has the label of the vertex. -/
theorem apply_append_degreeAt (h : t.IsBridgeLabelling ℓ) {u : List ℕ} (hu : 1 ≤ t.degreeAt u) :
    ℓ (u ++ [t.degreeAt u]) = ℓ u :=
  ((isBridgeLabelling_iff.1 h).2.1 u hu).2.2

end IsBridgeLabelling

/-- The zero function is a bridge labelling of every plane tree. -/
@[simp] theorem isBridgeLabelling_zero (t : PlaneTree α) : t.IsBridgeLabelling 0 :=
  isBridgeLabelling_iff.2 ⟨rfl, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- A function with value `0` at the root and off the vertices is a bridge labelling iff its
offsets at each vertex form a bridge tuple. -/
theorem isBridgeLabelling_iff_childOffsetsEquiv {t : PlaneTree α}
    (ℓ : {ℓ : List ℕ → ℤ // ℓ [] = 0 ∧ ∀ u ∉ t.vertices, ℓ u = 0}) :
    t.IsBridgeLabelling ℓ.val ↔ ∀ u, IsBridgeTuple (t.childOffsetsEquiv ℓ u) := by
  have h (u : TreeVertex t) : t.childOffsetsEquiv ℓ u =
      fun j ↦ ℓ.val (u.val ++ [j.val + 1]) - ℓ.val u.val := funext (childOffsetsEquiv_apply ℓ u)
  simp only [h, isBridgeLabelling_def, ℓ.property.1, Subtype.forall, true_and]
  exact and_iff_left ℓ.property.2

variable (t : PlaneTree α)

/-- The bridge labellings of a plane tree correspond to the choices of a bridge tuple at each
vertex, of length the number of children of the vertex. The tuple at `u` lists the labels of the
children of `u` minus the label of `u`. -/
noncomputable def bridgeLabellingEquiv :
    {ℓ : List ℕ → ℤ // t.IsBridgeLabelling ℓ} ≃
      ∀ u : TreeVertex t, {x : Fin (t.degreeAt u) → ℤ // IsBridgeTuple x} :=
  (Equiv.subtypeSubtypeEquivSubtype fun h ↦ ⟨h.1, h.2.2⟩).symm.trans <|
    (t.childOffsetsEquiv.subtypeEquiv isBridgeLabelling_iff_childOffsetsEquiv).trans
      Equiv.subtypePiEquivPi

/-- The bridge tuple at `u` of a bridge labelling lists the labels of the children of `u` minus the
label of `u`. -/
@[simp] theorem bridgeLabellingEquiv_apply_coe
    (ℓ : {ℓ : List ℕ → ℤ // t.IsBridgeLabelling ℓ}) (u : TreeVertex t)
    (j : Fin (t.degreeAt u)) :
    (t.bridgeLabellingEquiv ℓ u).val j = ℓ.val (u.val ++ [j.val + 1]) - ℓ.val u.val := by
  -- Both equivalences of subtypes keep the underlying function, by definition.
  have h : (t.bridgeLabellingEquiv ℓ u).val =
      t.childOffsetsEquiv ⟨ℓ.val, ℓ.property.1, ℓ.property.2.2⟩ u := rfl
  rw [h, childOffsetsEquiv_apply]

/-- In the bridge labelling with bridge tuples `x`, the label of the child `u ++ [j + 1]` is the
label of `u` plus the entry `j` of `x u`. With the root label `0`, this computes the label of every
vertex. -/
theorem bridgeLabellingEquiv_symm_apply_append_singleton
    (x : ∀ u : TreeVertex t, {x : Fin (t.degreeAt u) → ℤ // IsBridgeTuple x}) (u : TreeVertex t)
    (j : Fin (t.degreeAt u)) :
    (t.bridgeLabellingEquiv.symm x).val (u.val ++ [j.val + 1]) =
      (t.bridgeLabellingEquiv.symm x).val u.val + (x u).val j := by
  rw [← sub_eq_iff_eq_add', ← bridgeLabellingEquiv_apply_coe, Equiv.apply_symm_apply]

/-- The number of bridge labellings of a plane tree is the product of
`(2 * k - 1).choose (k - 1)` over the numbers `k` of children of its vertices. The factor of a
vertex without children is `1`. -/
theorem natCard_bridgeLabelling :
    Nat.card {ℓ : List ℕ → ℤ // t.IsBridgeLabelling ℓ} =
      (t.degrees.map fun k ↦ (2 * k - 1).choose (k - 1)).prod := by
  rw [Nat.card_congr t.bridgeLabellingEquiv, Nat.card_pi, degrees_eq_map_degreeAt, List.map_map,
    ← prod_treeVertex]
  simp only [natCard_bridgeTuple, Function.comp_apply]

/-- A plane tree has finitely many bridge labellings. -/
instance finite_bridgeLabelling : Finite {ℓ : List ℕ → ℤ // t.IsBridgeLabelling ℓ} :=
  Finite.of_equiv _ t.bridgeLabellingEquiv.symm

end PlaneTree

/-- Bridge-labelled trees with `n` edges: unlabelled plane trees with `n + 1` vertices together
with a bridge labelling. -/
@[expose] def BridgeLabelledTree (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsBridgeLabelling p.2}

theorem bridgeLabelledTree_def (n : ℕ) : BridgeLabelledTree n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsBridgeLabelling p.2} :=
  (rfl)

end TauCeti

namespace Finsupp

open TauCeti

/-- The number of bridge-labelled trees by type, in multiplied form. Let `m : ℕ →₀ ℕ` be a type
with `n + 1` vertices (`hcard`) and degree sum `n` (`hdeg`). Then `n + 1` times the number of
bridge-labelled trees with `n` edges having exactly `m k` vertices with `k` children for every `k`
is `m.multinomial` times the product of the numbers `(2 * k - 1).choose (k - 1) ^ m k`. Neither
hypothesis can be dropped: for `m = 0` and `n = 0`, and for two vertices without children and
`n = 1`, there is no such tree and the right-hand side is `1`. -/
theorem mul_natCard_bridgeLabelledTree_count_degrees {n : ℕ} (m : ℕ →₀ ℕ)
    (hcard : (m.sum fun _ c ↦ c) = n + 1) (hdeg : (m.sum fun k c ↦ k * c) = n) :
    (n + 1) * Nat.card {x : BridgeLabelledTree n // ∀ k, x.val.1.degrees.count k = m k} =
      m.multinomial * m.prod fun k c ↦ (2 * k - 1).choose (k - 1) ^ c := by
  let T := {t : PlaneTree Unit // t.size = n + 1 ∧ ∀ k, t.degrees.count k = m k}
  -- Split a bridge-labelled tree into its tree and its bridge labelling. The first equivalence
  -- unfolds the `@[expose]` definition `BridgeLabelledTree n` to its subtype, as recorded by
  -- `bridgeLabelledTree_def`.
  let e : {x : BridgeLabelledTree n // ∀ k, x.val.1.degrees.count k = m k} ≃
      Σ t : T, {ℓ : List ℕ → ℤ // t.val.IsBridgeLabelling ℓ} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun p : PlaneTree Unit × (List ℕ → ℤ) ↦ p.1.size = n + 1 ∧ p.1.IsBridgeLabelling p.2)
      fun p ↦ ∀ k, p.1.degrees.count k = m k).trans <|
    ((Equiv.sigmaEquivProd _ _).symm.subtypeEquiv fun _ ↦ and_right_comm).trans
      Equiv.subtypeSigmaEquivSigma
  -- The number of bridge labellings is the same for all trees of type `m`.
  have hfibre (t : T) : Nat.card {ℓ : List ℕ → ℤ // t.val.IsBridgeLabelling ℓ} =
      m.prod fun k c ↦ (2 * k - 1).choose (k - 1) ^ c := by
    have hsupp : t.val.degrees.toFinset = m.support := by
      ext k
      rw [List.mem_toFinset, ← List.count_pos_iff, t.property.2, Finsupp.mem_support_iff,
        Nat.pos_iff_ne_zero]
    rw [PlaneTree.natCard_bridgeLabelling, Finset.prod_list_map_count, hsupp]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [t.property.2]
  rw [Nat.card_congr e, Nat.card_sigma_of_forall_card_eq hfibre, mul_left_comm,
    mul_card_planeTree_count_degrees m hcard (by rw [hdeg]), mul_comm]

end Finsupp
