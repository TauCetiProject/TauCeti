/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.BridgeLabelling
public import TauCeti.Combinatorics.Tree.Plane.JansonStefansson
import TauCeti.Data.List.Range

/-!
# Labelled mobiles and the Janson–Stefánsson bijection

Colour the vertices of a plane tree by the parity of their depth: white at even depth, the root
among them, and black at odd depth. A mobile labelling gives integer labels to the white vertices,
with label `0` at the root, such that around each black vertex the labels of its white neighbours,
read in cyclic order, go down by at most `1` from each neighbour to the next
(`TauCeti.PlaneTree.IsMobileLabelling`). It is a function `List ℕ → ℤ` on Ulam–Harris addresses
that vanishes at the black vertices and off the vertices. A plane tree with a mobile labelling is a
labelled mobile (`TauCeti.LabelledMobile`). Labelled mobiles drawn as combinatorial maps, with
labels on the darts, are treated separately (`TauCeti.CombinatorialMap.IsMobileMap`).
The Bouttier–Di Francesco–Guitter bijection codes pointed bipartite planar maps by labelled
mobiles, and a black vertex with `k` neighbours stands for a face of degree `2k`.

The white neighbours of a black vertex `u` are its children `u ++ [1], …, u ++ [d]` and its parent
`u.dropLast`. In cyclic order from the parent, the labels of `u ++ [1], …, u ++ [d], u.dropLast`
minus the label of the parent form a bridge tuple (`TauCeti.IsBridgeTuple`) of length `d + 1`. In
the Janson–Stefánsson tree `TauCeti.PlaneTree.jsWhite` the vertex `u` has `d + 1` children. This
gives a bijection from the mobile labellings of a plane tree `t` to the bridge labellings of
`t.jsWhite` (`TauCeti.PlaneTree.mobileLabellingEquivBridgeLabelling`). The depth-first walk around
`t` is at a white vertex at its even steps. The labels of the vertices of `t.jsWhite`, in
depth-first order, are the labels read by the walk around `t` at these steps
(`TauCeti.PlaneTree.map_vertices_mobileLabellingEquivBridgeLabelling`), and this property
determines the bijection (`TauCeti.PlaneTree.mobileLabellingEquivBridgeLabelling_eq_iff`).

## Main results

* `TauCeti.PlaneTree.isMobileLabelling_iff`: mobile labellings in terms of the labels.
* `TauCeti.PlaneTree.mobileLabellingEquivBridgeLabelling`: the bijection between the mobile
  labellings of `t` and the bridge labellings of `t.jsWhite`.
* `TauCeti.PlaneTree.natCard_mobileLabelling`: the number of mobile labellings of `t` is the product
  of `(2 * d + 1).choose d` over the numbers `d` of children of the black vertices.
* `TauCeti.labelledMobileEquivBridgeLabelledTree`: the bijection between labelled mobiles and
  bridge-labelled trees with `n` edges.

## References

* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), 1045–1081, https://arxiv.org/abs/1212.5072v2, §2, (2.1), p. 6, and
  (2.5)–(2.6), p. 8, for labelled mobiles and their number, and §3 for the bijection of trees.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), 448–503, https://arxiv.org/abs/1612.08618v2, §2.4 and
  Lemma 1, p. 10, for the labels read along the walk.
* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*,
  Ann. Probab. 35 (2007), 1642–1705, https://arxiv.org/abs/math/0504110v3, (8), p. 16, and (11),
  p. 18.
* J. Bouttier, P. Di Francesco and E. Guitter, *Planar maps as labeled mobiles*, Electron. J.
  Combin. 11 (2004), R69, https://arxiv.org/abs/math/0405099v3, §2.
-/

public section

namespace TauCeti

namespace PlaneTree

variable {α : Type*}

/-! ### Mobile labellings -/

/-- A mobile labelling of a plane tree, whose vertices are white at even depth and black at odd
depth. The root has label `0`. At every black vertex `u` with `d` children, the labels of the white
vertices `u ++ [1], …, u ++ [d], u.dropLast`, which are its children and then its parent, minus the
label of the parent form a bridge tuple. The label function vanishes at the black vertices and off
the vertices, so it is determined by the labels of the white vertices. -/
def IsMobileLabelling (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ℓ [] = 0 ∧
    (∀ u ∈ t.vertices, Odd u.length → IsBridgeTuple fun j : Fin (t.degreeAt u + 1) ↦
      (if j.val < t.degreeAt u then ℓ (u ++ [j.val + 1]) else ℓ u.dropLast) - ℓ u.dropLast) ∧
    ∀ u, u ∉ t.vertices ∨ Odd u.length → ℓ u = 0

theorem isMobileLabelling_def (t : PlaneTree α) (ℓ : List ℕ → ℤ) :
    t.IsMobileLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ u ∈ t.vertices, Odd u.length → IsBridgeTuple fun j : Fin (t.degreeAt u + 1) ↦
        (if j.val < t.degreeAt u then ℓ (u ++ [j.val + 1]) else ℓ u.dropLast) - ℓ u.dropLast) ∧
      ∀ u, u ∉ t.vertices ∨ Odd u.length → ℓ u = 0 :=
  Iff.rfl

/-- The bridge tuple condition at an address `u` with `d ≥ 1` children in terms of the labels: the
labels of `u.dropLast, u ++ [1], …, u ++ [d], u.dropLast` go down by at most `1` at each step. -/
private theorem isBridgeTuple_neighbours_iff {t : PlaneTree α} {ℓ : List ℕ → ℤ} {u : List ℕ}
    (h : 1 ≤ t.degreeAt u) : (IsBridgeTuple fun j : Fin (t.degreeAt u + 1) ↦
        (if j.val < t.degreeAt u then ℓ (u ++ [j.val + 1]) else ℓ u.dropLast) - ℓ u.dropLast) ↔
      ℓ u.dropLast - 1 ≤ ℓ (u ++ [1]) ∧
        (∀ j, 1 ≤ j → j < t.degreeAt u → ℓ (u ++ [j]) - 1 ≤ ℓ (u ++ [j + 1])) ∧
        ℓ (u ++ [t.degreeAt u]) - 1 ≤ ℓ u.dropLast := by
  -- The label of the neighbour number `j` of `u` after its parent, which comes last.
  have key := isBridgeTuple_sub_iff (Nat.succ_pos (t.degreeAt u)) (ℓ u.dropLast)
    fun j ↦ if j ≤ t.degreeAt u then ℓ (u ++ [j]) else ℓ u.dropLast
  simp only [Nat.succ_eq_add_one, Nat.succ_le_iff, Order.lt_add_one_iff] at key
  rw [key]
  simp only [Nat.succ_le_iff.1 h, ite_true, lt_irrefl, ite_false,
    and_true]
  refine and_congr_right' ⟨fun H ↦ ⟨fun j hj hjd ↦ ?_, ?_⟩, ?_⟩
  · simpa [hjd, hjd.le] using H j hj hjd.le
  · simpa using H _ h le_rfl
  · rintro ⟨H, H'⟩ j hj hjd
    rcases hjd.lt_or_eq with hlt | rfl
    · simpa [hlt, hlt.le] using H j hj hlt
    · simpa using H'

/-- A mobile labelling in terms of the labels: the root has label `0`, and around every address `u`
of odd depth with `d ≥ 1` children, which is then a black vertex, the labels of the white vertices
`u.dropLast, u ++ [1], …, u ++ [d], u.dropLast` go down by at most `1` at each step. The label
function vanishes at the addresses of odd depth and off the vertices. A black vertex without
children gives no condition. -/
theorem isMobileLabelling_iff {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsMobileLabelling ℓ ↔ ℓ [] = 0 ∧
      (∀ u, Odd u.length → 1 ≤ t.degreeAt u → ℓ u.dropLast - 1 ≤ ℓ (u ++ [1]) ∧
        (∀ j, 1 ≤ j → j < t.degreeAt u → ℓ (u ++ [j]) - 1 ≤ ℓ (u ++ [j + 1])) ∧
        ℓ (u ++ [t.degreeAt u]) - 1 ≤ ℓ u.dropLast) ∧
      ∀ u, u ∉ t.vertices ∨ Odd u.length → ℓ u = 0 := by
  rw [isMobileLabelling_def]
  refine and_congr_right' (and_congr_left' (forall_congr' fun u ↦ ?_))
  rcases Nat.eq_zero_or_pos (t.degreeAt u) with h | h
  · rw [h]
    simp
  · have hu : u ∈ t.vertices := by_contra fun hu ↦ h.ne' (degreeAt_eq_zero_of_notMem hu)
    rw [imp_iff_right hu, imp_iff_right (Nat.succ_le_of_lt h), isBridgeTuple_neighbours_iff h]

namespace IsMobileLabelling

variable {t : PlaneTree α} {ℓ : List ℕ → ℤ}

/-- The root of a labelled mobile has label `0`. -/
theorem apply_nil (h : t.IsMobileLabelling ℓ) : ℓ [] = 0 :=
  h.1

/-- A mobile labelling vanishes off the vertices. -/
theorem apply_eq_zero_of_notMem (h : t.IsMobileLabelling ℓ) {u : List ℕ} (hu : u ∉ t.vertices) :
    ℓ u = 0 :=
  h.2.2 u (.inl hu)

/-- A mobile labelling vanishes at the black vertices. -/
theorem apply_eq_zero_of_odd (h : t.IsMobileLabelling ℓ) {u : List ℕ} (hu : Odd u.length) :
    ℓ u = 0 :=
  h.2.2 u (.inr hu)

/-- At every address `u`, the labels of the children of `u` and then of its parent `u.dropLast`,
minus the label of the parent, form a bridge tuple. If `u` is a white vertex, or not a vertex, then
all entries are `0`. -/
theorem isBridgeTuple (h : t.IsMobileLabelling ℓ) (u : List ℕ) :
    IsBridgeTuple fun j : Fin (t.degreeAt u + 1) ↦
      (if j.val < t.degreeAt u then ℓ (u ++ [j.val + 1]) else ℓ u.dropLast) - ℓ u.dropLast := by
  by_cases hut : u ∈ t.vertices
  · rcases Nat.even_or_odd u.length with hu | hu
    · have hparent : ℓ u.dropLast = 0 := by
        rcases eq_or_ne u [] with rfl | hne
        · simpa using h.apply_nil
        · refine h.apply_eq_zero_of_odd ?_
          rw [List.length_dropLast]
          exact Nat.Even.sub_odd (List.length_pos_iff.2 hne) hu odd_one
      have hchild (j : ℕ) : ℓ (u ++ [j + 1]) = 0 :=
        h.apply_eq_zero_of_odd (by simpa using hu.add_one)
      simp only [hparent, hchild, ite_self, sub_zero]
      exact isBridgeTuple_zero
    · exact h.2.1 u hut hu
  · rw [degreeAt_eq_zero_of_notMem hut]
    simp

/-- The label of the first child of `u` is at least the label of the parent of `u` minus `1`. This
is a condition on a labelling only if `u` is black: otherwise both labels are `0`. -/
theorem sub_one_le_apply_append_one (h : t.IsMobileLabelling ℓ) {u : List ℕ}
    (hu : u ++ [1] ∈ t.vertices) : ℓ u.dropLast - 1 ≤ ℓ (u ++ [1]) :=
  ((isBridgeTuple_neighbours_iff (append_singleton_mem_vertices_iff.1 hu).2).1
    (h.isBridgeTuple u)).1

/-- From a child of a vertex to the next child, the label goes down by at most `1`. -/
theorem sub_one_le_apply_append_succ (h : t.IsMobileLabelling ℓ) {u : List ℕ} {j : ℕ}
    (hj : 1 ≤ j) (hu : u ++ [j + 1] ∈ t.vertices) : ℓ (u ++ [j]) - 1 ≤ ℓ (u ++ [j + 1]) := by
  have := (append_singleton_mem_vertices_iff.1 hu).2
  exact ((isBridgeTuple_neighbours_iff (by omega)).1 (h.isBridgeTuple u)).2.1 j hj this

/-- The label of the parent of `u` is at least the label of the last child of `u` minus `1`. This is
a condition on a labelling only if `u` is black: otherwise both labels are `0`. -/
theorem apply_append_degreeAt_sub_one_le (h : t.IsMobileLabelling ℓ) {u : List ℕ}
    (hu : 1 ≤ t.degreeAt u) : ℓ (u ++ [t.degreeAt u]) - 1 ≤ ℓ u.dropLast :=
  ((isBridgeTuple_neighbours_iff hu).1 (h.isBridgeTuple u)).2.2

end IsMobileLabelling

/-- The zero function is a mobile labelling of every plane tree. -/
@[simp] theorem isMobileLabelling_zero (t : PlaneTree α) : t.IsMobileLabelling 0 :=
  isMobileLabelling_iff.2 ⟨rfl, fun _ _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-! ### The white vertex that gives its label to a vertex of the Janson–Stefánsson tree

A leaf of `t.jsWhite` is a white vertex of `t` and keeps its label. Another vertex of `t.jsWhite` is
a black vertex of `t` and takes the label of its parent in `t`. -/

/-- The address in `t` of the white vertex that gives its label to the vertex `v` of `t.jsWhite`. In
`(node a (node b ws :: bs)).jsWhite` the root is `b` and takes the label of `a`, the next subtrees
are the images of the trees of `ws`, and the last subtree is the image of `node a bs`, in which the
children of `a` are numbered from `1` instead of `2`. The value has no meaning if `v` is not a
vertex of `t.jsWhite`. -/
private def jsCorner : PlaneTree α → List ℕ → List ℕ
  | node a (node _ ws :: bs), (j + 1) :: v =>
    if h : j < ws.length then 1 :: (j + 1) :: jsCorner ws[j] v
    else (jsCorner (node a bs) v).modifyHead (· + 1)
  | _, _ => []

private theorem jsCorner_nil (t : PlaneTree α) : jsCorner t [] = [] := by
  unfold jsCorner; split <;> simp_all

private theorem jsCorner_leaf (a : α) (v : List ℕ) : jsCorner (leaf a) v = [] := by
  simp [leaf_def, jsCorner]

private theorem jsCorner_cons_of_lt (a b : α) (ws bs : PlaneForest α) {j : ℕ} (v : List ℕ)
    (h : j < ws.length) :
    jsCorner (node a (node b ws :: bs)) ((j + 1) :: v) = 1 :: (j + 1) :: jsCorner ws[j] v := by
  rw [jsCorner, dite_eq_left h]

private theorem jsCorner_cons_length (a b : α) (ws bs : PlaneForest α) (v : List ℕ) :
    jsCorner (node a (node b ws :: bs)) ((ws.length + 1) :: v) =
      (jsCorner (node a bs) v).modifyHead (· + 1) := by
  rw [jsCorner, dite_eq_right (lt_irrefl _)]

private theorem jsCorner_ne_zero_cons (t : PlaneTree α) (v u : List ℕ) :
    jsCorner t v ≠ 0 :: u := by
  unfold jsCorner
  split
  · split_ifs
    · simp
    · cases jsCorner _ _ <;> simp
  · simp

/-- The recursion for the images of the children `ws` of the first black vertex, numbered from `i`:
the walk around these trees, at its even steps. The function `F` stands for `jsCorner` and `G` for
the prefix `1`. -/
private theorem map_jsCorner_verticesFrom {ws : PlaneForest α}
    (h : ∀ w ∈ ws, w.jsWhite.vertices.map (jsCorner w) =
      (List.range w.size).map fun k ↦ w.contourAddresses.getD (2 * k) [])
    (i : ℕ) {F G : List ℕ → List ℕ}
    (hF : ∀ j (hj : j < ws.length) v, F ((i + j) :: v) = G ((i + j) :: jsCorner ws[j] v)) :
    (PlaneForest.verticesFrom (ws.map jsWhite) i).map F = ((List.range (PlaneForest.size ws)).map
      fun k ↦ (PlaneForest.childContourAddresses ws i).getD (2 * k) []).map G := by
  induction ws generalizing i with
  | nil => simp
  | cons w ws ih =>
    have hw := w.size_pos
    -- The even steps of the walk around `w`, and then those around the other trees.
    have hsplit : ((List.range (PlaneForest.size (w :: ws))).map fun k ↦
          (PlaneForest.childContourAddresses (w :: ws) i).getD (2 * k) []) =
        ((List.range w.size).map fun k ↦ i :: w.contourAddresses.getD (2 * k) []) ++
          (List.range (PlaneForest.size ws)).map fun k ↦
            (PlaneForest.childContourAddresses ws (i + 1)).getD (2 * k) [] := by
      rw [PlaneForest.childContourAddresses_cons, List.append_cons, PlaneForest.size_cons,
        List.map_range_getD_mul_append two_pos (by simp; omega)]
      refine congrArg (· ++ _) (List.map_congr_left fun k hk ↦ ?_)
      have hk' : 2 * k < w.contourAddresses.length := by
        have := List.mem_range.1 hk
        rw [length_contourAddresses]
        omega
      rw [List.getD_append _ _ _ _ (by rwa [List.length_map])]
      simp [List.getElem?_eq_getElem hk']
    have hhead : (w.jsWhite.vertices.map (i :: ·)).map F =
        ((List.range w.size).map fun k ↦ i :: w.contourAddresses.getD (2 * k) []).map G := by
      have hF₀ : F ∘ (i :: ·) = (G ∘ (i :: ·)) ∘ jsCorner w := funext (hF 0 (by simp))
      rw [List.map_map, hF₀, ← List.map_map, h w (by simp), List.map_map, List.map_map]
      simp only [Function.comp_def]
    have htail := ih (fun s hs ↦ h s (by simp [hs])) (i + 1) fun j hj v ↦ by
      have := hF (j + 1) (by simpa using hj) v
      rwa [← Nat.add_assoc, Nat.add_right_comm] at this
    rw [hsplit, List.map_append, ← hhead, ← htail, List.map_cons, PlaneForest.verticesFrom_cons,
      List.map_append]

/-- The labels of `t.jsWhite`, in depth-first order, come from the vertices of `t` visited by the
walk around `t` at its even steps. -/
private theorem map_jsCorner_vertices (t : PlaneTree α) :
    t.jsWhite.vertices.map (jsCorner t) =
      (List.range t.size).map fun k ↦ t.contourAddr (2 * k) := by
  simp only [contourAddr_def]
  induction t using jsWhite_induction with
  | leaf a => simp [jsCorner_leaf]
  | node_cons a b ws bs hws hbs =>
    -- The even steps of the walk: at the root, around the trees `ws`, and around `node a bs`.
    have hsplit : ((List.range (node a (node b ws :: bs)).size).map fun k ↦
          (node a (node b ws :: bs)).contourAddresses.getD (2 * k) []) =
        [] :: (((List.range (PlaneForest.size ws)).map fun k ↦
            (PlaneForest.childContourAddresses ws 1).getD (2 * k) []).map (1 :: ·) ++
          ((List.range (node a bs).size).map fun k ↦
            (node a bs).contourAddresses.getD (2 * k) []).map (List.modifyHead (· + 1))) := by
      have hc : (node a (node b ws :: bs)).contourAddresses =
          [[], [1]] ++ ((PlaneForest.childContourAddresses ws 1).map (1 :: ·) ++
            (node a bs).contourAddresses.map (List.modifyHead (· + 1))) := by
        rw [contourAddresses_node_cons]
        simp
      have hsize : (node a (node b ws :: bs)).size =
          1 + (PlaneForest.size ws + (node a bs).size) := by
        simp [PlaneForest.size_def]; omega
      rw [hc, hsize, List.map_range_getD_mul_append two_pos (by simp),
        List.map_range_getD_mul_append two_pos (by simp), List.map_map, List.map_map]
      refine congrArg₂ (· ++ ·) (x' := [[]]) (by simp) (congrArg₂ _
        (List.map_congr_left fun k hk ↦ ?_)
        (List.map_congr_left fun k _ ↦ List.getD_map _ [] (List.modifyHead (· + 1))))
      have hk' : 2 * k < (PlaneForest.childContourAddresses ws 1).length := by simpa using hk
      simp [List.getElem?_eq_getElem hk']
    have hws' := map_jsCorner_verticesFrom hws 1 (F := jsCorner (node a (node b ws :: bs)))
      (G := (1 :: ·)) fun j hj v ↦ by rw [Nat.add_comm 1 j, jsCorner_cons_of_lt _ _ _ _ _ hj]
    have hbs' : ((node a bs).jsWhite.vertices.map ((1 + ws.length) :: ·)).map
        (jsCorner (node a (node b ws :: bs))) =
          ((node a bs).jsWhite.vertices.map (jsCorner (node a bs))).map
            (List.modifyHead (· + 1)) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun v _ ↦ ?_
      rw [Function.comp_apply, Nat.add_comm, jsCorner_cons_length, Function.comp_apply]
    rw [hsplit, ← hws', ← hbs, ← hbs']
    simp [jsCorner_nil]

/-- The vertices that give their labels are the white vertices. -/
private theorem exists_jsCorner_eq_iff {t : PlaneTree α} {u : List ℕ} :
    (∃ v ∈ t.jsWhite.vertices, jsCorner t v = u) ↔ u ∈ t.vertices ∧ Even u.length := by
  rw [← List.mem_map, map_jsCorner_vertices]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨t.contourAddr_mem_vertices _,
      (t.even_length_contourAddr_iff (by omega)).2 (even_two_mul k)⟩
  · rintro ⟨hu, he⟩
    have hle := idxOf_contourAddresses_le hu
    have hi := contourAddr_idxOf hu
    rw [← hi, t.even_length_contourAddr_iff (by omega)] at he
    obtain ⟨k, hk⟩ := he.two_dvd
    have := t.size_pos
    exact ⟨k, by omega, hk ▸ hi⟩

/-! ### The conditions on the labels around the vertices

The conditions at the vertices are stated here for label functions with any label at the root and
any values off the vertices, so that they can be compared by induction on the tree. -/

/-- The numbers `f 0, …, f (k - 1)` form a bridge tuple. -/
private def IsBridgeSeq (k : ℕ) (f : ℕ → ℤ) : Prop := IsBridgeTuple fun j : Fin k ↦ f j

private theorem isBridgeSeq_def (k : ℕ) (f : ℕ → ℤ) :
    IsBridgeSeq k f ↔ IsBridgeTuple fun j : Fin k ↦ f j :=
  Iff.rfl

private theorem isBridgeSeq_zero (f : ℕ → ℤ) : IsBridgeSeq 0 f :=
  (isBridgeSeq_def 0 f).2 (isBridgeTuple_fin_zero _)

private theorem isBridgeSeq_one {f : ℕ → ℤ} (h : f 0 = 0) : IsBridgeSeq 1 f := by
  simp [isBridgeSeq_def, h]

private theorem isBridgeSeq_congr {k : ℕ} {f g : ℕ → ℤ} (h : ∀ j < k, f j = g j) :
    IsBridgeSeq k f ↔ IsBridgeSeq k g := by
  rw [isBridgeSeq_def, isBridgeSeq_def, funext fun j : Fin k ↦ h j j.isLt]

/-- The condition of bridge labellings at the vertices. -/
private def IsBridgeLocal (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ∀ u, IsBridgeSeq (t.degreeAt u) fun j ↦ ℓ (u ++ [j + 1]) - ℓ u

/-- The condition of mobile labellings at the black vertices. -/
private def IsMobileLocal (t : PlaneTree α) (ℓ : List ℕ → ℤ) : Prop :=
  ∀ u : List ℕ, Odd u.length → IsBridgeSeq (t.degreeAt u + 1) fun j ↦
    (if j < t.degreeAt u then ℓ (u ++ [j + 1]) else ℓ u.dropLast) - ℓ u.dropLast

private theorem isBridgeLabelling_iff_isBridgeLocal {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsBridgeLabelling ℓ ↔ ℓ [] = 0 ∧ t.IsBridgeLocal ℓ ∧ ∀ u ∉ t.vertices, ℓ u = 0 :=
  ⟨fun h ↦ ⟨h.apply_nil, fun u ↦ (isBridgeSeq_def _ _).2 (h.isBridgeTuple u),
      fun _ ↦ h.apply_eq_zero_of_notMem⟩,
    fun h ↦ (isBridgeLabelling_def t ℓ).2
      ⟨h.1, fun u _ ↦ (isBridgeSeq_def _ _).1 (h.2.1 u), h.2.2⟩⟩

private theorem isMobileLabelling_iff_isMobileLocal {t : PlaneTree α} {ℓ : List ℕ → ℤ} :
    t.IsMobileLabelling ℓ ↔
      ℓ [] = 0 ∧ t.IsMobileLocal ℓ ∧ ∀ u, u ∉ t.vertices ∨ Odd u.length → ℓ u = 0 := by
  refine ⟨fun h ↦ ⟨h.apply_nil, fun u _ ↦ (isBridgeSeq_def _ _).2 (h.isBridgeTuple u),
    ((isMobileLabelling_def t ℓ).1 h).2.2⟩, fun h ↦ (isMobileLabelling_def t ℓ).2 ⟨h.1,
    fun u _ hu ↦ (isBridgeSeq_def _ _).1 (h.2.1 u hu), h.2.2⟩⟩

private theorem IsBridgeLocal.congr {t : PlaneTree α} {ℓ ℓ' : List ℕ → ℤ} (h : t.IsBridgeLocal ℓ)
    (h' : ∀ u ∈ t.vertices, ℓ u = ℓ' u) : t.IsBridgeLocal ℓ' := fun u ↦ by
  refine (isBridgeSeq_congr fun j hj ↦ ?_).1 (h u)
  have hu := append_singleton_mem_vertices_iff.2 ⟨Nat.succ_pos j, hj⟩
  rw [h' _ hu, h' _ (mem_vertices_of_append_mem hu)]

private theorem IsMobileLocal.congr {t : PlaneTree α} {ℓ ℓ' : List ℕ → ℤ} (h : t.IsMobileLocal ℓ)
    (h' : ∀ u ∈ t.vertices, Even u.length → ℓ u = ℓ' u) : t.IsMobileLocal ℓ' := fun u hu ↦ by
  by_cases hut : u ∈ t.vertices
  · refine (isBridgeSeq_congr fun j _ ↦ ?_).1 (h u hu)
    rw [h' _ (dropLast_mem_vertices hut) (by simpa using Nat.Odd.sub_odd hu odd_one)]
    split_ifs with hj
    · rw [h' _ (append_singleton_mem_vertices_iff.2 ⟨Nat.succ_pos j, hj⟩)
        (by simpa using hu.add_odd odd_one)]
    · rfl
  · rw [degreeAt_eq_zero_of_notMem hut]
    exact isBridgeSeq_one (by simp)

/-- The condition of bridge labellings on a tree: at the root, and on each subtree of the root. -/
private theorem isBridgeLocal_node (b : α) (ts : PlaneForest α) (ℓ : List ℕ → ℤ) :
    (node b ts).IsBridgeLocal ℓ ↔ IsBridgeSeq ts.length (fun j ↦ ℓ [j + 1] - ℓ []) ∧
      ∀ j (h : j < ts.length), ts[j].IsBridgeLocal fun u ↦ ℓ ((j + 1) :: u) := by
  constructor
  · intro h
    refine ⟨by simpa using h [], fun j hj u ↦ ?_⟩
    simpa [hj] using h ((j + 1) :: u)
  · rintro ⟨h₀, h⟩ (_ | ⟨_ | j, u⟩)
    · simpa using h₀
    · simpa using isBridgeSeq_zero _
    · by_cases hj : j < ts.length
      · simpa [hj] using h j hj u
      · simpa [hj] using isBridgeSeq_zero _

/-- The condition of mobile labellings on a tree: at the first child of the root, on each subtree of
this child, and on the tree that is left without this child and its descendants. -/
private theorem isMobileLocal_node_cons (a b : α) (ws bs : PlaneForest α) (ℓ : List ℕ → ℤ) :
    (node a (node b ws :: bs)).IsMobileLocal ℓ ↔
      IsBridgeSeq (ws.length + 1)
        (fun j ↦ (if j < ws.length then ℓ [1, j + 1] else ℓ []) - ℓ []) ∧
      (∀ j (h : j < ws.length), ws[j].IsMobileLocal fun u ↦ ℓ (1 :: (j + 1) :: u)) ∧
      (node a bs).IsMobileLocal fun u ↦ ℓ (u.modifyHead (· + 1)) := by
  constructor
  · intro h
    refine ⟨by simpa using h [1] (by simp), fun j hj u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hne : u ≠ [] := by rintro rfl; simp at hu
      have := h (1 :: (j + 1) :: u) (by simpa [Nat.odd_add] using hu)
      simpa [hj, List.dropLast_cons_of_ne_nil hne] using this
    · obtain _ | ⟨_ | j, u⟩ := u
      · simp at hu
      · simpa using isBridgeSeq_one (by simp)
      · have := h ((j + 2) :: u) (by simpa using hu)
        cases u <;> simpa using this
  · rintro ⟨h₀, h₁, h₂⟩ (_ | ⟨_ | _ | j, u⟩) hu
    · simp at hu
    · simpa using isBridgeSeq_one (by simp)
    · obtain _ | ⟨_ | j, u⟩ := u
      · simpa using h₀
      · simpa using isBridgeSeq_one (by simp)
      · by_cases hj : j < ws.length
        · have hu' : Odd u.length := by simpa [Nat.odd_add_one, parity_simps] using hu
          have hne : u ≠ [] := by rintro rfl; simp at hu'
          simpa [hj, List.dropLast_cons_of_ne_nil hne] using h₁ j hj u hu'
        · simpa [hj] using isBridgeSeq_one (by simp)
    · have := h₂ ((j + 1) :: u) (by simpa using hu)
      cases u <;> simpa using this

/-- The condition of bridge labellings on a Janson–Stefánsson tree: at the root, on the images of
the children of the first black vertex, and on the image of the tree that is left without this
vertex and its descendants. -/
private theorem isBridgeLocal_jsWhite_node_cons (a b : α) (ws bs : PlaneForest α)
    (ℓ : List ℕ → ℤ) : (node a (node b ws :: bs)).jsWhite.IsBridgeLocal ℓ ↔
      IsBridgeSeq (ws.length + 1) (fun j ↦ ℓ [j + 1] - ℓ []) ∧
      (∀ j (h : j < ws.length), ws[j].jsWhite.IsBridgeLocal fun u ↦ ℓ ((j + 1) :: u)) ∧
      (node a bs).jsWhite.IsBridgeLocal fun u ↦ ℓ ((ws.length + 1) :: u) := by
  rw [jsWhite_node_cons, label_node, children_node, isBridgeLocal_node]
  have hlen : (ws.map jsWhite ++ [(node a bs).jsWhite]).length = ws.length + 1 := by simp
  have hget (j : ℕ) (hj : j < ws.length) :
      (ws.map jsWhite ++ [(node a bs).jsWhite])[j]'(by omega) = ws[j].jsWhite := by
    rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  refine and_congr (by rw [hlen]) ⟨fun h ↦ ⟨fun j hj ↦ ?_, by simpa using h ws.length (by simp)⟩,
    fun h j hj ↦ ?_⟩
  · simpa only [hget j hj] using h j (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (hlen ▸ hj) with hlt | rfl
    · simpa only [hget j hlt] using h.1 j hlt
    · simpa using h.2

/-- Moving the labels along `jsCorner` exchanges the condition of mobile labellings of `t` and the
condition of bridge labellings of `t.jsWhite`. -/
private theorem isBridgeLocal_jsWhite_iff (t : PlaneTree α) (ℓ : List ℕ → ℤ) :
    t.jsWhite.IsBridgeLocal (fun v ↦ ℓ (jsCorner t v)) ↔ t.IsMobileLocal ℓ := by
  induction t using jsWhite_induction generalizing ℓ with
  | leaf a =>
    refine iff_of_true (fun u ↦ ?_) (fun u _ ↦ ?_)
    · rcases u with _ | ⟨_ | j, u⟩ <;> simpa [leaf_def] using isBridgeSeq_zero _
    · rcases u with _ | ⟨_ | j, u⟩ <;> simpa [leaf_def] using isBridgeSeq_one (by simp)
  | node_cons a b ws bs hws hbs =>
    rw [isBridgeLocal_jsWhite_node_cons, isMobileLocal_node_cons, ← hbs]
    refine and_congr (isBridgeSeq_congr fun j hj ↦ ?_) (and_congr (forall₂_congr fun j hj ↦ ?_) ?_)
    · rw [jsCorner_nil]
      split_ifs with hlt
      · rw [jsCorner_cons_of_lt _ _ _ _ _ hlt, jsCorner_nil]
      · obtain rfl : j = ws.length := by omega
        rw [jsCorner_cons_length, jsCorner_nil, List.modifyHead_nil]
    · simp only [jsCorner_cons_of_lt _ _ _ _ _ hj]
      exact hws _ (List.getElem_mem hj) fun u ↦ ℓ (1 :: (j + 1) :: u)
    · simp only [jsCorner_cons_length]

/-- Under the condition of bridge labellings, the last child of the root has the label of the
root. -/
private theorem IsBridgeLocal.apply_degreeAt_nil {t : PlaneTree α} {ℓ : List ℕ → ℤ}
    (h : t.IsBridgeLocal ℓ) (ht : 1 ≤ t.degreeAt []) : ℓ [t.degreeAt []] = ℓ [] :=
  ((isBridgeTuple_sub_iff ht (ℓ []) fun j ↦ ℓ [j]).1 ((isBridgeSeq_def _ _).1 (h []))).2.2

/-- Every label function on `t.jsWhite` with the condition of bridge labellings comes from a label
function on `t`: the vertices that take their labels from the same white vertex have the same
label. -/
private theorem exists_eq_apply_jsCorner (t : PlaneTree α) {ℓ' : List ℕ → ℤ}
    (h : t.jsWhite.IsBridgeLocal ℓ') :
    ∃ ℓ : List ℕ → ℤ, ∀ v ∈ t.jsWhite.vertices, ℓ' v = ℓ (jsCorner t v) := by
  induction t using jsWhite_induction generalizing ℓ' with
  | leaf a => exact ⟨fun _ ↦ ℓ' [], by simp⟩
  | node_cons a b ws bs hws hbs =>
    have hroot := h.apply_degreeAt_nil (by simp)
    obtain ⟨-, hchild, hlast⟩ := (isBridgeLocal_jsWhite_node_cons _ _ _ _ _).1 h
    have h₁ : ∀ j (hj : j < ws.length), ∃ ℓ : List ℕ → ℤ,
        ∀ v ∈ ws[j].jsWhite.vertices, ℓ' ((j + 1) :: v) = ℓ (jsCorner ws[j] v) := fun j hj ↦
      hws _ (List.getElem_mem hj) (hchild j hj)
    choose f hf using h₁
    obtain ⟨g, hg⟩ := hbs hlast
    have hnil : g [] = ℓ' [] := by
      have := hg [] (nil_mem_vertices _)
      rw [jsCorner_nil] at this
      rw [← this]
      simpa using hroot
    refine ⟨fun
      | [] => ℓ' []
      | 1 :: (j + 1) :: u => if hj : j < ws.length then f j hj u else 0
      | (j + 2) :: u => g ((j + 1) :: u)
      | _ => 0, ?_⟩
    rintro (_ | ⟨_ | j, v⟩) hv
    · rw [jsCorner_nil]
    · exact absurd hv (zero_cons_notMem_vertices _ _)
    · rw [jsWhite_node_cons, label_node, children_node] at hv
      obtain ⟨s, hs, hv⟩ := succ_cons_mem_vertices_node.1 hv
      rcases lt_trichotomy j ws.length with hj | rfl | hj
      · obtain rfl : ws[j].jsWhite = s := by simpa [List.getElem?_append_left, hj] using hs
        rw [jsCorner_cons_of_lt _ _ _ _ _ hj, hf j hj v hv]
        simp [hj]
      · obtain rfl : (node a bs).jsWhite = s := by simpa using hs
        rw [jsCorner_cons_length, hg v hv]
        rcases hc : jsCorner (node a bs) v with _ | ⟨_ | i, u⟩
        · simpa using hnil
        · exact absurd hc (jsCorner_ne_zero_cons _ _ _)
        · simp
      · rw [List.getElem?_eq_none (by simp; omega)] at hs
        simp at hs

/-! ### The correspondence of labellings -/

/-- The bridge labelling of `t.jsWhite` given by a mobile labelling of `t`. -/
private noncomputable def jsLabelling (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ}) :
    {ℓ : List ℕ → ℤ // t.jsWhite.IsBridgeLabelling ℓ} :=
  ⟨fun v ↦ if v ∈ t.jsWhite.vertices then ℓ.val (jsCorner t v) else 0, by
    obtain ⟨h₀, h, -⟩ := isMobileLabelling_iff_isMobileLocal.1 ℓ.property
    refine isBridgeLabelling_iff_isBridgeLocal.2 ⟨?_, ?_, fun v hv ↦ ite_eq_right hv⟩
    · rw [ite_eq_left (nil_mem_vertices _), jsCorner_nil, h₀]
    · exact ((isBridgeLocal_jsWhite_iff t _).2 h).congr fun v hv ↦ (ite_eq_left hv).symm⟩

private theorem jsLabelling_bijective (t : PlaneTree α) : Function.Bijective (jsLabelling t) := by
  refine ⟨fun ℓ₁ ℓ₂ h ↦ Subtype.ext (funext fun u ↦ ?_), fun ℓ' ↦ ?_⟩
  · by_cases hu : u ∈ t.vertices ∧ Even u.length
    · obtain ⟨v, hv, rfl⟩ := exists_jsCorner_eq_iff.2 hu
      simpa [jsLabelling, hv] using congrFun (congrArg Subtype.val h) v
    · rw [not_and_or, Nat.not_even_iff_odd] at hu
      have hzero {ℓ : List ℕ → ℤ} (h : t.IsMobileLabelling ℓ) : ℓ u = 0 :=
        hu.elim h.apply_eq_zero_of_notMem h.apply_eq_zero_of_odd
      rw [hzero ℓ₁.property, hzero ℓ₂.property]
  · obtain ⟨h₀, h, hoff⟩ := isBridgeLabelling_iff_isBridgeLocal.1 ℓ'.property
    obtain ⟨ℓ, hℓ⟩ := exists_eq_apply_jsCorner t h
    refine ⟨⟨fun u ↦ if u ∈ t.vertices ∧ Even u.length then ℓ u else 0,
      isMobileLabelling_iff_isMobileLocal.2 ⟨?_, ?_, fun u hu ↦ ?_⟩⟩,
      Subtype.ext (funext fun v ↦ ?_)⟩
    · simpa [jsCorner_nil, h₀, eq_comm] using hℓ [] (nil_mem_vertices _)
    · exact ((isBridgeLocal_jsWhite_iff t ℓ).1 (h.congr hℓ)).congr fun u hu he ↦
        (ite_eq_left ⟨hu, he⟩).symm
    · rw [← Nat.not_even_iff_odd, ← not_and_or] at hu
      exact ite_eq_right hu
    · by_cases hv : v ∈ t.jsWhite.vertices
      · simp [jsLabelling, hv, hℓ v hv, exists_jsCorner_eq_iff.1 ⟨v, hv, rfl⟩]
      · simp [jsLabelling, hv, hoff v hv]

/-- **The Janson–Stefánsson bijection carries mobile labellings to bridge labellings.** The labels
of the vertices of `t.jsWhite`, in depth-first order, are the labels read by the walk around `t` at
its even steps, and this determines the bijection
(`TauCeti.PlaneTree.mobileLabellingEquivBridgeLabelling_eq_iff`). In the construction, a white
vertex of `t` keeps its label, and a black vertex takes the label of its parent. -/
noncomputable def mobileLabellingEquivBridgeLabelling (t : PlaneTree α) :
    {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ} ≃
      {ℓ : List ℕ → ℤ // t.jsWhite.IsBridgeLabelling ℓ} :=
  Equiv.ofBijective _ t.jsLabelling_bijective

/-- The label of a vertex `v` of `t.jsWhite` is the label of `jsCorner t v`. -/
private theorem mobileLabellingEquivBridgeLabelling_apply_of_mem {t : PlaneTree α}
    (ℓ : {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ}) {v : List ℕ} (hv : v ∈ t.jsWhite.vertices) :
    (t.mobileLabellingEquivBridgeLabelling ℓ).val v = ℓ.val (jsCorner t v) := by
  rw [mobileLabellingEquivBridgeLabelling, Equiv.ofBijective_apply]
  simp [jsLabelling, hv]

/-- **The labels along the depth-first walk.** The labels of the `t.size` vertices of `t.jsWhite`,
in depth-first order, are the labels read by the walk around `t` at its even steps
`0, 2, …, 2 * (t.size - 1)`, at which it is at a white vertex. The last of these steps is the end of
the walk, at the root. -/
theorem map_vertices_mobileLabellingEquivBridgeLabelling (t : PlaneTree α)
    (ℓ : {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ}) :
    t.jsWhite.vertices.map (t.mobileLabellingEquivBridgeLabelling ℓ).val =
      (List.range t.size).map fun k ↦ t.contourLabel ℓ.val (2 * k) := by
  have h : t.jsWhite.vertices.map (t.mobileLabellingEquivBridgeLabelling ℓ).val =
      (t.jsWhite.vertices.map (jsCorner t)).map ℓ.val := by
    rw [List.map_map]
    exact List.map_congr_left fun v ↦ mobileLabellingEquivBridgeLabelling_apply_of_mem ℓ
  rw [h, map_jsCorner_vertices, List.map_map]
  simp only [contourLabel_def, Function.comp_def]

/-- A mobile labelling `ℓ` of `t` corresponds to the bridge labelling `ℓ'` of `t.jsWhite` iff the
labels `ℓ'` of the vertices of `t.jsWhite`, in depth-first order, are the labels `ℓ` read by the
walk around `t` at its even steps. -/
theorem mobileLabellingEquivBridgeLabelling_eq_iff {t : PlaneTree α}
    {ℓ : {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ}}
    {ℓ' : {ℓ : List ℕ → ℤ // t.jsWhite.IsBridgeLabelling ℓ}} :
    t.mobileLabellingEquivBridgeLabelling ℓ = ℓ' ↔
      t.jsWhite.vertices.map ℓ'.val =
        (List.range t.size).map fun k ↦ t.contourLabel ℓ.val (2 * k) := by
  rw [← map_vertices_mobileLabellingEquivBridgeLabelling, List.map_inj_left]
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ Subtype.ext (funext fun v ↦ ?_)⟩
  by_cases hv : v ∈ t.jsWhite.vertices
  · exact (h v hv).symm
  · rw [(t.mobileLabellingEquivBridgeLabelling ℓ).property.apply_eq_zero_of_notMem hv,
      ℓ'.property.apply_eq_zero_of_notMem hv]

/-- The number of mobile labellings of a plane tree is the product of `(2 * d + 1).choose d` over
the numbers `d` of children of its black vertices. In terms of the number `k = d + 1` of neighbours
of a black vertex, the factor is `(2 * k - 1).choose (k - 1)`. -/
theorem natCard_mobileLabelling (t : PlaneTree α) :
    Nat.card {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ} =
      ((t.vertices.filter fun u ↦ Odd u.length).map fun u ↦
        (2 * t.degreeAt u + 1).choose (t.degreeAt u)).prod := by
  have h (u : List ℕ) : ((fun k ↦ (2 * k - 1).choose (k - 1)) ∘
      fun u : List ℕ ↦ if Even u.length then 0 else t.degreeAt u + 1) u =
        if Odd u.length then (2 * t.degreeAt u + 1).choose (t.degreeAt u) else 1 := by
    by_cases hu : Even u.length
    · simp [hu]
    · simp [hu, Nat.not_even_iff_odd.1 hu, Nat.mul_add]
  rw [Nat.card_congr t.mobileLabellingEquivBridgeLabelling, natCard_bridgeLabelling,
    (t.degrees_jsWhite_perm.map _).prod_eq, List.map_map, List.map_congr_left fun u _ ↦ h u,
    List.prod_map_ite]
  simp

/-- A plane tree has finitely many mobile labellings. -/
instance finite_mobileLabelling (t : PlaneTree α) :
    Finite {ℓ : List ℕ → ℤ // t.IsMobileLabelling ℓ} :=
  Finite.of_equiv _ t.mobileLabellingEquivBridgeLabelling.symm

end PlaneTree

/-! ### Labelled mobiles -/

/-- Labelled mobiles with `n` edges: unlabelled plane trees with `n + 1` vertices together with a
mobile labelling. -/
@[expose] def LabelledMobile (n : ℕ) : Type :=
  {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsMobileLabelling p.2}

theorem labelledMobile_def (n : ℕ) : LabelledMobile n =
    {p : PlaneTree Unit × (List ℕ → ℤ) // p.1.size = n + 1 ∧ p.1.IsMobileLabelling p.2} :=
  (rfl)

open PlaneTree in
/-- **Labelled mobiles are bridge-labelled trees**: the Janson–Stefánsson bijection of plane trees,
together with the correspondence of labellings
`TauCeti.PlaneTree.mobileLabellingEquivBridgeLabelling`, is a bijection from the labelled mobiles
with `n` edges to the bridge-labelled trees with `n` edges. -/
noncomputable def labelledMobileEquivBridgeLabelledTree (n : ℕ) :
    LabelledMobile n ≃ BridgeLabelledTree n :=
  Equiv.ofBijective
    (fun x ↦ ⟨(x.val.1.jsWhite,
      (x.val.1.mobileLabellingEquivBridgeLabelling ⟨x.val.2, x.property.2⟩).val),
      by simpa using x.property.1, Subtype.property _⟩) <| by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, ℓ⟩, ht, hℓ⟩ ⟨⟨t', ℓ'⟩, ht', hℓ'⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
      obtain rfl := jsWhite_injective h₁
      have := t.mobileLabellingEquivBridgeLabelling.injective (Subtype.ext h₂)
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val this))
    · rintro ⟨⟨s, ℓ⟩, hs, hℓ⟩
      obtain ⟨t, rfl⟩ := jsWhite_surjective s
      refine ⟨⟨(t, (t.mobileLabellingEquivBridgeLabelling.symm ⟨ℓ, hℓ⟩).val),
        by simpa using hs, Subtype.property _⟩, Subtype.ext (Prod.ext rfl ?_)⟩
      simp

/-- The tree of the bridge-labelled tree of a labelled mobile is the Janson–Stefánsson tree. -/
@[simp] theorem labelledMobileEquivBridgeLabelledTree_apply_coe_fst {n : ℕ} (x : LabelledMobile n) :
    (labelledMobileEquivBridgeLabelledTree n x).val.1 = x.val.1.jsWhite :=
  (rfl)

/-- The labels of the bridge-labelled tree of a labelled mobile are given by the correspondence of
labellings for its tree. -/
@[simp] theorem labelledMobileEquivBridgeLabelledTree_apply_coe_snd {n : ℕ} (x : LabelledMobile n) :
    (labelledMobileEquivBridgeLabelledTree n x).val.2 =
      (x.val.1.mobileLabellingEquivBridgeLabelling ⟨x.val.2, x.property.2⟩).val :=
  (rfl)

end TauCeti
