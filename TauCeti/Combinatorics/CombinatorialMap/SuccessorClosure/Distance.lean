/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.Walk.Variation
import TauCeti.GroupTheory.Perm.Cycle.Invariant
import TauCeti.GroupTheory.Perm.Cycle.SameCycle

/-!
# Lower bounds for distances in the closure of labelled corners

Let `T` be a combinatorial map with an integer label `ℓ d` on every dart `d` and a set `A` of active
corners on finite faces, and suppose that the unit-drop condition holds. Suppose also that the
closure rotation is bijective, so that the closed map `TauCeti.CombinatorialMap.closureMap` exists.
On finitely many darts all faces are finite, and the closure rotation is bijective whenever the
rotation of `T` preserves `A` (`TauCeti.CombinatorialMap.bijective_closureRotation`). The closed map
joins every active corner to its successor, whose label is smaller by `1`, or to an extra vertex
when there is no successor. This file reads lower bounds for the distances in the closed map from
the labels. The map `T` can have any genus and any number of faces, unless it is said that its graph
is a forest or a tree.

The departing end `(d, true)` of the arc of an active corner `d` gets the label `ℓ d`, and its
arriving end `(d, false)` the label `ℓ d - 1` (`TauCeti.CombinatorialMap.closureLabel`). If
`ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active, then these labels are constant around the
vertices of the closed map, and the extra vertex of a face gets the least label of the active
corners of this face, minus `1`. Labels change by `1` along every arc, so the closed map is
bipartite, and two vertices are at distance at least the difference of their labels.

The second bound is stronger. Suppose also that the rotation preserves the active corners and their
labels. The vertices of `T` may have infinite degree: since the closure rotation is bijective, the
inverse of the rotation of `T` also preserves the active corners
(`TauCeti.CombinatorialMap.σ_mem_iff_of_surjective_closureRotation`). The way along the face from an
active corner `d` to its successor meets no active corner with a label smaller than that of the
successor. Following these ways instead of the arcs replaces a walk in the closed map by a walk in
`T`. The labels of the active corners at the vertices of this walk in `T` are at least the smallest
label on the given walk; nothing is said about the labels of inactive corners. When the graph of `T`
is a forest, a walk between two vertices visits every vertex of the path between them. So the
distance in the closed map between the vertices of the active corners `e` and `f` of one component
is at least `ℓ e + ℓ f - 2 b`, where `b` is the least label of an active corner on the path of the
forest between the two vertices. This is the *cactus bound*. For labelled trees, with all corners
active, the closed map is the quadrangulation of the Cori–Vauquelin–Schaeffer bijection.

Distances are the extended distances `TauCeti.CombinatorialMap.rootDist`, which are infinite between
different components, so that no connectedness of the closed map is needed.

## Main definitions

* `TauCeti.CombinatorialMap.closureLabel`: the labels of the darts of the closed map.

## Main statements

* `TauCeti.CombinatorialMap.IsUnitDrop.closureLabel_eq_of_vertexOf_eq`: the labels are constant
  around the vertices of the closed map.
* `TauCeti.CombinatorialMap.closureLabel_closureMap_σ`: the case where all corners are active and
  the labels of `T` are constant around its vertices and change by at most `1` along its edges, as
  an invariance under the rotation of the closed map.
* `TauCeti.CombinatorialMap.IsUnitDrop.isBipartite_closureMap`: the closed map is bipartite.
* `TauCeti.CombinatorialMap.IsUnitDrop.natAbs_closureLabel_sub_le_rootDist_closureMap`: distances
  are at least the differences of labels.
* `TauCeti.CombinatorialMap.IsUnitDrop.exists_walk_forall_closureLabel_add_sub_le_length`: a walk
  in the closed map gives a walk in `T` between the corresponding vertices, and the labels of the
  active corners at the vertices of the walk in `T` bound the length of the given walk from below.
* `TauCeti.CombinatorialMap.IsUnitDrop.toNat_closureLabel_add_sub_le_rootDist_closureMap`,
  `TauCeti.CombinatorialMap.IsLabelledTreeMap.toNat_label_add_sub_le_rootDist_closureMap`: the
  cactus bound for forests, and its case of labelled trees with all corners active.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, (17) and Proposition 5.9 (ii); pp. 35–36 of arXiv:1101.4856v2.
-/

open Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}

/-! ### The labels of the darts of the closure -/

/-- The label of a dart of the closure: the departing end `(d, true)` has the label `ℓ d` of its
corner, and the arriving end `(d, false)` has the label `ℓ d - 1`. -/
def closureLabel (ℓ : D → ℤ) (p : A × Bool) : ℤ := if p.2 then ℓ p.1 else ℓ p.1 - 1

/-- The label of a dart `p` of the closure is the label of its corner `p.1` if `p` is a departing
end, and this label minus `1` if `p` is an arriving end. -/
theorem closureLabel_def (ℓ : D → ℤ) (p : A × Bool) :
    closureLabel ℓ p = if p.2 then ℓ p.1 else ℓ p.1 - 1 := (rfl)

/-- The departing end `(d, true)` has the label of the corner `d`. -/
@[simp]
theorem closureLabel_true (ℓ : D → ℤ) (d : A) : closureLabel ℓ (d, true) = ℓ d := by
  simp [closureLabel]

/-- The arriving end `(d, false)` has the label of the corner `d` minus `1`. -/
@[simp]
theorem closureLabel_false (ℓ : D → ℤ) (d : A) : closureLabel ℓ (d, false) = ℓ d - 1 := by
  simp [closureLabel]

/-- The label of a dart of the closure is at most the label of the corner of its arc. -/
theorem closureLabel_le (ℓ : D → ℤ) (p : A × Bool) : closureLabel ℓ p ≤ ℓ p.1 := by
  obtain ⟨d, _ | _⟩ := p <;> simp

/-- A dart of the closure that sits at the corner `j` has the label of `j`. -/
theorem closureLabel_eq_of_closureCorner_eq_some {p : A × Bool} {j : D}
    (hp : T.closureCorner ℓ A p = some j) : closureLabel ℓ p = ℓ j := by
  obtain ⟨d, _ | _⟩ := p
  · rw [closureCorner_false] at hp
    rw [closureLabel_false, label_eq_of_closureSucc_eq_some hp]
  · rw [closureCorner_true, Option.some.injEq] at hp
    rw [closureLabel_true, hp]

/-- The labels of the two ends of an arc differ by `1`. -/
theorem abs_closureLabel_closureMap_α_sub (h : Bijective (T.closureRotation ℓ A)) (p : A × Bool) :
    |closureLabel ℓ ((T.closureMap ℓ A h).α p) - closureLabel ℓ p| = 1 := by
  obtain ⟨d, _ | _⟩ := p <;> simp

/-- Suppose that the unit-drop condition holds, that the faces of the active corners are finite and
that `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Then the rotation of the closure preserves
the labels of its darts. -/
theorem IsUnitDrop.closureLabel_closureRotation (hT : T.IsUnitDrop ℓ A)
    (hφ : A ⊆ periodicPts T.facePerm)
    (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d) (p : A × Bool) :
    closureLabel ℓ (T.closureRotation ℓ A p) = closureLabel ℓ p := by
  obtain ⟨d, _ | _⟩ := p
  · cases hj : T.closureSucc ℓ A d with
    | some j =>
      rw [closureLabel_eq_of_closureCorner_eq_some
          ((T.closureCorner_closureRotation_false ℓ A d).trans hj),
        closureLabel_false, label_eq_of_closureSucc_eq_some hj]
    | none =>
      -- Both corners have the least label of the active corners of their face.
      obtain ⟨d', hd', hnone, hf⟩ := exists_closureRotation_false_eq_of_closureSucc_eq_none T ℓ A hj
      rw [hT.closureSucc_eq_none_iff_forall_le d.property (hφ d.property)] at hj
      rw [hT.closureSucc_eq_none_iff_forall_le d'.property (hφ d'.property)] at hnone
      rw [hd', closureLabel_false, closureLabel_false,
        (hj d' d'.property hf).antisymm (hnone d d.property hf.symm)]
  · by_cases hσ : T.σ d ∈ A
    · rw [closureLabel_eq_of_closureCorner_eq_some
          (T.closureCorner_closureRotation_true_of_mem ℓ A hσ), closureLabel_true]
      exact hℓ d d.property hσ
    · rw [closureRotation_true_of_notMem T ℓ A hσ]

/-- On finitely many darts, if all corners are active and the labels are constant around the
vertices of `T` and change by at most `1` along its edges, then the labels of the closed map are
constant around its vertices. -/
theorem closureLabel_closureMap_σ [Finite D] (h : Bijective (T.closureRotation ℓ univ))
    (hσ : ∀ d, ℓ (T.σ d) = ℓ d) (hα : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1) (p) :
    closureLabel ℓ ((T.closureMap ℓ univ h).σ p) = closureLabel ℓ p := by
  rw [closureMap_σ_apply]
  exact (isUnitDrop_univ_of_abs_sub_le_one hσ hα).closureLabel_closureRotation
    (fun x _ ↦ T.facePerm.injective.mem_periodicPts x) (fun d _ _ ↦ hσ d) p

/-! ### Labels and distances in the closed map -/

section ClosureMap

variable (hT : T.IsUnitDrop ℓ A) (hφ : A ⊆ periodicPts T.facePerm)
  (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d)
  (h : Bijective (T.closureRotation ℓ A))
include hT hφ hℓ

/-- Suppose that the unit-drop condition holds, that the faces of the active corners are finite and
that `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Then darts of the closed map at the same
vertex have the same label. -/
theorem IsUnitDrop.closureLabel_eq_of_vertexOf_eq {p p' : A × Bool}
    (hp : (T.closureMap ℓ A h).vertexOf p = (T.closureMap ℓ A h).vertexOf p') :
    closureLabel ℓ p = closureLabel ℓ p' :=
  ((vertexOf_eq_vertexOf_iff _).1 hp).apply_eq_of_apply_eq fun p ↦ by
    rw [closureMap_σ_apply, hT.closureLabel_closureRotation hφ hℓ]

/-- **The closed map is bipartite**, if the unit-drop condition holds, the faces of the active
corners are finite and `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active: the parity of the label is
a proper colouring. -/
theorem IsUnitDrop.isBipartite_closureMap : (T.closureMap ℓ A h).IsBipartite := by
  refine (isBipartite_iff_exists_dart_coloring _).2
    ⟨fun p ↦ decide (Even (closureLabel ℓ p)), fun p ↦ ?_, fun p ↦ ?_⟩
  · simp only [closureMap_σ_apply, hT.closureLabel_closureRotation hφ hℓ]
  · have hp := abs_closureLabel_closureMap_α_sub h p
    simp only [ne_eq, decide_eq_decide]
    grind

/-- Under the unit-drop condition, if the faces of the active corners are finite and
`ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active, then a walk in the closed map is at least as long
as the difference of the labels of its ends. -/
private theorem IsUnitDrop.abs_closureLabel_sub_le_length {p p' : A × Bool}
    (w : (T.closureMap ℓ A h).graph.Walk ((T.closureMap ℓ A h).vertexOf p)
      ((T.closureMap ℓ A h).vertexOf p')) :
    |closureLabel ℓ p - closureLabel ℓ p'| ≤ w.length := by
  obtain ⟨c, hc⟩ := (T.closureMap ℓ A h).comp_σ_eq_self_iff (a := closureLabel ℓ) |>.1 <|
    funext fun p ↦ by simp [hT.closureLabel_closureRotation hφ hℓ]
  have hc (p) : closureLabel ℓ p = c ((T.closureMap ℓ A h).vertexOf p) := (congrFun hc p).symm
  rw [hc, hc]
  refine (w.abs_sub_le_length_nsmul (c := 1) fun x y hxy ↦ ?_).trans_eq (by simp)
  obtain ⟨-, q, rfl, rfl⟩ := (T.closureMap ℓ A h).graph_adj_iff_exists_dart.1 hxy
  rw [← hc, ← hc, abs_sub_comm, abs_closureLabel_closureMap_α_sub]

/-- **The label-difference bound.** Suppose that the unit-drop condition holds, that the faces of
the active corners are finite and that `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Then the
distance in the closed map between the vertices of two darts is at least the difference of their
labels. -/
theorem IsUnitDrop.natAbs_closureLabel_sub_le_rootDist_closureMap (p p' : A × Bool) :
    ((closureLabel ℓ p - closureLabel ℓ p').natAbs : ℕ∞) ≤
      (T.closureMap ℓ A h).rootDist p p' := by
  rw [rootDist_def, SimpleGraph.le_edist_iff_forall_walk]
  intro w
  have := hT.abs_closureLabel_sub_le_length hφ hℓ h w
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

end ClosureMap

/-! ### Walks along the arcs -/

/-- Two vertices of `T` are *linked at level `m`* when some walk joins them along which the active
corners have labels at least `m`. -/
private def LabelLinked (T : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D) (m : ℤ)
    (x y : T.Vertex) : Prop :=
  ∃ p : T.graph.Walk x y, ∀ a ∈ A, T.vertexOf a ∈ p.support → m ≤ ℓ a

private theorem LabelLinked.mono {m m' : ℤ} {x y : T.Vertex} (h : LabelLinked T ℓ A m x y)
    (hm : m' ≤ m) : LabelLinked T ℓ A m' x y :=
  let ⟨p, hp⟩ := h
  ⟨p, fun a ha hap ↦ hm.trans (hp a ha hap)⟩

private theorem LabelLinked.symm {m : ℤ} {x y : T.Vertex} (h : LabelLinked T ℓ A m x y) :
    LabelLinked T ℓ A m y x :=
  let ⟨p, hp⟩ := h
  ⟨p.reverse, fun a ha hap ↦ hp a ha (by simpa using hap)⟩

private theorem LabelLinked.trans {m : ℤ} {x y z : T.Vertex} (h : LabelLinked T ℓ A m x y)
    (h' : LabelLinked T ℓ A m y z) : LabelLinked T ℓ A m x z := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun a ha hap ↦ ?_⟩
  exact ((SimpleGraph.Walk.mem_support_append_iff p q).1 hap).elim (hp a ha) (hq a ha)

/-! ### The cactus bound -/

section Cactus

variable (hT : T.IsUnitDrop ℓ A) (hφ : A ⊆ periodicPts T.facePerm) (hA : ∀ d ∈ A, T.σ d ∈ A)
  (hσ : ∀ d ∈ A, ℓ (T.σ d) = ℓ d) (hA' : ∀ d, T.σ d ∈ A ↔ d ∈ A)

include hA hσ in
/-- If the rotation preserves the active corners and their labels, then active corners at the same
vertex have the same label. -/
private theorem label_eq_of_vertexOf_eq :
    ∀ d ∈ A, ∀ d' ∈ A, T.vertexOf d = T.vertexOf d' → ℓ d = ℓ d' :=
  fun _ hd _ hd' hdd' ↦ (T.vertexOf_eq_vertexOf_iff.1 hdd').apply_eq_of_mapsTo hA hσ hd hd'

include hA hσ in
/-- The vertex of an active corner `d` is linked to itself at level `ℓ d`. -/
private theorem labelLinked_self {d : D} (hd : d ∈ A) :
    LabelLinked T ℓ A (ℓ d) (T.vertexOf d) (T.vertexOf d) :=
  ⟨.nil, fun a ha hda ↦
    (label_eq_of_vertexOf_eq hA hσ d hd a ha (by simpa [eq_comm] using hda)).le⟩

include hσ hA' in
/-- Suppose that a corner `d` is active exactly when `σ d` is active. If the active corners among
`d, φ d, …, φⁿ d` have labels at least `m`, then the vertices of `d` and of `φⁿ d` are linked at
level `m`. -/
private theorem labelLinked_iterate_facePerm {d : D} {n : ℕ} {m : ℤ}
    (hm : ∀ i ≤ n, T.facePerm^[i] d ∈ A → m ≤ ℓ (T.facePerm^[i] d)) :
    LabelLinked T ℓ A m (T.vertexOf d) (T.vertexOf (T.facePerm^[n] d)) := by
  obtain ⟨p, hp⟩ := T.exists_walk_iterate_facePerm d n
  refine ⟨p, fun a ha hap ↦ ?_⟩
  obtain ⟨i, hi, hia⟩ := hp _ hap
  have hiA : T.facePerm^[i] d ∈ A := ((T.vertexOf_eq_vertexOf_iff.1 hia).apply_eq_of_apply_eq
    (f := (· ∈ A)) fun z ↦ propext (hA' z)).mpr ha
  exact (hm i hi hiA).trans_eq (label_eq_of_vertexOf_eq (fun d ↦ (hA' d).2) hσ _ hiA a ha hia)

include hT hσ hA' in
/-- The vertices of an active corner and of its successor `j` are linked at level `ℓ j`, since the
way along the face between them meets no active corner of label smaller than `ℓ j`. -/
private theorem labelLinked_of_closureSucc_eq_some {d j : D} (hd : d ∈ A)
    (hj : T.closureSucc ℓ A d = some j) :
    LabelLinked T ℓ A (ℓ j) (T.vertexOf d) (T.vertexOf j) := by
  have hℓj := label_eq_of_closureSucc_eq_some hj
  rw [hT.closureSucc_eq_nextVisit_lt hd, nextVisit_eq_some_iff] at hj
  obtain ⟨n, -, rfl, -, hfirst⟩ := hj
  refine labelLinked_iterate_facePerm hσ hA' fun i hi hiA ↦ ?_
  obtain rfl | hi0 := i.eq_zero_or_pos
  · rw [iterate_zero_apply]
    omega
  obtain rfl | hin := hi.eq_or_lt
  · exact le_rfl
  · have : ¬ ℓ (T.facePerm^[i] d) < ℓ d := fun hlt ↦ hfirst i hi0 hin ⟨hiA, hlt⟩
    omega

include hT hσ hA' in
/-- If a dart `p` of the closure sits at the corner `j`, then the vertices of the corners `p.1` and
`j` are linked at the level of the label of `p`. -/
private theorem labelLinked_of_closureCorner_eq_some {p : A × Bool} {j : D}
    (hj : T.closureCorner ℓ A p = some j) :
    LabelLinked T ℓ A (closureLabel ℓ p) (T.vertexOf (p.1 : D)) (T.vertexOf j) := by
  rw [closureLabel_eq_of_closureCorner_eq_some hj]
  obtain ⟨d, _ | _⟩ := p
  · exact labelLinked_of_closureSucc_eq_some hT hσ hA' d.property (by simpa using hj)
  · obtain rfl : (d : D) = j := by simpa using hj
    exact labelLinked_self (fun d ↦ (hA' d).2) hσ d.property

include hT hφ hσ hA' in
/-- The vertices of the corners of a dart `p` of the closure and of its image under the rotation are
linked at the level of the label of `p`. -/
private theorem labelLinked_closureRotation (p : A × Bool) :
    LabelLinked T ℓ A (closureLabel ℓ p) (T.vertexOf (p.1 : D))
      (T.vertexOf ((T.closureRotation ℓ A p).1 : D)) := by
  have hrot := hT.closureLabel_closureRotation hφ (fun d hd _ ↦ hσ d hd) p
  obtain ⟨d, _ | _⟩ := p
  · cases hj : T.closureSucc ℓ A d with
    | some j =>
      have h₁ := labelLinked_of_closureCorner_eq_some hT hσ hA' (p := (d, false)) (j := j)
        (by simpa using hj)
      have h₂ := labelLinked_of_closureCorner_eq_some hT hσ hA'
        ((T.closureCorner_closureRotation_false ℓ A d).trans hj)
      exact h₁.trans (hrot ▸ h₂).symm
    | none =>
      obtain ⟨d', hd', -, hf⟩ := exists_closureRotation_false_eq_of_closureSucc_eq_none T ℓ A hj
      rw [hd']
      obtain ⟨n, -, hn⟩ := (T.faceOf_eq_faceOf_iff_exists_iterate (hφ d.property)).1 hf
      rw [← hn]
      rw [hT.closureSucc_eq_none_iff_forall_le d.property (hφ d.property)] at hj
      refine labelLinked_iterate_facePerm hσ hA' fun i _ hi ↦ ?_
      have := hj _ hi (T.faceOf_iterate_facePerm i d)
      rw [closureLabel_false]
      omega
  · have h₂ := labelLinked_of_closureCorner_eq_some hT hσ hA'
      (T.closureCorner_closureRotation_true_of_mem ℓ A ((hA' d).2 d.property))
    rw [vertexOf_σ, hrot] at h₂
    exact h₂.symm

include hT hφ hσ hA' in
/-- The vertices of the corners of two darts at the same vertex of the closed map are linked at the
level of their common label. -/
private theorem labelLinked_of_vertexOf_eq (h : Bijective (T.closureRotation ℓ A))
    {p p' : A × Bool} (hp : (T.closureMap ℓ A h).vertexOf p = (T.closureMap ℓ A h).vertexOf p') :
    LabelLinked T ℓ A (closureLabel ℓ p) (T.vertexOf (p.1 : D)) (T.vertexOf (p'.1 : D)) := by
  have key (p : A × Bool) (n : ℕ) : LabelLinked T ℓ A (closureLabel ℓ p) (T.vertexOf (p.1 : D))
      (T.vertexOf (((T.closureMap ℓ A h).σ^[n] p).1 : D)) := by
    induction n with
    | zero =>
      exact (labelLinked_self (fun d ↦ (hA' d).2) hσ p.1.property).mono (closureLabel_le ℓ p)
    | succ n ih =>
      rw [iterate_succ_apply', closureMap_σ_apply]
      refine ih.trans ((labelLinked_closureRotation hT hφ hσ hA' _).mono (le_of_eq ?_))
      exact hT.closureLabel_eq_of_vertexOf_eq hφ (fun d hd _ ↦ hσ d hd) h
        ((vertexOf_eq_vertexOf_iff _).2 ⟨n, by simp [Equiv.Perm.iterate_eq_pow]⟩)
  obtain ⟨n, rfl⟩ | ⟨n, rfl⟩ := (Equiv.Perm.sameCycle_iff_exists_iterate_or_exists_iterate _).1
    ((vertexOf_eq_vertexOf_iff _).1 hp)
  · exact key p n
  · rw [hT.closureLabel_eq_of_vertexOf_eq hφ (fun d hd _ ↦ hσ d hd) h hp]
    exact (key p' n).symm

include hT hφ hσ hA' in
/-- If the labels on a walk in the closed map are at least `m`, then the corners of the darts at its
ends have vertices linked at level `m`. -/
private theorem labelLinked_of_walk (h : Bijective (T.closureRotation ℓ A)) {m : ℤ}
    {x y : (T.closureMap ℓ A h).Vertex} (w : (T.closureMap ℓ A h).graph.Walk x y)
    (hm : ∀ q, (T.closureMap ℓ A h).vertexOf q ∈ w.support → m ≤ closureLabel ℓ q)
    {p p' : A × Bool} (hp : (T.closureMap ℓ A h).vertexOf p = x)
    (hp' : (T.closureMap ℓ A h).vertexOf p' = y) :
    LabelLinked T ℓ A m (T.vertexOf (p.1 : D)) (T.vertexOf (p'.1 : D)) := by
  induction w generalizing p with
  | nil =>
    exact (labelLinked_of_vertexOf_eq hT hφ hσ hA' h (hp.trans hp'.symm)).mono (hm p (by simp [hp]))
  | cons hxy w ih =>
    obtain ⟨-, q, rfl, hq⟩ := (T.closureMap ℓ A h).graph_adj_iff_exists_dart.1 hxy
    have h₁ := (labelLinked_of_vertexOf_eq hT hφ hσ hA' h hp).mono (hm p (by simp [hp]))
    have h₂ := ih (fun r hr ↦ hm r (by simp [hr])) hq hp'
    rw [closureMap_α_apply] at h₂
    exact h₁.trans h₂

include hT hφ hA hσ in
/-- **From walks in the closed map to walks in the map.** Suppose that the unit-drop condition
holds, that the faces of the active corners are finite and that the rotation preserves the active
corners and their labels. Let `w` be a walk in the closed map between the vertices of two darts `p`
and `p'`. Then there is a walk in `T` between the vertices of the corners `p.1` and `p'.1` such that
every active corner `a` at a vertex of this walk satisfies
`closureLabel ℓ p + closureLabel ℓ p' - 2 * ℓ a ≤ w.length`. -/
theorem IsUnitDrop.exists_walk_forall_closureLabel_add_sub_le_length
    (h : Bijective (T.closureRotation ℓ A)) {p p' : A × Bool}
    (w : (T.closureMap ℓ A h).graph.Walk ((T.closureMap ℓ A h).vertexOf p)
      ((T.closureMap ℓ A h).vertexOf p')) :
    ∃ q : T.graph.Walk (T.vertexOf (p.1 : D)) (T.vertexOf (p'.1 : D)),
      ∀ a ∈ A, T.vertexOf a ∈ q.support →
        closureLabel ℓ p + closureLabel ℓ p' - 2 * ℓ a ≤ w.length := by
  have hℓ (d) (hd : d ∈ A) (_ : T.σ d ∈ A) : ℓ (T.σ d) = ℓ d := hσ d hd
  have hA' (d : D) := T.σ_mem_iff_of_surjective_closureRotation ℓ A hA h.surjective (d := d)
  -- a vertex of least label on the walk `w`, and a dart `r` at this vertex
  obtain ⟨x, hx, hmin⟩ := exists_min_image {x | x ∈ w.support} (fun x ↦ closureLabel ℓ x.out)
    w.support.finite_toSet ⟨_, w.start_mem_support⟩
  obtain ⟨r, rfl⟩ := (T.closureMap ℓ A h).vertexOf_surjective x
  have hout (q) : closureLabel ℓ ((T.closureMap ℓ A h).vertexOf q).out = closureLabel ℓ q :=
    hT.closureLabel_eq_of_vertexOf_eq hφ hℓ h (vertexOf_out _ _)
  simp only [hout] at hmin
  obtain ⟨q, hq⟩ := labelLinked_of_walk hT hφ hσ hA' h w
    (fun q hq ↦ (hmin _ hq).trans_eq (hout q)) rfl rfl
  refine ⟨q, fun a ha haq ↦ ?_⟩
  obtain ⟨w₁, w₂, rfl⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.1 hx
  have h₁ := (abs_le.1 (hT.abs_closureLabel_sub_le_length hφ hℓ h w₁)).2
  have h₂ := (abs_le.1 (hT.abs_closureLabel_sub_le_length hφ hℓ h w₂)).1
  have h₃ := hq a ha haq
  rw [SimpleGraph.Walk.length_append]
  push_cast
  omega

include hT hφ hA hσ in
/-- **The cactus bound.** Suppose that the graph of `T` is a forest, that the unit-drop condition
holds, that the faces of the active corners are finite and that the rotation preserves the active
corners and their labels. Let `p` and `p'` be darts of the closed map, and let `a` be an active
corner whose vertex is in the component of the vertex of the corner `p.1` and lies between the
vertices of the corners `p.1` and `p'.1`: the distances in `T` from it to these two vertices add up
to the distance between them. Then the distance in the closed map between the vertices of `p` and
`p'` is at least `closureLabel ℓ p + closureLabel ℓ p' - 2 * ℓ a`. The bound is best when `ℓ a` is
the least label of an active corner on the path between the two vertices. -/
theorem IsUnitDrop.toNat_closureLabel_add_sub_le_rootDist_closureMap (hG : T.graph.IsAcyclic)
    (h : Bijective (T.closureRotation ℓ A)) {p p' : A × Bool} {a : D} (ha : a ∈ A)
    (hpa : T.graph.Reachable (T.vertexOf (p.1 : D)) (T.vertexOf a))
    (hpap' : T.graph.dist (T.vertexOf (p.1 : D)) (T.vertexOf a) +
      T.graph.dist (T.vertexOf a) (T.vertexOf (p'.1 : D)) =
        T.graph.dist (T.vertexOf (p.1 : D)) (T.vertexOf (p'.1 : D))) :
    ((closureLabel ℓ p + closureLabel ℓ p' - 2 * ℓ a).toNat : ℕ∞) ≤
      (T.closureMap ℓ A h).rootDist p p' := by
  rw [rootDist_def, SimpleGraph.le_edist_iff_forall_walk]
  intro w
  obtain ⟨q, hq⟩ := hT.exists_walk_forall_closureLabel_add_sub_le_length hφ hA hσ h w
  have haq := hq a ha (hG.mem_support_of_dist_add_dist_eq hpap' hpa q)
  exact_mod_cast Int.toNat_le.2 haq

end Cactus

/-- **The cactus bound for labelled trees.** Close a labelled tree along all its corners. Let `a` be
a corner whose vertex is on the path of the tree between the vertices of the corners `e` and `f`.
Then the distance in the closed map between the vertices of `e` and `f` is at least
`ℓ e + ℓ f - 2 * ℓ a`. The bound is best when `ℓ a` is the least label on the path. -/
theorem IsLabelledTreeMap.toNat_label_add_sub_le_rootDist_closureMap [Finite D] {r : D}
    (hT : T.IsLabelledTreeMap ℓ r) (h : Bijective (T.closureRotation ℓ univ)) {e f a : D}
    (ha : T.graph.dist (T.vertexOf e) (T.vertexOf a) + T.graph.dist (T.vertexOf a) (T.vertexOf f) =
      T.graph.dist (T.vertexOf e) (T.vertexOf f)) :
    ((ℓ e + ℓ f - 2 * ℓ a).toNat : ℕ∞) ≤
      (T.closureMap ℓ univ h).rootDist (⟨e, mem_univ e⟩, true) (⟨f, mem_univ f⟩, true) := by
  have hdrop := isUnitDrop_univ_of_abs_sub_le_one hT.apply_σ hT.abs_apply_α_sub_le_one
  have hG := hT.isTree.isTree_graph
  simpa using hdrop.toNat_closureLabel_add_sub_le_rootDist_closureMap
    (fun d _ ↦ T.facePerm.injective.mem_periodicPts d) (fun _ _ ↦ mem_univ _)
    (fun d _ ↦ hT.apply_σ d) hG.isAcyclic h (p := (⟨e, mem_univ e⟩, true))
    (p' := (⟨f, mem_univ f⟩, true)) (mem_univ a) (hG.connected _ _) ha

end CombinatorialMap

end TauCeti
