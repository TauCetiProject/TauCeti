/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Mobile
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Distance
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Vertex

/-!
# Chains of successors and upper bounds for distances in the closure

Let `T` be a combinatorial map on finitely many darts, with an integer label `ℓ d` on every dart `d`
and a set `A` of active corners, and suppose that the closure rotation is bijective, so that the
closed map `TauCeti.CombinatorialMap.closureMap` exists. The closed map joins every active corner
to its successor, whose label is smaller by `1`, or to the extra vertex of its face when there is
no successor. Following these arcs from an active corner gives its *chain of successors*. This file
reads upper bounds for distances in the closed map from the chains of successors.

* The chain of successors of an active corner `d` goes down to the extra vertex of the face of `d`.
  The extra vertex is that of the arriving end `(d₀, false)` of an active corner `d₀` of least label
  in this face. So the vertex of `d` is at distance at most `ℓ d - ℓ d₀ + 1` from the extra vertex.
  No condition on the labels is needed.
* Under the unit-drop condition `TauCeti.CombinatorialMap.IsUnitDrop`, and if the labels are
  constant around the vertices, labels change by exactly `1` along each arc and the lower bound of
  `TauCeti.CombinatorialMap.IsUnitDrop.natAbs_closureLabel_sub_le_rootDist_closureMap` applies.
  So the distance from the vertex of `d` to the extra vertex is exactly `ℓ d - ℓ d₀ + 1`. This is
  the *pointed-distance identity*.
* **The contour bound.** Under the unit-drop condition, let `e` and `f = φᵏ e` be active corners,
  and let `m` be a lower bound for the labels of the active corners among `e, φ e, …, φᵏ e`, best
  the least of these labels. Then the vertices of `e` and `f` are at distance at most
  `ℓ e + ℓ f - 2 m + 2`. The chains of successors of `e` and `f` meet at the first active corner
  after `e` with label `m - 1`, after `ℓ e - m + 1` and `ℓ f - m + 1` arcs, or at the extra vertex
  if there is no such corner.

For labelled trees, with all corners active, the closed map is the quadrangulation of the
Cori–Vauquelin–Schaeffer bijection and the extra vertex is its pointed vertex `v*`. For labelled
mobiles, with the white corners active, it is the map of the Bouttier–Di Francesco–Guitter
bijection.

## Main statements

* `TauCeti.CombinatorialMap.rootDist_closureMap_le_of_iterate_closureSucc_eq_some`: the vertex of a
  corner is at distance at most `j` from the vertex of its `j`-th successor.
* `TauCeti.CombinatorialMap.rootDist_closureMap_true_false_le`: the vertex of an active corner is at
  distance at most `ℓ d - ℓ d₀ + 1` from the extra vertex of its face.
* `TauCeti.CombinatorialMap.IsUnitDrop.rootDist_closureMap_true_false`,
  `TauCeti.CombinatorialMap.IsUnitDrop.rootDist_closureMap_eq_toNat_closureLabel_sub_add_one`: the
  pointed-distance identity under the unit-drop condition, for the departing ends and for all the
  darts of the closed map.
* `TauCeti.CombinatorialMap.IsUnitDrop.rootDist_closureMap_le_of_nextVisit_eq_some`: under the
  unit-drop condition, the first active corner after `d` with label `m - 1` is at distance at most
  `ℓ d - m + 1` from `d`.
* `TauCeti.CombinatorialMap.IsUnitDrop.rootDist_closureMap_le_toNat_label_add_sub`: the contour
  bound.
* `TauCeti.CombinatorialMap.IsLabelledTreeMap.dist_closureMap_true_false`,
  `TauCeti.CombinatorialMap.IsLabelledTreeMap.dist_closureMap_eq_closureLabel_sub_add_one`,
  `TauCeti.CombinatorialMap.IsLabelledTreeMap.dist_closureMap_le_label_add_sub`: the
  pointed-distance identity and the contour bound for labelled trees.
* `TauCeti.CombinatorialMap.IsMobileMap.dist_closureMap_true_false`: the pointed-distance identity
  for labelled mobiles.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Propositions 5.8 and 5.9 (i); pp. 34–35 of arXiv:1101.4856v2.
* J.-F. Marckert and G. Miermont, *Invariance principles for random bipartite planar maps*,
  Ann. Probab. 35 (2007), 1642–1705, Proposition 6.
-/

open Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} [Finite D] {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}

/-! ### Chains of successors -/

section Chain

variable (h : Bijective (T.closureRotation ℓ A))

/-- The vertex of an active corner `d` is at distance at most `1` from the vertex of its successor
`j`: the arc of `d` joins them. -/
theorem rootDist_closureMap_le_one_of_closureSucc_eq_some {d : A} {j : D}
    (hj : T.closureSucc ℓ A d = some j) :
    (T.closureMap ℓ A h).rootDist (d, true) (⟨j, mem_of_closureSucc_eq_some hj⟩, true) ≤ 1 := by
  rw [← rootDist_congr _ rfl (vertexOf_closureMap_false_of_closureSucc_eq_some h hj)]
  simpa using (T.closureMap ℓ A h).rootDist_α_le_one (d, true)

/-- **The chain of successors.** If `c` is the `j`-th successor of the active corner `d`, then the
vertices of `d` and `c` are at distance at most `j` in the closed map. -/
theorem rootDist_closureMap_le_of_iterate_closureSucc_eq_some {j : ℕ} {d c : A}
    (hc : (flip bind (T.closureSucc ℓ A))^[j] (some (d : D)) = some (c : D)) :
    (T.closureMap ℓ A h).rootDist (d, true) (c, true) ≤ j := by
  induction j generalizing d with
  | zero =>
    obtain rfl := Subtype.ext (Option.some.inj hc)
    simp
  | succ j ih =>
    rw [iterate_succ_apply] at hc
    cases hs : T.closureSucc ℓ A d with
    | none =>
      rw [show flip bind (T.closureSucc ℓ A) (some (d : D)) = none by simpa [flip] using hs,
        iterate_fixed (by rfl)] at hc
      exact absurd hc (Option.some_ne_none _).symm
    | some s =>
      rw [show flip bind (T.closureSucc ℓ A) (some (d : D)) = some s by simpa [flip] using hs] at hc
      calc (T.closureMap ℓ A h).rootDist (d, true) (c, true)
          ≤ (T.closureMap ℓ A h).rootDist (d, true) (⟨s, mem_of_closureSucc_eq_some hs⟩, true) +
            (T.closureMap ℓ A h).rootDist (⟨s, mem_of_closureSucc_eq_some hs⟩, true) (c, true) :=
            rootDist_triangle _ _ _ _
        _ ≤ 1 + j := add_le_add (rootDist_closureMap_le_one_of_closureSucc_eq_some h hs)
            (ih (d := ⟨s, mem_of_closureSucc_eq_some hs⟩) hc)
        _ = (j + 1 : ℕ) := by push_cast; ring

/-- **The chain of successors goes down to the extra vertex.** Let `d₀` be an active corner of
least label among the active corners of its face, and let `d` be an active corner of this face. The
arc of `d₀` ends at the extra vertex of the face, and the vertex of `d` is at distance at most
`ℓ d - ℓ d₀ + 1` from it in the closed map. No condition on the labels is needed. -/
theorem rootDist_closureMap_true_false_le {d d₀ : A} (hf : T.faceOf (d : D) = T.faceOf d₀)
    (hd₀ : ∀ x ∈ A, T.faceOf x = T.faceOf (d₀ : D) → ℓ d₀ ≤ ℓ x) :
    (T.closureMap ℓ A h).rootDist (d, true) (d₀, false) ≤ (ℓ d - ℓ d₀ + 1).toNat := by
  have hnone₀ : T.closureSucc ℓ A d₀ = none :=
    (closureSucc_eq_none_iff_forall_faceOf (T.facePerm.injective.mem_periodicPts _)).2
      fun x hx hxf ↦ by have := hd₀ x hx hxf; omega
  have hwf : WellFounded fun a b : A ↦ ℓ a < ℓ b := Finite.wellFounded_of_trans_of_irrefl _
  induction d using hwf.induction with
  | _ d ih =>
    have hle := hd₀ d d.property hf
    cases hs : T.closureSucc ℓ A d with
    | none =>
      rw [← rootDist_congr _ rfl
        ((vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h hs hnone₀).2 hf)]
      have h₁ : (T.closureMap ℓ A h).rootDist (d, true) (d, false) ≤ 1 := by
        simpa using (T.closureMap ℓ A h).rootDist_α_le_one (d, true)
      refine h₁.trans ?_
      exact_mod_cast (by omega : 1 ≤ (ℓ d - ℓ d₀ + 1).toNat)
    | some j =>
      let j' : A := ⟨j, mem_of_closureSucc_eq_some hs⟩
      have hj : ℓ j = ℓ d - 1 := label_eq_of_closureSucc_eq_some hs
      have hjf : T.faceOf j = T.faceOf (d₀ : D) := (faceOf_eq_of_closureSucc_eq_some hs).trans hf
      have hjle := hd₀ j j'.property hjf
      calc (T.closureMap ℓ A h).rootDist (d, true) (d₀, false)
          ≤ (T.closureMap ℓ A h).rootDist (d, true) (j', true) +
            (T.closureMap ℓ A h).rootDist (j', true) (d₀, false) := rootDist_triangle _ _ _ _
        _ ≤ 1 + ((ℓ j - ℓ d₀ + 1).toNat : ℕ∞) :=
            add_le_add (rootDist_closureMap_le_one_of_closureSucc_eq_some h hs)
              (ih j' (by simp [j', hj]) hjf)
        _ = (ℓ d - ℓ d₀ + 1).toNat := by
            exact_mod_cast (by omega : 1 + (ℓ j - ℓ d₀ + 1).toNat = (ℓ d - ℓ d₀ + 1).toNat)

end Chain

/-! ### Distances under the unit-drop condition -/

namespace IsUnitDrop

variable (hT : T.IsUnitDrop ℓ A) (h : Bijective (T.closureRotation ℓ A))
include hT

/-- **The pointed-distance identity.** Suppose that the unit-drop condition holds and that
`ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Let `d₀` be an active corner of least label among
the active corners of its face, so that the arc of `d₀` ends at the extra vertex of the face. Then
the vertex of an active corner `d` of this face is at distance exactly `ℓ d - ℓ d₀ + 1` from the
extra vertex in the closed map. -/
theorem rootDist_closureMap_true_false (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d) {d d₀ : A}
    (hf : T.faceOf (d : D) = T.faceOf d₀)
    (hd₀ : ∀ x ∈ A, T.faceOf x = T.faceOf (d₀ : D) → ℓ d₀ ≤ ℓ x) :
    (T.closureMap ℓ A h).rootDist (d, true) (d₀, false) = (ℓ d - ℓ d₀ + 1).toNat := by
  refine (rootDist_closureMap_true_false_le h hf hd₀).antisymm ?_
  have hle := hd₀ d d.property hf
  have hlow := hT.natAbs_closureLabel_sub_le_rootDist_closureMap
    (fun x _ ↦ T.facePerm.injective.mem_periodicPts x) hℓ h (d, true) (d₀, false)
  rw [closureLabel_true, closureLabel_false] at hlow
  exact (congrArg ((↑) : ℕ → ℕ∞) (by omega)).trans_le hlow

/-- **The pointed-distance identity for all the darts.** Suppose that the unit-drop condition holds
and that `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Let `d₀` be an active corner of least
label among the active corners of its face, so that the arc of `d₀` ends at the extra vertex of the
face. Then a dart `p` of the closed map, departing or arriving end of the arc of a corner of this
face, starts at distance exactly `closureLabel ℓ p - ℓ d₀ + 1` from the extra vertex. -/
theorem rootDist_closureMap_eq_toNat_closureLabel_sub_add_one
    (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d) {p : A × Bool} {d₀ : A}
    (hf : T.faceOf (p.1 : D) = T.faceOf d₀)
    (hd₀ : ∀ x ∈ A, T.faceOf x = T.faceOf (d₀ : D) → ℓ d₀ ≤ ℓ x) :
    (T.closureMap ℓ A h).rootDist p (d₀, false) = (closureLabel ℓ p - ℓ d₀ + 1).toNat := by
  obtain ⟨d, _ | _⟩ := p
  · cases hs : T.closureSucc ℓ A d with
    | some j =>
      rw [rootDist_congr _ (vertexOf_closureMap_false_of_closureSucc_eq_some h hs) rfl,
        hT.rootDist_closureMap_true_false h hℓ ((faceOf_eq_of_closureSucc_eq_some hs).trans hf) hd₀,
        closureLabel_false, label_eq_of_closureSucc_eq_some hs]
    | none =>
      -- The corners of the face without successor are those of least label, and their arcs all end
      -- at the extra vertex.
      have hnone {x : A} := hT.closureSucc_eq_none_iff_forall_le x.property
        (T.facePerm.injective.mem_periodicPts x)
      have hle := hnone.1 hs d₀ d₀.property hf.symm
      rw [rootDist_congr _ ((vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h hs
        (hnone.2 hd₀)).2 hf) rfl, rootDist_self, closureLabel_false]
      exact_mod_cast (by omega : 0 = (ℓ d - 1 - ℓ d₀ + 1).toNat)
  · rw [hT.rootDist_closureMap_true_false h hℓ hf hd₀, closureLabel_true]

omit [Finite D] in
/-- For `m ≤ ℓ d`, the `(ℓ d - m + 1)`-st successor of an active corner `d` is the first active
corner after `d` with label `m - 1`. -/
private theorem iterate_closureSucc_toNat_sub_add_one {d : A} {m : ℤ} (hm : m ≤ ℓ d) :
    (flip bind (T.closureSucc ℓ A))^[(ℓ d - m).toNat + 1] (some (d : D)) =
      nextVisit T.facePerm {y | y ∈ A ∧ ℓ y = m - 1} d := by
  rw [hT.iterate_closureSucc d.property]
  refine congrArg (nextVisit T.facePerm · (d : D)) (Set.ext fun y ↦ and_congr_right fun _ ↦ ?_)
  constructor <;> intro <;> omega

/-- Under the unit-drop condition, let `m ≤ ℓ d` and let `x` be the first active corner after the
active corner `d` with label `m - 1`. Then `x` is the `(ℓ d - m + 1)`-st successor of `d`, so the
vertices of `d` and `x` are at distance at most `ℓ d - m + 1` in the closed map. -/
theorem rootDist_closureMap_le_of_nextVisit_eq_some {d x : A} {m : ℤ} (hm : m ≤ ℓ d)
    (hx : nextVisit T.facePerm {y | y ∈ A ∧ ℓ y = m - 1} d = some (x : D)) :
    (T.closureMap ℓ A h).rootDist (d, true) (x, true) ≤ (ℓ d - m + 1).toNat :=
  (rootDist_closureMap_le_of_iterate_closureSucc_eq_some h
    ((hT.iterate_closureSucc_toNat_sub_add_one hm).trans hx)).trans_eq (by congr 1; omega)

/-- **The contour bound.** Suppose that the unit-drop condition holds. Let `e` and `φᵏ e` be active
corners, and let `m` be a lower bound for the labels of the active corners among
`e, φ e, …, φᵏ e`. Then the vertices of `e` and `φᵏ e` are at distance at most
`ℓ e + ℓ (φᵏ e) - 2 m + 2` in the closed map. The bound is best when `m` is the least of these
labels. Exchanging the roles of the corners gives the bound along the other way around the face. -/
theorem rootDist_closureMap_le_toNat_label_add_sub {e : A} {k : ℕ} (hk : T.facePerm^[k] e ∈ A)
    {m : ℤ} (hm : ∀ i ≤ k, T.facePerm^[i] e ∈ A → m ≤ ℓ (T.facePerm^[i] e)) :
    (T.closureMap ℓ A h).rootDist (e, true) (⟨T.facePerm^[k] e, hk⟩, true) ≤
      (ℓ e + ℓ (T.facePerm^[k] e) - 2 * m + 2).toNat := by
  set f : A := ⟨T.facePerm^[k] e, hk⟩
  have hem : m ≤ ℓ e := by simpa using hm 0 (Nat.zero_le k) (by simp)
  have hfm : m ≤ ℓ f := hm k le_rfl hk
  -- Both vertices are within the claimed distances of a common vertex `w`.
  suffices ∃ w : A × Bool, (T.closureMap ℓ A h).rootDist (e, true) w ≤ (ℓ e - m + 1).toNat ∧
      (T.closureMap ℓ A h).rootDist (f, true) w ≤ (ℓ f - m + 1).toNat by
    obtain ⟨w, he, hf⟩ := this
    calc (T.closureMap ℓ A h).rootDist (e, true) (f, true)
        ≤ (T.closureMap ℓ A h).rootDist (e, true) w + (T.closureMap ℓ A h).rootDist (f, true) w :=
          rootDist_comm _ (f, true) w ▸ rootDist_triangle _ _ _ _
      _ ≤ ((ℓ e - m + 1).toNat : ℕ∞) + ((ℓ f - m + 1).toNat : ℕ) := add_le_add he hf
      _ = (ℓ e + ℓ f - 2 * m + 2).toNat := by
          exact_mod_cast (by omega :
            (ℓ e - m + 1).toNat + (ℓ f - m + 1).toNat = (ℓ e + ℓ f - 2 * m + 2).toNat)
  cases hx : nextVisit T.facePerm {x | x ∈ A ∧ ℓ x = m - 1} e with
  | some x =>
    -- The chains of successors of `e` and `f` meet at `x`, since no active corner from `e` to
    -- `f` has label `m - 1`.
    have hxA : x ∈ A := (mem_of_nextVisit_eq_some hx).1
    have hfe : nextVisit T.facePerm {x | x ∈ A ∧ ℓ x = m - 1} f = some x :=
      (nextVisit_iterate (T := T.facePerm) (A := {x | x ∈ A ∧ ℓ x = m - 1})
        fun i _ hi ⟨hA, hℓ⟩ ↦ by have := hm i hi hA; omega).trans hx
    exact ⟨(⟨x, hxA⟩, true), hT.rootDist_closureMap_le_of_nextVisit_eq_some h hem hx,
      hT.rootDist_closureMap_le_of_nextVisit_eq_some h hfm hfe⟩
  | none =>
    -- Then every active corner of the face has label at least `m`, and both chains end at the
    -- extra vertex, that of the arc of an active corner `d₀` of least label.
    have hnone := (hT.iterate_closureSucc_eq_none_iff e.property
      (T.facePerm.injective.mem_periodicPts _) ((ℓ e - m).toNat + 1)).1
      ((hT.iterate_closureSucc_toNat_sub_add_one hem).trans hx)
    obtain ⟨d₀, hd₀A, hd₀f, hd₀, -⟩ := exists_closureSucc_eq_none (ℓ := ℓ) e.property
      (toFinite _).bddBelow
    have hd₀m : m ≤ ℓ d₀ := by have := hnone d₀ hd₀A hd₀f; push_cast at this; omega
    have hd₀' (x : D) (hx : x ∈ A) (hxf : T.faceOf x = T.faceOf d₀) : ℓ d₀ ≤ ℓ x :=
      hd₀ x hx (hxf.trans hd₀f)
    refine ⟨(⟨d₀, hd₀A⟩, false), ?_, ?_⟩
    · refine (rootDist_closureMap_true_false_le h hd₀f.symm hd₀').trans ?_
      exact_mod_cast (by omega : (ℓ e - ℓ d₀ + 1).toNat ≤ (ℓ e - m + 1).toNat)
    · refine (rootDist_closureMap_true_false_le h (d := f)
        ((T.faceOf_iterate_facePerm k e).trans hd₀f.symm) hd₀').trans ?_
      exact_mod_cast (by omega : (ℓ f - ℓ d₀ + 1).toNat ≤ (ℓ f - m + 1).toNat)

end IsUnitDrop

/-! ### Labelled trees -/

namespace IsLabelledTreeMap

variable {r : D} (hT : T.IsLabelledTreeMap ℓ r) (h : Bijective (T.closureRotation ℓ univ))
include hT

/-- **Distances to the extra vertex from all the darts.** Close a labelled tree along all its
corners, and let `d₀` be a corner of least label, so that its arc ends at the extra vertex `v*`.
Then the dart `p` of the closed map starts at distance `closureLabel ℓ p - ℓ d₀ + 1` from `v*`. -/
theorem dist_closureMap_eq_closureLabel_sub_add_one {d₀ : D} (hd₀ : ∀ d, ℓ d₀ ≤ ℓ d)
    (p : ↥(univ : Set D) × Bool) :
    ((T.closureMap ℓ univ h).graph.dist ((T.closureMap ℓ univ h).vertexOf p)
      ((T.closureMap ℓ univ h).vertexOf (⟨d₀, mem_univ d₀⟩, false)) : ℤ) =
        closureLabel ℓ p - ℓ d₀ + 1 := by
  have hdrop := isUnitDrop_univ_of_abs_sub_le_one hT.apply_σ hT.abs_apply_α_sub_le_one
  have hd := hdrop.rootDist_closureMap_eq_toNat_closureLabel_sub_add_one h
    (fun x _ _ ↦ hT.apply_σ x) (p := p) (d₀ := ⟨d₀, mem_univ d₀⟩)
    (faceOf_eq_of_faceCount_eq_one hT.isTree.faceCount_eq_one _ _) fun x _ _ ↦ hd₀ x
  dsimp only at hd
  rw [SimpleGraph.dist, ← rootDist_def, hd, ENat.toNat_natCast]
  have := hd₀ p.1
  obtain ⟨d, _ | _⟩ := p <;> simp at this ⊢ <;> omega

/-- **The pointed-distance identity for labelled trees.** Close a labelled tree along all its
corners, and let `d₀` be a corner of least label, so that its arc ends at the extra vertex `v*`.
Then the vertex of a corner `d` is at distance `ℓ d - ℓ d₀ + 1` from `v*` in the closed map. -/
theorem dist_closureMap_true_false {d₀ : D} (hd₀ : ∀ d, ℓ d₀ ≤ ℓ d) (d : D) :
    ((T.closureMap ℓ univ h).graph.dist ((T.closureMap ℓ univ h).vertexOf (⟨d, mem_univ d⟩, true))
      ((T.closureMap ℓ univ h).vertexOf (⟨d₀, mem_univ d₀⟩, false)) : ℤ) = ℓ d - ℓ d₀ + 1 := by
  rw [hT.dist_closureMap_eq_closureLabel_sub_add_one h hd₀, closureLabel_true]

/-- **The contour bound for labelled trees.** Close a labelled tree along all its corners. Let `e`
be a corner, `k` a number of steps along the contour, and `m` a lower bound for the labels of
`e, φ e, …, φᵏ e`. Then the vertices of `e` and `φᵏ e` are at distance at most
`ℓ e + ℓ (φᵏ e) - 2 m + 2` in the closed map. The bound is best when `m` is the least of these
labels. -/
theorem dist_closureMap_le_label_add_sub (e : D) {k : ℕ} {m : ℤ}
    (hm : ∀ i ≤ k, m ≤ ℓ (T.facePerm^[i] e)) :
    ((T.closureMap ℓ univ h).graph.dist ((T.closureMap ℓ univ h).vertexOf (⟨e, mem_univ e⟩, true))
      ((T.closureMap ℓ univ h).vertexOf (⟨T.facePerm^[k] e, mem_univ _⟩, true)) : ℤ) ≤
      ℓ e + ℓ (T.facePerm^[k] e) - 2 * m + 2 := by
  have hdrop := isUnitDrop_univ_of_abs_sub_le_one hT.apply_σ hT.abs_apply_α_sub_le_one
  have hd := hdrop.rootDist_closureMap_le_toNat_label_add_sub h (e := ⟨e, mem_univ e⟩)
    (mem_univ _) fun i hi _ ↦ hm i hi
  dsimp only at hd
  rw [SimpleGraph.dist, ← rootDist_def]
  have := (ENat.toNat_le_toNat hd (by simp)).trans_eq (ENat.toNat_natCast _)
  have h₁ := hm 0 (Nat.zero_le k)
  have h₂ := hm k le_rfl
  simp only [iterate_zero_apply] at h₁
  omega

end IsLabelledTreeMap

/-! ### Labelled mobiles -/

namespace IsMobileMap

variable {c : D → Bool} {r : D} (hT : IsMobileMap T c ℓ r)
  (h : Bijective (T.closureRotation ℓ {d | c d = true}))
include hT

/-- **The pointed-distance identity for labelled mobiles.** Close a labelled mobile along its white
corners, and let `d₀` be a white corner of least label among the white corners, so that its arc ends
at the extra vertex `v*`. Then the vertex of a white corner `d` is at distance `ℓ d - ℓ d₀ + 1`
from `v*` in the closed map. -/
theorem dist_closureMap_true_false {d₀ d : {d | c d = true}} (hd₀ : ∀ x, c x = true → ℓ d₀ ≤ ℓ x) :
    ((T.closureMap ℓ _ h).graph.dist ((T.closureMap ℓ _ h).vertexOf (d, true))
      ((T.closureMap ℓ _ h).vertexOf (d₀, false)) : ℤ) = ℓ d - ℓ d₀ + 1 := by
  have hd := hT.isUnitDrop.rootDist_closureMap_true_false h (fun x hx _ ↦ hT.apply_σ x hx)
    (d := d) (d₀ := d₀) (faceOf_eq_of_faceCount_eq_one hT.isTree.faceCount_eq_one _ _)
    fun x hx _ ↦ hd₀ x hx
  rw [SimpleGraph.dist, ← rootDist_def, hd, ENat.toNat_natCast]
  have := hd₀ d d.property
  omega

end IsMobileMap

end CombinatorialMap

end TauCeti
