/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Vertex
public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.LabelledTree
import TauCeti.Logic.Function.Iterate

/-!
# The closure of a labelled map is a quadrangulation

Let `T` be a combinatorial map on finitely many darts, with integer labels that are constant around
the vertices and change by at most `1` along the edges. The closed map
`TauCeti.CombinatorialMap.closureMap` of `T`, with all corners active, joins every corner to its
successor, or to an extra vertex in its face when it has none. This file proves that the closed map
is a quadrangulation, with one face for each edge of `T`, and that it has the Euler characteristic
of `T`. So if `T` is a labelled tree, then the closed map is a planar quadrangulation: this is the
construction of Cori–Vauquelin–Schaeffer.

Consider an edge of `T` and one of its darts `d` such that the label does not go down along `d`, and
let `φ` be the face permutation of `T`. The four darts of the face of the closed map that contains
this edge are, in the order of the face permutation of the closed map,

* `(d, false)`, `(α d, false)`, `(φ d, true)`, `(j, true)` if the label goes up by `1` along `d`,
  where `j` is the successor of `φ d`;
* `(d, false)`, `(σ d, true)`, `(α d, false)`, `(φ d, true)` if the two ends of the edge have the
  same label.

## Main definitions

* `TauCeti.CombinatorialMap.closureFaceEquiv`: the faces of the closed map are the edges of `T`.

## Main statements

* `TauCeti.CombinatorialMap.closureRotation_false_eq_false`,
  `TauCeti.CombinatorialMap.IsUnitDrop.closureRotation_false_eq_false`,
  `TauCeti.CombinatorialMap.IsUnitDrop.closureTarget_eq_true`: values of the closure rotation for
  any set of active corners, the last two under the unit-drop condition.
* `TauCeti.CombinatorialMap.isQuadrangulation_closureMap`: the closed map is a quadrangulation.
* `TauCeti.CombinatorialMap.faceCount_closureMap`, `TauCeti.CombinatorialMap.eulerChar_closureMap`:
  its number of faces and its Euler characteristic.
* `TauCeti.CombinatorialMap.isPlanar_closureMap_iff`: it is planar iff `T` is.
* `TauCeti.CombinatorialMap.closureMap_tree_isPlanar_isQuadrangulation`: the closed map of a
  labelled tree is a planar quadrangulation.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Lemmas 5.3 and 5.4; pp. 31–33 of arXiv:1101.4856v2.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}

/-! ### Values of the closure rotation -/

/-- Let `y` and `x = φⁿ y`, `n > 0`, be active corners with the same label `m`. If no active corner
strictly between them has the label `m - 1` or the successor of `x` (or no successor, if `x` has
none), then the closure rotation sends the arriving end `(x, false)` to `(y, false)`. -/
theorem closureRotation_false_eq_false {x y : A} {n : ℕ} (hn : 0 < n)
    (hyx : T.facePerm^[n] y = x) (hxy : ℓ x = ℓ y)
    (hno : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ (T.facePerm^[k] y) ≠ ℓ x - 1 ∧
      T.closureSucc ℓ A (T.facePerm^[k] y) ≠ T.closureSucc ℓ A x) :
    T.closureRotation ℓ A (x, false) = (y, false) := by
  have hs : T.closureSucc ℓ A y = T.closureSucc ℓ A x := by
    rw [← hyx, closureSucc_iterate_facePerm (hyx ▸ hxy) fun k hk hkn hkA ↦ ?_]
    exact hxy ▸ (hno k hk hkn hkA).1
  have hback {i : ℕ} (hi : i ≤ n) : T.facePerm.symm^[i] x = T.facePerm^[n - i] y := by
    rw [← hyx, T.facePerm.leftInverse_symm.iterate_iterate_of_le hi]
  have hy : T.facePerm.symm^[n] x = y := by simpa using hback le_rfl
  -- It is enough that `y` is the first return of `x` to a set avoiding the corners between them.
  have key {S : Set D} (hyS : (y : D) ∈ S)
      (hS : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∉ S) : inducedMap T.facePerm.symm S x = y := by
    rw [← hy]
    refine inducedMap_eq_iterate_of_first_return hn (hy ▸ hyS) fun i hi hin ↦ ?_
    rw [hback hin.le]
    exact hS _ (by omega) (by omega)
  cases hx : T.closureSucc ℓ A x with
  | some j =>
    have hret : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x = y := by
      refine key (T.mem_closureCornerSet_of_closureSucc ℓ A y.property (hs.trans hx))
        fun k hk hkn hkS ↦ ?_
      obtain hkj | ⟨hkA, hkj⟩ := (T.mem_closureCornerSet_iff ℓ A).1 hkS
      · refine (hno k hk hkn (hkj ▸ mem_of_closureSucc_eq_some hx)).1 ?_
        rw [hkj, label_eq_of_closureSucc_eq_some hx]
      · exact (hno k hk hkn hkA).2 (hkj.trans hx.symm)
    have hne : (y : D) ≠ j := fun h ↦ closureSucc_ne_some_self ((hs.trans hx).trans (by rw [h]))
    rw [closureRotation_false_of_closureSucc_eq_some T ℓ A hx,
      closureTarget_of_ne T ℓ A _ _ (hret.trans_ne hne)]
    exact Prod.ext (Subtype.ext hret) rfl
  | none =>
    rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hx]
    exact Prod.ext (Subtype.ext (key ⟨y.property, hs.trans hx⟩ fun k hk hkn ⟨hkA, hknone⟩ ↦
      (hno k hk hkn hkA).2 (hknone.trans hx.symm))) rfl

namespace IsUnitDrop

/-- Under the unit-drop condition, let `x` be `j` or an active corner with successor `j`, in a
finite face. If the corner `φ⁻¹ x` is active and its label is at most `ℓ j`, then the closure target
of `x` is the departing end `(j, true)`: going back along the face from `x`, no corner with
successor `j` comes before `j`. -/
theorem closureTarget_eq_true (hT : T.IsUnitDrop ℓ A) {j : D} (hj : j ∈ A)
    {x : T.closureCornerSet ℓ A j} (hxφ : (x : D) ∈ periodicPts T.facePerm)
    (hx : T.facePerm.symm x ∈ A)
    (hℓ : ℓ (T.facePerm.symm x) ≤ ℓ j) : T.closureTarget ℓ A j hj x = (⟨j, hj⟩, true) := by
  refine closureTarget_of_eq T ℓ A hj x (by_contra fun hne ↦ ?_)
  obtain ⟨hyA, hy⟩ := (T.mem_closureArrivals_iff ℓ A).1
    (inducedMap_mem_closureArrivals_of_ne T ℓ A hne)
  have htop : positiveReturnTime T.facePerm.symm (T.closureCornerSet ℓ A j) x ≠ ⊤ := by
    obtain ⟨n, hn, hper⟩ := hxφ
    have hback : T.facePerm.symm^[n] x = x :=
      (congrArg _ hper.eq.symm).trans (T.facePerm.leftInverse_symm.iterate n x)
    exact positiveReturnTime_ne_top_iff.2 ⟨n, hn, by rw [hback]; exact x.property⟩
  obtain ⟨n, hn, hxy, -, hno⟩ := nextVisit_eq_some_iff.1 (nextVisit_eq_some_inducedMap htop)
  set y := inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x
  have hyx : T.facePerm^[n] y = x := by rw [← hxy, iterate_apply_iterate_symm_apply]
  have hback {i : ℕ} (hi : i ≤ n) : T.facePerm.symm^[i] x = T.facePerm^[n - i] y := by
    rw [← hyx, T.facePerm.leftInverse_symm.iterate_iterate_of_le hi]
  have hℓj := label_eq_of_closureSucc_eq_some hy
  -- By the unit-drop condition, `j` is the first active corner after `y` with a smaller label.
  obtain ⟨m, hm, hmj, -, hfirst⟩ :=
    nextVisit_eq_some_iff.1 ((hT.closureSucc_eq_nextVisit_lt hyA).symm.trans hy)
  -- The corner `y` meets `x` at time `n`, not later than its successor `j` at time `m`.
  have hnm : n ≤ m := by
    by_contra! hlt
    refine hno (n - m) (by omega) (by omega) ?_
    rw [hback (n.sub_le m), Nat.sub_sub_self hlt.le, hmj]
    exact T.self_mem_closureCornerSet ℓ A j
  -- So the corner before `x` is not `y`, and it comes before `j` with a label smaller than `ℓ y`.
  have hprev : T.facePerm^[n - 1] y = T.facePerm.symm x := (hback hn).symm
  rw [← hprev] at hx hℓ
  obtain hn1 | hn1 := (n - 1).eq_zero_or_pos
  · rw [hn1, iterate_zero_apply] at hℓ
    omega
  · exact hfirst (n - 1) hn1 (by omega) ⟨hx, by omega⟩

/-- Under the unit-drop condition, let `y` and `x = φⁿ y`, `n > 0`, be active corners with the same
label. If the labels of the active corners strictly between them are greater than this label, then
the closure rotation sends the arriving end `(x, false)` to `(y, false)`. -/
theorem closureRotation_false_eq_false (hT : T.IsUnitDrop ℓ A) {x y : A} {n : ℕ} (hn : 0 < n)
    (hyx : T.facePerm^[n] y = x) (hxy : ℓ x = ℓ y)
    (hℓ : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ x < ℓ (T.facePerm^[k] y)) :
    T.closureRotation ℓ A (x, false) = (y, false) := by
  refine CombinatorialMap.closureRotation_false_eq_false hn hyx hxy fun k hk hkn hkA ↦ ?_
  have hlt := hℓ k hk hkn hkA
  refine ⟨by omega, fun hs ↦ ?_⟩
  cases hx : T.closureSucc ℓ A x with
  | some j =>
    have := label_eq_of_closureSucc_eq_some hx
    have := label_eq_of_closureSucc_eq_some (hs.trans hx)
    omega
  | none =>
    -- The label of `x` is smaller than that of this corner, so this corner has a successor.
    have hkx : T.facePerm^[n - k] (T.facePerm^[k] y) = x := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hkn.le, hyx]
    exact nextVisit_eq_none_iff.1
      ((hT.closureSucc_eq_nextVisit_lt hkA).symm.trans (hs.trans hx)) (n - k) (by omega)
      (hkx.symm ▸ ⟨x.property, hlt⟩)

end IsUnitDrop

/-! ### The faces of the closed map -/

/-- Every face of the closed map of finitely many corners contains an arriving end. -/
theorem exists_faceOf_closureMap_false_eq [Finite A] (h : Bijective (T.closureRotation ℓ A))
    (f : (T.closureMap ℓ A h).Face) : ∃ d, (T.closureMap ℓ A h).faceOf (d, false) = f := by
  obtain ⟨⟨d, _ | _⟩, rfl⟩ := faceOf_surjective _ f
  · exact ⟨d, rfl⟩
  · -- Along the boundary, departing ends follow the successors, so their labels go down.
    have hwf : WellFounded fun a b : A ↦ ℓ a < ℓ b := Finite.wellFounded_of_trans_of_irrefl _
    induction d using hwf.induction with
    | _ d ih =>
      rw [← faceOf_facePerm, facePerm_closureMap_apply, Bool.not_true]
      have hc := T.closureCorner_closureRotation_false ℓ A d
      generalize T.closureRotation ℓ A (d, false) = x at hc ⊢
      obtain ⟨e, _ | _⟩ := x
      · exact ⟨e, rfl⟩
      · rw [closureCorner_true] at hc
        exact ih e (by simp [label_eq_of_closureSucc_eq_some hc.symm])

section Faces

variable [Finite D] (h : Bijective (T.closureRotation ℓ univ))
  (hσ : ∀ d, ℓ (T.σ d) = ℓ d) (hα : ∀ d, |ℓ (T.α d) - ℓ d| ≤ 1)
include hσ hα

omit [Finite D] hα in
/-- Suppose that all corners are active and that the labels are constant around the vertices. If the
label goes up by `1` along the dart `d`, then the boundary of a face of the closed map leads from
`(d, false)` to `(α d, false)`. -/
theorem facePerm_closureMap_false_of_label_eq_add_one {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
    (T.closureMap ℓ univ h).facePerm (⟨d, mem_univ d⟩, false) = (⟨T.α d, mem_univ _⟩, false) := by
  have hφ : T.facePerm (T.α d) = T.σ d := by simp
  have hψ : T.facePerm.symm (T.σ d) = T.α d := T.facePerm.symm_apply_eq.2 hφ.symm
  have hs : T.closureSucc ℓ univ (T.α d) = some (T.σ d) := by
    rw [← hφ]
    exact closureSucc_eq_some_facePerm (mem_univ _) (by rw [hφ, hσ]; omega)
  have hret : inducedMap T.facePerm.symm (T.closureCornerSet ℓ univ (T.σ d)) (T.σ d) = T.α d :=
    (inducedMap_of_apply_mem
      (hψ ▸ T.mem_closureCornerSet_of_closureSucc ℓ univ (mem_univ _) hs)).trans hψ
  have hne : T.α d ≠ T.σ d := fun h ↦ closureSucc_ne_some_self (hs.trans (by rw [h]))
  rw [facePerm_closureMap_apply, Bool.not_false,
    closureRotation_true_of_mem T ℓ univ (mem_univ _),
    closureTarget_of_ne T ℓ univ _ _ (hret.trans_ne hne)]
  exact Prod.ext (Subtype.ext hret) rfl

/-- Suppose that all corners are active and that the labels are constant around the vertices and
change by at most `1` along the edges. If the label does not go up along the dart `d`, then the
boundary of a face of the closed map leads from `(d, false)` to `(σ d, true)`. -/
theorem facePerm_closureMap_false_of_label_le {d : D} (hd : ℓ (T.α d) ≤ ℓ d) :
    (T.closureMap ℓ univ h).facePerm (⟨d, mem_univ d⟩, false) = (⟨T.σ d, mem_univ _⟩, true) := by
  have hφ : T.facePerm.symm (T.σ d) = T.α d := by simp [symm_apply_eq]
  rw [facePerm_closureMap_apply, Bool.not_false,
    closureRotation_true_of_mem T ℓ univ (mem_univ _)]
  exact (isUnitDrop_univ_of_abs_sub_le_one hσ hα).closureTarget_eq_true (mem_univ _)
    (T.facePerm.injective.mem_periodicPts _) (mem_univ _) (by rw [hφ, hσ]; exact hd)

omit [Finite D] hα in
/-- Suppose that all corners are active and that the labels are constant around the vertices. If the
two ends of the edge of `d` have the same label, then the boundary of a face of the closed map leads
from `(φ d, true)` to `(d, false)`. -/
theorem facePerm_closureMap_true_of_label_eq {d : D} (hd : ℓ (T.α d) = ℓ d) :
    (T.closureMap ℓ univ h).facePerm (⟨T.facePerm d, mem_univ _⟩, true) =
      (⟨d, mem_univ d⟩, false) := by
  have hℓ : ℓ (T.facePerm d) = ℓ d := by rw [facePerm_apply, hσ, hd]
  rw [facePerm_closureMap_apply, Bool.not_true]
  exact closureRotation_false_eq_false one_pos rfl hℓ (by omega)

/-- Suppose that all corners are active and that the labels are constant around the vertices and
change by at most `1` along the edges. If the label goes up by `1` along the dart `d`, then the
corner `φ d` has a successor `j`, and the boundary of a face of the closed map leads from
`(φ d, true)` to `(j, true)` and then to `(d, false)`. -/
theorem exists_facePerm_closureMap_true_of_label_eq_add_one {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
    ∃ j, T.closureSucc ℓ univ (T.facePerm d) = some j ∧
      (T.closureMap ℓ univ h).facePerm (⟨T.facePerm d, mem_univ _⟩, true) =
        (⟨j, mem_univ j⟩, true) ∧
      (T.closureMap ℓ univ h).facePerm (⟨j, mem_univ j⟩, true) = (⟨d, mem_univ d⟩, false) := by
  have hT := isUnitDrop_univ_of_abs_sub_le_one hσ hα
  have hℓ : ℓ (T.facePerm d) = ℓ d + 1 := by rw [facePerm_apply, hσ, hd]
  -- The face comes back to `d`, which has the label `ℓ (φ d) - 1`.
  obtain ⟨j, hj⟩ : ∃ j, T.closureSucc ℓ univ (T.facePerm d) = some j :=
    Option.ne_none_iff_exists'.1 fun hnone ↦
      (closureSucc_eq_none_iff_forall_faceOf (T.facePerm.injective.mem_periodicPts _)).1 hnone d
        (mem_univ _) (T.faceOf_facePerm d).symm (by omega)
  refine ⟨j, hj, ?_, ?_⟩
  · rw [facePerm_closureMap_apply, Bool.not_true,
      closureRotation_false_of_closureSucc_eq_some T ℓ univ hj]
    refine hT.closureTarget_eq_true (mem_univ _) (T.facePerm.injective.mem_periodicPts _)
      (mem_univ _) ?_
    rw [symm_apply_apply, label_eq_of_closureSucc_eq_some hj]
    omega
  · have hℓj := label_eq_of_closureSucc_eq_some hj
    -- By the unit-drop condition, `j` is the first corner after `φ d` with a smaller label.
    obtain ⟨n, -, hnj, -, hfirst⟩ :=
      nextVisit_eq_some_iff.1 ((hT.closureSucc_eq_nextVisit_lt (mem_univ _)).symm.trans hj)
    rw [← iterate_succ_apply] at hnj
    -- Strictly between `d` and `j`, the labels are greater than `ℓ d`.
    have hlt (k : ℕ) (hk : 0 < k) (hkn : k < n + 1) : ℓ j < ℓ (T.facePerm^[k] d) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rw [iterate_succ_apply]
      obtain rfl | hk0 := k.eq_zero_or_pos
      · rw [iterate_zero_apply]
        omega
      · by_contra! hle
        exact hfirst k hk0 (by omega) ⟨mem_univ _, by omega⟩
    rw [facePerm_closureMap_apply, Bool.not_true]
    have hjd : ℓ j = ℓ d := by omega
    exact hT.closureRotation_false_eq_false n.succ_pos hnj hjd fun k hk hkn _ ↦ hlt k hk hkn

/-- **The two corners of an edge of `T` give one face.** If all corners are active and the labels
are constant around the vertices and change by at most `1` along the edges, then the arriving ends
of the corners `d` and `α d` lie in the same face of the closed map. -/
theorem faceOf_closureMap_false_α (d : D) :
    (T.closureMap ℓ univ h).faceOf (⟨T.α d, mem_univ _⟩, false) =
      (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
  have hup {d : D} (hd : ℓ (T.α d) = ℓ d + 1) :
      (T.closureMap ℓ univ h).faceOf (⟨T.α d, mem_univ _⟩, false) =
        (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
    rw [← facePerm_closureMap_false_of_label_eq_add_one h hσ hd, faceOf_facePerm]
  obtain hd | hd | hd : ℓ (T.α d) = ℓ d ∨ ℓ (T.α d) = ℓ d + 1 ∨ ℓ d = ℓ (T.α d) + 1 := by
    have := abs_le.1 (hα d)
    omega
  · rw [← facePerm_closureMap_true_of_label_eq h hσ hd, faceOf_facePerm, facePerm_apply,
      ← facePerm_closureMap_false_of_label_le h hσ hα (d := T.α d) (by simp [hd]), faceOf_facePerm]
  · exact hup hd
  · simpa using (hup (d := T.α d) (by simpa using hd)).symm

/-- **The closure of a labelled map is a quadrangulation.** If the labels are constant around the
vertices of `T` and change by at most `1` along its edges, then every face of the closed map with
all corners active has degree `4`. -/
theorem isQuadrangulation_closureMap : (T.closureMap ℓ univ h).IsQuadrangulation := by
  set Q := T.closureMap ℓ univ h
  -- It is enough to go around the face from the arriving end of a corner `d` where the label does
  -- not go down.
  have key (d : D) (hd : ℓ d ≤ ℓ (T.α d)) : Q.faceDegree (⟨d, mem_univ d⟩, false) = 4 := by
    have hback := facePerm_closureMap_false_of_label_le h hσ hα (d := T.α d) (by simpa using hd)
    rw [← facePerm_apply] at hback
    obtain hd | hd : ℓ (T.α d) = ℓ d ∨ ℓ (T.α d) = ℓ d + 1 := by
      have := abs_le.1 (hα d)
      omega
    · have htwo (d : D) (hd : ℓ (T.α d) = ℓ d) :
          Q.facePerm^[2] (⟨d, mem_univ d⟩, false) = (⟨T.α d, mem_univ _⟩, false) := by
        have h₁ := facePerm_closureMap_false_of_label_le h hσ hα hd.le
        have h₂ := facePerm_closureMap_true_of_label_eq h hσ (d := T.α d) (by simp [hd])
        simp only [facePerm_apply T, α_α] at h₂
        rw [iterate_succ_apply', iterate_one, h₁, h₂]
      exact faceDegree_eq_four (htwo d hd) ((htwo _ (by simp [hd])).trans (by simp))
        (by simp [T.α_free])
    · obtain ⟨j, -, h₃, h₄⟩ := exists_facePerm_closureMap_true_of_label_eq_add_one h hσ hα hd
      refine faceDegree_eq_four (y := (⟨T.facePerm d, mem_univ _⟩, true)) ?_ ?_ (by simp)
      · rw [iterate_succ_apply', iterate_one,
          facePerm_closureMap_false_of_label_eq_add_one h hσ hd, hback]
      · rw [iterate_succ_apply', iterate_one, h₃, h₄]
  refine isQuadrangulation_iff.2 fun x ↦ ?_
  obtain ⟨⟨d, _⟩, hd⟩ := exists_faceOf_closureMap_false_eq h (Q.faceOf x)
  rw [← faceDegree_eq_of_faceOf_eq _ hd]
  obtain hd | hd := le_total (ℓ d) (ℓ (T.α d))
  · exact key d hd
  · rw [← faceDegree_eq_of_faceOf_eq _ (faceOf_closureMap_false_α h hσ hα d)]
    exact key _ (by simpa using hd)

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has as many faces as `T` has edges. -/
theorem faceCount_closureMap : (T.closureMap ℓ univ h).faceCount = T.edgeCount := by
  have h₁ := (isQuadrangulation_closureMap h hσ hα).edgeCount_eq
  have h₂ := T.two_mul_edgeCount
  rw [edgeCount_closureMap, Nat.card_coe_set_eq, ncard_univ] at h₁
  omega

/-- **The edges of `T` are the faces of the closed map**, when all corners are active and the labels
are constant around the vertices of `T` and change by at most `1` along its edges: the edge of a
dart `d` of `T` corresponds to the face of the arriving end `(d, false)`. -/
noncomputable def closureFaceEquiv : T.Edge ≃ (T.closureMap ℓ univ h).Face :=
  .ofBijective
    (Quotient.lift (fun d ↦ (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false))
      fun _ _ hd ↦ Perm.SameCycle.apply_eq_of_apply_eq
        (f := fun d ↦ (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false)) hd
        (faceOf_closureMap_false_α h hσ hα)) <| by
    refine Surjective.bijective_of_nat_card_le (fun f ↦ ?_) ?_
    · obtain ⟨⟨d, _⟩, hd⟩ := exists_faceOf_closureMap_false_eq h f
      exact ⟨Quotient.mk _ d, hd⟩
    · rw [natCard_edge, natCard_face, faceCount_closureMap h hσ hα]

/-- Under `closureFaceEquiv`, the edge of the dart `d` of `T` corresponds to the face of
`(d, false)`. -/
@[simp]
theorem closureFaceEquiv_edgeOf (d : D) :
    closureFaceEquiv h hσ hα (T.edgeOf d) =
      (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) := by
  rw [edgeOf_def, closureFaceEquiv, ofBijective_apply, Quotient.lift_mk]

/-- Under `closureFaceEquiv`, the face of `(d, false)` corresponds to the edge of the dart `d` of
`T`. -/
@[simp]
theorem closureFaceEquiv_symm_faceOf_false (d : D) :
    (closureFaceEquiv h hσ hα).symm ((T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false)) =
      T.edgeOf d := by
  rw [symm_apply_eq, closureFaceEquiv_edgeOf]

/-- If all corners are active and the labels are constant around the vertices and change by at most
`1` along the edges, then the arriving ends of two corners `d` and `d'` lie in the same face of the
closed map iff `d` and `d'` belong to the same edge of `T`. -/
theorem faceOf_closureMap_false_eq_iff {d d' : D} :
    (T.closureMap ℓ univ h).faceOf (⟨d, mem_univ d⟩, false) =
        (T.closureMap ℓ univ h).faceOf (⟨d', mem_univ d'⟩, false) ↔
      T.edgeOf d = T.edgeOf d' := by
  rw [← closureFaceEquiv_edgeOf h hσ hα, ← closureFaceEquiv_edgeOf h hσ hα,
    EmbeddingLike.apply_eq_iff_eq]

/-! ### Euler characteristic and planarity -/

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has the Euler characteristic of `T`. -/
theorem eulerChar_closureMap : (T.closureMap ℓ univ h).eulerChar = T.eulerChar := by
  have hE := T.two_mul_edgeCount
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_closureMap_univ,
    edgeCount_closureMap, faceCount_closureMap h hσ hα, Nat.card_coe_set_eq, ncard_univ, ← hE]
  push_cast
  ring

/-- If the labels are constant around the vertices of `T` and change by at most `1` along its edges,
then the closed map with all corners active has the genus of `T`. -/
theorem genus_closureMap : (T.closureMap ℓ univ h).genus = T.genus := by
  rw [genus_eq_toNat, eulerChar_closureMap h hσ hα, genus_eq_toNat]

/-- **The closed map is planar iff `T` is**, when all corners are active and the labels are constant
around the vertices of `T` and change by at most `1` along its edges. -/
theorem isPlanar_closureMap_iff : (T.closureMap ℓ univ h).IsPlanar ↔ T.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_closureMap_iff h, eulerChar_closureMap h hσ hα]

end Faces

/-! ### The quadrangulation of a labelled tree -/

section Tree

variable [Finite D] {r : D}

/-- **The Cori–Vauquelin–Schaeffer construction yields a planar quadrangulation.** The closure of a
labelled tree map, with all corners active, is planar and all its faces have degree `4`. -/
theorem closureMap_tree_isPlanar_isQuadrangulation (hT : T.IsLabelledTreeMap ℓ r) :
    (T.closureMap ℓ univ (T.bijective_closureRotation_tree ℓ)).IsPlanar ∧
      (T.closureMap ℓ univ (T.bijective_closureRotation_tree ℓ)).IsQuadrangulation :=
  ⟨(isPlanar_closureMap_iff _ hT.apply_σ hT.abs_apply_α_sub_le_one).2 hT.isTree.isPlanar,
    isQuadrangulation_closureMap _ hT.apply_σ hT.abs_apply_α_sub_le_one⟩

end Tree

end CombinatorialMap

end TauCeti
