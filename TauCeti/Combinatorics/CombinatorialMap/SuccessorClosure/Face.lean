/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure
import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Distance
import TauCeti.Dynamics.Ergodic.InducedMap.Perm

/-!
# The faces of the closure of labelled corners

Let `T` be a combinatorial map with face permutation `φ`, with an integer label on every dart and a
set `A` of active darts that lie in finite faces, and suppose that the unit-drop condition
`TauCeti.CombinatorialMap.IsUnitDrop` holds: along a face, the label goes down by at most `1` from
an active corner to the next one. The closed map `TauCeti.CombinatorialMap.closureMap` has one edge
for every active corner `d`, with the ends `(d, true)` at the corner `d` and `(d, false)` at the
successor of `d`, or at an extra vertex if `d` has no successor. This file describes the boundaries
of its faces. The statements on the degrees of the faces also suppose that `A` is finite.

If `A` is finite, then every face contains an arriving end
(`TauCeti.CombinatorialMap.exists_faceOf_closureMap_false_eq`), so a face is described by the
arriving ends on its boundary, in their cyclic order. Let `d` and `σ d` be active corners, and let
`y` be the active corner that comes just before `σ d` along its face in `T`. Then the next arriving
end after `(d, false)` is `(y, false)`. The darts between them are the departing ends at the corner
`σ d`, at its successor, at the successor of this one, and so on, down to the label of `y`. There
are none when the label of `y` is greater than that of `σ d`.

So if `A` is finite and `g` is a permutation of the active corners that sends every `d` to this `y`,
then the faces of the closed map are the cycles of `g`. When the labels are constant around the
vertices, a face has as many departing ends as arriving ends, because the labels go up by `1` after
an arriving end and down by `1` after a departing end. So the degree of a face is twice the length
of the cycle of `g`.

When all corners are active, `g` is the edge involution of `T`, so the closed map has one face for
each edge of `T`, and these faces are quadrangles if the labels are constant around the vertices of
`T`. When the white corners of a map with coloured vertices are active, the cycles of `g` are the
black vertices.

## Main statements

* `TauCeti.CombinatorialMap.IsUnitDrop.exists_facePerm_closureMap_true`: the dart after a departing
  end on the boundary of a face of the closed map, when it is again a departing end, with the bound
  on the labels that is needed to apply the statement again.
* `TauCeti.CombinatorialMap.IsUnitDrop.nextVisit_facePerm_closureMap_false`: the next arriving end
  on the boundary of a face of the closed map.
* `TauCeti.CombinatorialMap.IsUnitDrop.faceOf_closureMap_false_eq_iff_sameCycle`: two arriving ends
  lie in the same face iff their corners lie in the same cycle of `g`.
* `TauCeti.CombinatorialMap.IsUnitDrop.faceDegree_closureMap`: if the labels are constant around the
  vertices, then the degree of a face is twice its number of arriving ends.
* `TauCeti.CombinatorialMap.IsUnitDrop.faceDegree_closureMap_false`: if the labels are constant
  around the vertices, then the degree of a face is twice the length of a cycle of `g`.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, Lemma 5.4; pp. 32–33 of arXiv:1101.4856v2, for the case where all
  corners of a tree are active.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

namespace IsUnitDrop

variable {D : Type*} {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}
  (hT : T.IsUnitDrop ℓ A) (h : Bijective (T.closureRotation ℓ A))
include hT

/-! ### The next arriving end -/

/-- Let `y` and `z = φⁿ y`, `n > 0`, be active corners on a finite face such that the label of `y`
is smaller than that of `z`, and the labels of the active corners strictly between them are greater
than that of `z`. Then `z` has a successor `j`, and the boundary of a face of the closed map leads
from `(z, true)` to `(j, true)`. Moreover `j = φᵐ y` for some `m > n`, and the labels of the active
corners strictly between `y` and `j` are greater than that of `j`, so the statement can be applied
again to `y` and `j` if the label of `y` is smaller than that of `j`. -/
theorem exists_facePerm_closureMap_true {y z : A} {n : ℕ}
    (hyφ : (y : D) ∈ periodicPts T.facePerm) (hn : 0 < n) (hyz : T.facePerm^[n] y = z)
    (hℓ : ℓ y < ℓ z)
    (hlt : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ z < ℓ (T.facePerm^[k] y)) :
    ∃ j : A, T.closureSucc ℓ A z = some (j : D) ∧
      (T.closureMap ℓ A h).facePerm (z, true) = (j, true) ∧
      ∃ m, n < m ∧ T.facePerm^[m] y = j ∧
        ∀ k, 0 < k → k < m → T.facePerm^[k] y ∈ A → ℓ j < ℓ (T.facePerm^[k] y) := by
  have hzφ : (z : D) ∈ periodicPts T.facePerm :=
    hyz ▸ (bijOn_periodicPts (f := T.facePerm)).mapsTo.iterate n hyφ
  have hf : T.faceOf (y : D) = T.faceOf z := by rw [← hyz, faceOf_iterate_facePerm]
  obtain ⟨j, hj⟩ : ∃ j, T.closureSucc ℓ A z = some j :=
    Option.ne_none_iff_exists'.1 fun hnone ↦ hℓ.not_ge <|
      (hT.closureSucc_eq_none_iff_forall_le z.property hzφ).1 hnone y y.property hf
  have hjA := mem_of_closureSucc_eq_some hj
  have hℓj := label_eq_of_closureSucc_eq_some hj
  refine ⟨⟨j, hjA⟩, hj, ?_, ?_⟩
  · rw [facePerm_closureMap_apply, Bool.not_true,
      closureRotation_false_of_closureSucc_eq_some T ℓ A hj]
    refine hT.closureTarget_of_iterate_facePerm_eq hjA (fun _ ↦ hzφ) hn hyz y.property
      (by omega) fun k hk hkn hkA ↦ ?_
    have := hlt k hk hkn hkA
    omega
  -- By the unit-drop condition, `j` is the first active corner after `z` with a smaller label.
  obtain ⟨t, ht, htj, -, hfirst⟩ :=
    nextVisit_eq_some_iff.1 ((hT.closureSucc_eq_nextVisit_lt z.property).symm.trans hj)
  refine ⟨t + n, by omega, by rw [iterate_add_apply, hyz, htj], fun k hk hkt hkA ↦ ?_⟩
  simp only
  obtain hkn | rfl | hkn := lt_trichotomy k n
  · have := hlt k hk hkn hkA
    omega
  · rw [hyz]
    omega
  · by_contra! hle
    have hk' : T.facePerm^[k - n] z = T.facePerm^[k] y := by
      rw [← hyz, ← iterate_add_apply, Nat.sub_add_cancel hkn.le]
    exact hfirst (k - n) (by omega) (by omega) (hk'.symm ▸ ⟨hkA, by omega⟩)

/-- Let `y` and `z = φⁿ y`, `n > 0`, be active corners on a finite face such that the label of `y`
is at most that of `z`, and the labels of the active corners strictly between them are greater than
that of `z`. Then the next arriving end after the departing end `(z, true)` on the boundary of a
face of the closed map is `(y, false)`. The darts between them are the departing ends of the
iterated successors of `z`, down to the label of `y`. -/
private theorem nextVisit_facePerm_closureMap_true {y z : A} {n : ℕ}
    (hyφ : (y : D) ∈ periodicPts T.facePerm) (hn : 0 < n) (hyz : T.facePerm^[n] y = z)
    (hℓ : ℓ y ≤ ℓ z)
    (hlt : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ z < ℓ (T.facePerm^[k] y)) :
    nextVisit (T.closureMap ℓ A h).facePerm {p | p.2 = false} (z, true) = some (y, false) := by
  obtain ⟨m, hm⟩ := Int.le.dest hℓ
  induction m generalizing z n with
  | zero =>
    have hstep : (T.closureMap ℓ A h).facePerm (z, true) = (y, false) := by
      rw [facePerm_closureMap_apply, Bool.not_true]
      exact hT.closureRotation_false_of_iterate_facePerm_eq hn hyz (by omega) hlt
    rw [← hstep]
    exact nextVisit_of_apply_mem (by simp [hstep])
  | succ m ih =>
    obtain ⟨j, hj, hstep, t, ht, hyj, hltj⟩ :=
      hT.exists_facePerm_closureMap_true h hyφ hn hyz (by omega) hlt
    have hℓj := label_eq_of_closureSucc_eq_some hj
    have hnext := nextVisit_iterate (T := (T.closureMap ℓ A h).facePerm)
      (A := {p | p.2 = false}) (x := (z, true)) (n := 1) fun i hi hi1 ↦ by
        rw [Nat.le_antisymm hi1 hi, iterate_one, hstep]
        simp
    rw [← hnext, iterate_one, hstep]
    exact ih (by omega) hyj (by omega) hltj (by push_cast at hm; omega)

/-- **The next arriving end on a face.** Suppose that the unit-drop condition holds. Let `d` be an
active corner such that `σ d` is active, and let `y` be the active corner that comes just before
`σ d` along its face in `T`, which is finite. Then, on the boundary of a face of the closed map, the
next arriving end after `(d, false)` is `(y, false)`. -/
theorem nextVisit_facePerm_closureMap_false {d y : A} (hyφ : (y : D) ∈ periodicPts T.facePerm)
    (hy : nextVisit T.facePerm A y = some (T.σ d)) :
    nextVisit (T.closureMap ℓ A h).facePerm {p | p.2 = false} (d, false) = some (y, false) := by
  have hσ : T.σ d ∈ A := mem_of_nextVisit_eq_some hy
  have hdrop := isUnitDrop_iff.1 hT y y.property _ hy
  obtain ⟨n, hn, hyn, -, hno⟩ := nextVisit_eq_some_iff.1 hy
  have hrot := facePerm_closureMap_apply T ℓ A h d false
  rw [Bool.not_false, closureRotation_true_of_mem T ℓ A hσ] at hrot
  obtain hlt | hle := lt_or_ge (ℓ (T.σ d)) (ℓ y)
  · -- The corner `σ d` is the successor of `y`, and `y` is the last corner with this successor.
    have hs : T.closureSucc ℓ A y = some (T.σ d) :=
      closureSucc_eq_some_iff.2 ⟨n, hn, hyn, ⟨hσ, by omega⟩, fun i hi hin hiA ↦ hno i hi hin hiA.1⟩
    rw [closureTarget_of_closureSucc_eq_some hσ hn hyn hs fun k hk hkn hkS ↦ hno k hk hkn ?_]
      at hrot
    · rw [← hrot]
      exact nextVisit_of_apply_mem (by simp [hrot])
    · obtain hkj | hkA := (T.mem_closureCornerSet_iff ℓ A).1 hkS
      · exact hkj ▸ hσ
      · exact hkA.1
  · rw [hT.closureTarget_of_iterate_facePerm_eq hσ (absurd rfl) hn hyn y.property hle
      fun k hk hkn hkA ↦ absurd hkA (hno k hk hkn)] at hrot
    rw [← hT.nextVisit_facePerm_closureMap_true h (z := ⟨T.σ d, hσ⟩) hyφ hn hyn hle
      fun k hk hkn hkA ↦ absurd hkA (hno k hk hkn), ← hrot]
    refine (nextVisit_iterate (n := 1) fun i hi hi1 ↦ ?_).symm
    rw [Nat.le_antisymm hi1 hi, iterate_one, hrot]
    simp

/-! ### The faces as cycles -/

/-- Let `g` be a permutation of the active corners such that the next active corner after `g d`
along its face in `T` is `σ d`. Then `g` presents the first return of the face permutation of the
closed map to the arriving ends. -/
private theorem semiconj_inducedMap_facePerm_closureMap (hφ : A ⊆ periodicPts T.facePerm)
    {g : Perm A} (hg : ∀ d : A, nextVisit T.facePerm A (g d) = some (T.σ d)) :
    Semiconj (fun d : A ↦ (d, false)) g
      (inducedMap (T.closureMap ℓ A h).facePerm {p | p.2 = false}) := fun d ↦
  (inducedMap_eq_of_nextVisit_eq_some
    (hT.nextVisit_facePerm_closureMap_false h (hφ (g d).property) (hg d))).symm

/-- **The faces of the closed map are cycles of active corners.** Suppose that the unit-drop
condition holds and that the faces of the active corners are finite. Let `g` be a permutation of the
active corners such that the next active corner after `g d` along its face in `T` is `σ d`. Then the
arriving ends of two active corners lie in the same face of the closed map iff the two corners lie
in the same cycle of `g`. -/
theorem faceOf_closureMap_false_eq_iff_sameCycle (hφ : A ⊆ periodicPts T.facePerm)
    {g : Perm A} (hg : ∀ d : A, nextVisit T.facePerm A (g d) = some (T.σ d)) {d d' : A} :
    (T.closureMap ℓ A h).faceOf (d, false) = (T.closureMap ℓ A h).faceOf (d', false) ↔
      g.SameCycle d d' := by
  rw [faceOf_eq_faceOf_iff]
  exact ((hT.semiconj_inducedMap_facePerm_closureMap h hφ hg).sameCycle_iff_of_inducedMap
    (Prod.mk_left_injective false) (by ext ⟨d, _ | _⟩ <;> simp)).symm

/-! ### The degrees of the faces -/

/-- **The degree of a face of the closed map** is twice its number of arriving ends, if there are
finitely many active corners, their faces are finite, the unit-drop condition holds and
`ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. So a face has as many departing ends as arriving
ends. -/
theorem faceDegree_closureMap [Finite A] (hφ : A ⊆ periodicPts T.facePerm)
    (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d) (p : A × Bool) :
    (T.closureMap ℓ A h).faceDegree p =
      2 * {d : A | (T.closureMap ℓ A h).faceOf (d, false) =
        (T.closureMap ℓ A h).faceOf p}.ncard := by
  classical
  have := Fintype.ofFinite A
  set Q := T.closureMap ℓ A h
  let S (b : Bool) : Finset A := {d | Q.faceOf (d, b) = Q.faceOf p}
  have hF : Finset.univ.filter (fun q ↦ Q.faceOf q = Q.faceOf p) =
      (S true).map (.sectL A true) ∪ (S false).map (.sectL A false) := by
    ext ⟨d, _ | _⟩ <;> simp [S]
  have hdisj : Disjoint ((S true).map (.sectL A true)) ((S false).map (.sectL A false)) := by
    simp [Finset.disjoint_left]
  -- The labels go up by `1` after an arriving end and down by `1` after a departing end.
  have hsum : ∑ q with Q.faceOf q = Q.faceOf p, closureLabel ℓ (Q.α q) =
      ∑ q with Q.faceOf q = Q.faceOf p, closureLabel ℓ q :=
    Finset.sum_equiv Q.facePerm (by simp) fun q _ ↦ by
      rw [facePerm_apply, closureMap_σ_apply, hT.closureLabel_closureRotation hφ hℓ]
  rw [hF, Finset.sum_union hdisj, Finset.sum_union hdisj] at hsum
  have hcard : (S true).card = (S false).card := by
    simp [Q, Finset.sum_sub_distrib] at hsum
    omega
  have hS : {d : A | Q.faceOf (d, false) = Q.faceOf p}.ncard = (S false).card := by
    rw [← ncard_coe_finset]
    simp [S]
  have hQ : Q.faceDegree p = (Finset.univ.filter fun q ↦ Q.faceOf q = Q.faceOf p).card := by
    rw [← Q.ncard_preimage_faceOf, ← ncard_coe_finset]
    congr 1
    ext
    simp
  rw [hS, hQ]
  simp only [hF, Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard, two_mul]

/-- Suppose that there are finitely many active corners, that their faces are finite, that the
unit-drop condition holds and that `ℓ (σ d) = ℓ d` whenever `d` and `σ d` are active. Let `g` be a
permutation of the active corners such that the next active corner after `g d` along its face in `T`
is `σ d`. Then the degree of the face of the arriving end `(d, false)` in the closed map is twice
the length of the cycle of `d` under `g`. -/
theorem faceDegree_closureMap_false [Finite A] (hφ : A ⊆ periodicPts T.facePerm)
    (hℓ : ∀ d ∈ A, T.σ d ∈ A → ℓ (T.σ d) = ℓ d)
    {g : Perm A} (hg : ∀ d : A, nextVisit T.facePerm A (g d) = some (T.σ d)) (d : A) :
    (T.closureMap ℓ A h).faceDegree (d, false) = 2 * minimalPeriod g d := by
  rw [hT.faceDegree_closureMap h hφ hℓ, ← Perm.ncard_setOf_sameCycle]
  congr 3 with d'
  rw [hT.faceOf_closureMap_false_eq_iff_sameCycle h hφ hg, Perm.sameCycle_comm]

end IsUnitDrop

end CombinatorialMap

end TauCeti
