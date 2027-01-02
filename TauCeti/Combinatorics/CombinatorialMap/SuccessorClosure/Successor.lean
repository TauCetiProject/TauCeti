/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Basic
public import TauCeti.Dynamics.Ergodic.InducedMap.NextVisit

/-!
# Successors of labelled corners

Let `M` be a combinatorial map with an integer label `ℓ d` on every dart `d`, and let `A` be a set
of darts, the *active* ones. A dart stands for the corner at which it starts, and the face
permutation `φ` goes from a corner to the next corner of its face. For a tree drawn in the plane,
which has one face, `φ` is the contour exploration.

The *successor* of a corner `d` is the first active corner among `φ d, φ² d, …` with label
`ℓ d - 1`, if there is one (`TauCeti.CombinatorialMap.closureSucc`). Joining every active corner to
its successor, or to an extra vertex when it has none, is the construction of
Cori–Vauquelin–Schaeffer, when all the corners of a labelled tree are active, and of
Bouttier–Di Francesco–Guitter, when the active corners are those of the white vertices of a labelled
mobile.

In both cases the labels satisfy the *unit-drop condition*
`TauCeti.CombinatorialMap.IsUnitDrop`: from an active corner to the next one, the label goes down
by at most `1`. Then labels cannot jump over a value on their way down, so

* the successor of an active corner `d` is the first active corner after `d` with any label smaller
  than `ℓ d` (`TauCeti.CombinatorialMap.IsUnitDrop.closureSucc_eq_nextVisit_lt`);
* for `j ≥ 1`, the `j`-th successor of an active corner `d` is the first active corner after `d`
  with label `ℓ d - j` (`TauCeti.CombinatorialMap.IsUnitDrop.iterate_closureSucc`);
* when the face of an active corner `d` is finite, the chain of the successors of `d` goes down to
  the minimal label `m` of the active corners of this face: the `j`-th successor exists exactly when
  `j ≤ ℓ d - m` (`TauCeti.CombinatorialMap.IsUnitDrop.iterate_closureSucc_eq_none_iff`), and the
  active corners of the face without successor are those of label `m`
  (`TauCeti.CombinatorialMap.IsUnitDrop.closureSucc_eq_none_iff_forall_le`);
* the arcs from the corners to their successors do not cross: an active corner met on the way from
  an active corner `d` to its successor has its own successor on the rest of this way
  (`TauCeti.CombinatorialMap.IsUnitDrop.closureSuccTime_iterate_add_le`), at a smaller distance
  (`TauCeti.CombinatorialMap.IsUnitDrop.closureSuccTime_iterate_lt`);
* if the label goes up by `1` from `d` to the next corner `φ d`, both active, then the successor of
  `d` is that of the successor of `φ d`
  (`TauCeti.CombinatorialMap.IsUnitDrop.exists_closureSucc_facePerm_of_label_eq_add_one`).

That the face of `d` is finite is the hypothesis `d ∈ Function.periodicPts M.facePerm`. On finitely
many darts it always holds, by `Function.Injective.mem_periodicPts`.

## Main definitions

* `TauCeti.CombinatorialMap.closureSucc`, `TauCeti.CombinatorialMap.closureSuccTime`: the successor
  of a corner, and the number of steps of `φ` that lead to it.
* `TauCeti.CombinatorialMap.IsUnitDrop`: the unit-drop condition.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, §5.4.2; pp. 31–32 of arXiv:1101.4856v2.
* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), 1045–1081, (2.2); p. 7 of arXiv:1212.5072v2.
-/

public section

open Function Set

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D)

/-! ### The successor of a corner -/

/-- The successor of the corner `d`: the first active corner among `φ d, φ² d, …` whose label is
`ℓ d - 1`, or `none` if there is no such corner. -/
noncomputable def closureSucc (d : D) : Option D :=
  nextVisit M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - 1} d

/-- The number of steps of the face permutation from the corner `d` to its successor, and `⊤` if
`d` has no successor. -/
noncomputable def closureSuccTime (d : D) : ℕ∞ :=
  positiveReturnTime M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - 1} d

/-- The successor of `d` is the next visit of the face permutation to the active corners of label
`ℓ d - 1`. -/
theorem closureSucc_def (d : D) :
    M.closureSucc ℓ A d = nextVisit M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - 1} d := (rfl)

/-- The time of the successor of `d` is the return time of the face permutation to the active
corners of label `ℓ d - 1`. -/
theorem closureSuccTime_def (d : D) :
    M.closureSuccTime ℓ A d =
      positiveReturnTime M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - 1} d := (rfl)

variable {M ℓ A} {d j : D}

/-- The corner `j` is the successor of `d` exactly when it is active with label `ℓ d - 1` and is
reached from `d` in a positive number of steps, without meeting such a corner before. -/
theorem closureSucc_eq_some_iff : M.closureSucc ℓ A d = some j ↔
    ∃ n, 0 < n ∧ M.facePerm^[n] d = j ∧ (j ∈ A ∧ ℓ j = ℓ d - 1) ∧
      ∀ i, 0 < i → i < n → ¬ (M.facePerm^[i] d ∈ A ∧ ℓ (M.facePerm^[i] d) = ℓ d - 1) := by
  rw [closureSucc_def]
  exact nextVisit_eq_some_iff

/-- The corner `d` has no successor exactly when no active corner of label `ℓ d - 1` comes after
`d` along its face. -/
theorem closureSucc_eq_none_iff : M.closureSucc ℓ A d = none ↔
    ∀ n, 0 < n → ¬ (M.facePerm^[n] d ∈ A ∧ ℓ (M.facePerm^[n] d) = ℓ d - 1) := by
  rw [closureSucc_def]
  exact nextVisit_eq_none_iff

/-- The successor of `d` is the corner reached at the time of the successor. -/
theorem closureSucc_eq_some_iff_closureSuccTime : M.closureSucc ℓ A d = some j ↔
    ∃ n : ℕ, M.closureSuccTime ℓ A d = n ∧ M.facePerm^[n] d = j := by
  rw [closureSucc_def, closureSuccTime_def]
  exact nextVisit_eq_some_iff_positiveReturnTime

/-- If the next corner `φ d` is active with label `ℓ d - 1`, then it is the successor of `d`. -/
theorem closureSucc_eq_some_facePerm (hA : M.facePerm d ∈ A) (hℓ : ℓ (M.facePerm d) = ℓ d - 1) :
    M.closureSucc ℓ A d = some (M.facePerm d) := by
  rw [closureSucc_def]
  exact nextVisit_of_apply_mem ⟨hA, hℓ⟩

/-- If the corner `φⁿ d` has the label of `d` and no active corner of label `ℓ d - 1` is met on the
way from `d` to it, then the two corners have the same successor, or both have none. -/
theorem closureSucc_iterate_facePerm {n : ℕ} (hℓ : ℓ (M.facePerm^[n] d) = ℓ d)
    (h : ∀ i, 0 < i → i < n → M.facePerm^[i] d ∈ A → ℓ (M.facePerm^[i] d) ≠ ℓ d - 1) :
    M.closureSucc ℓ A (M.facePerm^[n] d) = M.closureSucc ℓ A d := by
  rw [closureSucc_def, closureSucc_def, hℓ]
  refine nextVisit_iterate fun i hi hin ⟨hiA, hiℓ⟩ ↦ ?_
  obtain hin | rfl := hin.lt_or_eq
  · exact h i hi hin hiA hiℓ
  · omega

/-- Without active corners, there is no successor. -/
@[simp]
theorem closureSucc_empty : M.closureSucc ℓ ∅ d = none :=
  closureSucc_eq_none_iff.2 fun _ _ h ↦ h.1.elim

/-- The successor of `d` is `n` steps away exactly when an active corner of label `ℓ d - 1` is met
after `n` steps, and none before. For `n = 0` both sides are false. -/
theorem closureSuccTime_eq_coe_iff {n : ℕ} : M.closureSuccTime ℓ A d = n ↔
    (M.facePerm^[n] d ∈ A ∧ ℓ (M.facePerm^[n] d) = ℓ d - 1) ∧
      ∀ i, 0 < i → i < n → ¬ (M.facePerm^[i] d ∈ A ∧ ℓ (M.facePerm^[i] d) = ℓ d - 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have hd : ℓ d ≠ ℓ d - 1 := by omega
    simp [closureSuccTime_def, positiveReturnTime_ne_zero, hd]
  · rw [closureSuccTime_def]
    exact positiveReturnTime_eq_coe_iff hn

/-- The time of the successor is infinite exactly when there is no successor. -/
@[simp]
theorem closureSuccTime_eq_top_iff :
    M.closureSuccTime ℓ A d = ⊤ ↔ M.closureSucc ℓ A d = none := by
  rw [closureSuccTime_def, positiveReturnTime_eq_top_iff, closureSucc_def, nextVisit_eq_none_iff]

/-- The successor of a corner comes after a positive number of steps. -/
@[simp]
theorem closureSuccTime_ne_zero : M.closureSuccTime ℓ A d ≠ 0 := by
  rw [closureSuccTime_def]
  exact positiveReturnTime_ne_zero _ _ _

/-- A successor is an active corner. -/
theorem mem_of_closureSucc_eq_some (h : M.closureSucc ℓ A d = some j) : j ∈ A := by
  rw [closureSucc_def] at h
  exact (mem_of_nextVisit_eq_some h).1

/-- The label goes down by `1` from a corner to its successor. -/
theorem label_eq_of_closureSucc_eq_some (h : M.closureSucc ℓ A d = some j) : ℓ j = ℓ d - 1 := by
  rw [closureSucc_def] at h
  exact (mem_of_nextVisit_eq_some h).2

/-- A corner lies in the same face as its successor. -/
theorem faceOf_eq_of_closureSucc_eq_some (h : M.closureSucc ℓ A d = some j) :
    M.faceOf j = M.faceOf d := by
  obtain ⟨n, -, rfl, -⟩ := closureSucc_eq_some_iff.1 h
  exact M.faceOf_iterate_facePerm n d

/-- No corner is its own successor. -/
@[simp]
theorem closureSucc_ne_some_self : M.closureSucc ℓ A d ≠ some d := fun h ↦ by
  have := label_eq_of_closureSucc_eq_some h
  omega

/-- A corner `d` whose face is finite has no successor exactly when no active corner of its face has
label `ℓ d - 1`. -/
theorem closureSucc_eq_none_iff_forall_faceOf (hdφ : d ∈ periodicPts M.facePerm) :
    M.closureSucc ℓ A d = none ↔ ∀ d' ∈ A, M.faceOf d' = M.faceOf d → ℓ d' ≠ ℓ d - 1 := by
  rw [closureSucc_eq_none_iff]
  constructor
  · intro h d' hd' hf hℓ
    obtain ⟨n, hn, rfl⟩ := (M.faceOf_eq_faceOf_iff_exists_iterate hdφ).1 hf
    exact h n hn ⟨hd', hℓ⟩
  · rintro h n - ⟨hA, hℓ⟩
    exact h _ hA (M.faceOf_iterate_facePerm n d) hℓ

/-- If the labels of the active corners of the face of an active corner are bounded below, for
instance because these corners are finitely many, then one of these corners has minimal label among
them, and it has no successor. The face can be infinite. -/
theorem exists_closureSucc_eq_none (hd : d ∈ A)
    (hℓ : BddBelow (ℓ '' {x | x ∈ A ∧ M.faceOf x = M.faceOf d})) :
    ∃ d₀ ∈ A, M.faceOf d₀ = M.faceOf d ∧ (∀ x ∈ A, M.faceOf x = M.faceOf d → ℓ d₀ ≤ ℓ x) ∧
      M.closureSucc ℓ A d₀ = none := by
  obtain ⟨-, ⟨d₀, ⟨h₀, hf⟩, rfl⟩, hmin⟩ := hℓ.exists_isLeast_of_nonempty ⟨ℓ d, d, ⟨hd, rfl⟩, rfl⟩
  refine ⟨d₀, h₀, hf, fun x hx hxf ↦ hmin ⟨x, ⟨hx, hxf⟩, rfl⟩,
    Option.eq_none_iff_forall_ne_some.2 fun x hx ↦ ?_⟩
  have hle := hmin ⟨x, ⟨mem_of_closureSucc_eq_some hx,
    (faceOf_eq_of_closureSucc_eq_some hx).trans hf⟩, rfl⟩
  have := label_eq_of_closureSucc_eq_some hx
  omega

/-- The successor of a corner whose face is finite, when there is one, is met before the face
permutation comes back to the corner. -/
theorem closureSuccTime_lt_faceDegree {n : ℕ} (hdφ : d ∈ periodicPts M.facePerm)
    (h : M.closureSuccTime ℓ A d = n) : n < M.faceDegree d := by
  rw [faceDegree_def]
  exact positiveReturnTime_lt_minimalPeriod hdφ (fun hd ↦ by have := hd.2; omega)
    (closureSuccTime_def M ℓ A d ▸ h)

/-! ### The unit-drop condition -/

variable (M ℓ A) in
/-- The *unit-drop condition*: the label goes down by at most `1` from an active corner to the next
active corner of its face. -/
def IsUnitDrop : Prop :=
  ∀ d ∈ A, ∀ d', nextVisit M.facePerm A d = some d' → ℓ d - 1 ≤ ℓ d'

/-- The unit-drop condition compares the labels of consecutive active corners. -/
theorem isUnitDrop_iff : M.IsUnitDrop ℓ A ↔
    ∀ d ∈ A, ∀ d', nextVisit M.facePerm A d = some d' → ℓ d - 1 ≤ ℓ d' := Iff.rfl

/-- When all corners are active, the unit-drop condition compares each corner with the next one. -/
@[simp]
theorem isUnitDrop_univ_iff : M.IsUnitDrop ℓ univ ↔ ∀ d, ℓ d - 1 ≤ ℓ (M.σ (M.α d)) := by
  simp [isUnitDrop_iff]

/-- Without active corners, the unit-drop condition is vacuous. -/
@[simp]
theorem isUnitDrop_empty : M.IsUnitDrop ℓ ∅ :=
  isUnitDrop_iff.2 fun _ h ↦ h.elim

/-- If the labels are constant around the vertices and change by at most `1` along the edges, then
the unit-drop condition holds with all corners active. This applies to labelled trees. -/
theorem isUnitDrop_univ_of_abs_sub_le_one (hσ : ∀ d, ℓ (M.σ d) = ℓ d)
    (hα : ∀ d, |ℓ (M.α d) - ℓ d| ≤ 1) : M.IsUnitDrop ℓ univ :=
  isUnitDrop_univ_iff.2 fun d ↦ by
    have := abs_le.1 (hα d)
    rw [hσ]
    omega

namespace IsUnitDrop

/-- Under the unit-drop condition, the labels of the active corners take every intermediate value on
their way down from an active corner to a later one. -/
theorem exists_iterate_label_eq (h : M.IsUnitDrop ℓ A) {n : ℕ} {m : ℤ} (hd : d ∈ A)
    (hn : M.facePerm^[n] d ∈ A) (hnm : ℓ (M.facePerm^[n] d) ≤ m) (hm : m ≤ ℓ d) :
    ∃ k ≤ n, M.facePerm^[k] d ∈ A ∧ ℓ (M.facePerm^[k] d) = m := by
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    obtain hlt | rfl := hm.lt_or_eq
    · have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0
        exact absurd hnm (not_le.2 hlt)
      -- the next active corner after `d`
      obtain ⟨a, ha⟩ : ∃ a, nextVisit M.facePerm A d = some a :=
        Option.ne_none_iff_exists'.1 fun h0 ↦ nextVisit_eq_none_iff.1 h0 n hpos hn
      obtain ⟨r, hr, rfl, hrA, hrlt⟩ := nextVisit_eq_some_iff.1 ha
      have hrn : r ≤ n := not_lt.1 fun hnr ↦ hrlt n hpos hnr hn
      have hdrop := isUnitDrop_iff.1 h d hd _ ha
      have hsplit : M.facePerm^[n - r] (M.facePerm^[r] d) = M.facePerm^[n] d := by
        rw [← iterate_add_apply, Nat.sub_add_cancel hrn]
      obtain ⟨k, hk, hkA, hkm⟩ := ih (n - r) (by omega) hrA (by rwa [hsplit])
        (by rwa [hsplit]) (by omega)
      rw [← iterate_add_apply] at hkA hkm
      exact ⟨k + r, by omega, hkA, hkm⟩
    · exact ⟨0, n.zero_le, hd, rfl⟩

/-- If an active corner of label at most `m < ℓ d` comes `n` steps after the active corner `d`, then
an active corner of label `m` comes at some positive time at most `n`. -/
private theorem exists_pos_iterate_label_eq (h : M.IsUnitDrop ℓ A) {n : ℕ} {m : ℤ} (hd : d ∈ A)
    (hn : M.facePerm^[n] d ∈ A) (hnm : ℓ (M.facePerm^[n] d) ≤ m) (hm : m < ℓ d) :
    ∃ k, 0 < k ∧ k ≤ n ∧ M.facePerm^[k] d ∈ A ∧ ℓ (M.facePerm^[k] d) = m := by
  obtain ⟨k, hk, hkA, hkm⟩ := h.exists_iterate_label_eq hd hn hnm hm.le
  have hk0 : k ≠ 0 := fun h0 ↦ hm.ne' (by rw [← hkm, h0, iterate_zero_apply])
  exact ⟨k, Nat.pos_of_ne_zero hk0, hk, hkA, hkm⟩

/-- **The successor is the first smaller label.** Under the unit-drop condition, the successor of an
active corner `d` is the first active corner after `d` with a label smaller than `ℓ d`. -/
theorem closureSucc_eq_nextVisit_lt (h : M.IsUnitDrop ℓ A) (hd : d ∈ A) :
    M.closureSucc ℓ A d = nextVisit M.facePerm {x | x ∈ A ∧ ℓ x < ℓ d} d := by
  refine nextVisit_eq_of_subset (fun x hx ↦ ⟨hx.1, by have := hx.2; omega⟩) fun y hy ↦ ?_
  obtain ⟨n, hn, rfl, ⟨hA, hlt⟩, hfirst⟩ := nextVisit_eq_some_iff.1 hy
  obtain ⟨k, hk, hkn, hkA, hkm⟩ :=
    h.exists_pos_iterate_label_eq (m := ℓ d - 1) hd hA (by omega) (by omega)
  obtain hlt' | rfl := hkn.lt_or_eq
  · exact absurd ⟨hkA, by omega⟩ (hfirst k hk hlt')
  · exact ⟨hkA, hkm⟩

/-- **The iterated successors.** Under the unit-drop condition, the `(j + 1)`-st successor of an
active corner `d` is the first active corner after `d` with label `ℓ d - (j + 1)`, and there is no
`(j + 1)`-st successor when there is no such corner. -/
theorem iterate_closureSucc (h : M.IsUnitDrop ℓ A) (hd : d ∈ A) (j : ℕ) :
    (flip bind (M.closureSucc ℓ A))^[j + 1] (some d) =
      nextVisit M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - (j + 1)} d := by
  induction j with
  | zero => simp [flip, closureSucc_def]
  | succ j ih =>
    rw [iterate_succ_apply', ih, flip, Option.bind_eq_bind]
    push_cast
    cases hj : nextVisit M.facePerm {x | x ∈ A ∧ ℓ x = ℓ d - (j + 1)} d with
    | none =>
      refine (nextVisit_eq_none_iff.2 fun n _ hx ↦ ?_).symm
      obtain ⟨k, hk, -, hkA, hkm⟩ := h.exists_pos_iterate_label_eq (m := ℓ d - (j + 1)) hd hx.1
        (by have := hx.2; omega) (by omega)
      exact nextVisit_eq_none_iff.1 hj k hk ⟨hkA, hkm⟩
    | some e =>
      obtain ⟨n, hn, rfl, ⟨hA, hℓ⟩, hfirst⟩ := nextVisit_eq_some_iff.1 hj
      -- a label `ℓ d - (j + 2)` before time `n` would come after a label `ℓ d - (j + 1)`
      have hnot (i : ℕ) (_ : 0 < i) (hin : i ≤ n) :
          M.facePerm^[i] d ∉ {x | x ∈ A ∧ ℓ x = ℓ d - (j + 1 + 1)} := by
        rintro ⟨hiA, hiℓ⟩
        obtain ⟨k, hk, hki, hkA, hkm⟩ := h.exists_pos_iterate_label_eq (m := ℓ d - (j + 1)) hd hiA
          (by omega) (by omega)
        obtain hkn | rfl := (hki.trans hin).lt_or_eq
        · exact hfirst k hk hkn ⟨hkA, hkm⟩
        · obtain rfl := le_antisymm hin hki
          omega
      have hlabel : ℓ (M.facePerm^[n] d) - 1 = ℓ d - (j + 1 + 1) := by omega
      rw [Option.bind_some, closureSucc_def, hlabel, nextVisit_iterate hnot]

/-- **The arcs do not cross.** Under the unit-drop condition, let `e = φⁱ d` be an active corner met
before the successor of the active corner `d`; `i = 0` is allowed. Then the successor of `e` comes
no later than the successor of `d`. When `d` has no successor, the right-hand side is `⊤` and the
inequality says nothing. -/
theorem closureSuccTime_iterate_add_le (h : M.IsUnitDrop ℓ A) {i : ℕ} (hd : d ∈ A)
    (hi : (i : ℕ∞) < M.closureSuccTime ℓ A d) (he : M.facePerm^[i] d ∈ A) :
    M.closureSuccTime ℓ A (M.facePerm^[i] d) + i ≤ M.closureSuccTime ℓ A d := by
  cases ht : M.closureSuccTime ℓ A d with
  | top => exact le_top
  | coe n =>
    rw [ht, Nat.cast_lt] at hi
    obtain ⟨⟨hA, hℓ⟩, hfirst⟩ := closureSuccTime_eq_coe_iff.1 ht
    -- the label of `e` is at least `ℓ d`, since the label `ℓ d - 1` has not been met
    have hle : ℓ d ≤ ℓ (M.facePerm^[i] d) := by
      by_contra! hlt
      obtain ⟨k, hk, hki, hkA, hkm⟩ :=
        h.exists_pos_iterate_label_eq (m := ℓ d - 1) hd he (by omega) (by omega)
      exact hfirst k hk (by omega) ⟨hkA, hkm⟩
    have hsplit : M.facePerm^[n - i] (M.facePerm^[i] d) = M.facePerm^[n] d := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hi.le]
    obtain ⟨k, hk, hkn, hkA, hkℓ⟩ := h.exists_pos_iterate_label_eq
      (m := ℓ (M.facePerm^[i] d) - 1) he (n := n - i) (by rwa [hsplit]) (by rw [hsplit]; omega)
      (by omega)
    calc M.closureSuccTime ℓ A (M.facePerm^[i] d) + i ≤ k + i := by
          gcongr
          rw [closureSuccTime_def]
          exact positiveReturnTime_le_of_mem hk ⟨hkA, hkℓ⟩
      _ ≤ n := by exact_mod_cast (by omega : k + i ≤ n)

/-- Under the unit-drop condition, let the active corner `d` have a successor, and let `φⁱ d`, with
`i > 0`, be an active corner met on the way to it, other than the successor itself. Then `φⁱ d` is
closer to its own successor than `d`. -/
theorem closureSuccTime_iterate_lt (h : M.IsUnitDrop ℓ A) {i : ℕ} (hi₀ : 0 < i) (hd : d ∈ A)
    (hdj : M.closureSucc ℓ A d = some j) (hi : (i : ℕ∞) ≤ M.closureSuccTime ℓ A d)
    (he : M.facePerm^[i] d ∈ A) (hℓ : ℓ (M.facePerm^[i] d) ≠ ℓ d - 1) :
    M.closureSuccTime ℓ A (M.facePerm^[i] d) < M.closureSuccTime ℓ A d := by
  obtain ⟨n, hn, -⟩ := closureSucc_eq_some_iff_closureSuccTime.1 hdj
  have hne : (i : ℕ∞) ≠ M.closureSuccTime ℓ A d := fun hin ↦
    hℓ (closureSuccTime_eq_coe_iff.1 hin.symm).1.2
  have hle := h.closureSuccTime_iterate_add_le hd (hi.lt_of_ne hne) he
  rw [hn] at hle ⊢
  cases ht : M.closureSuccTime ℓ A (M.facePerm^[i] d) with
  | top => simp [ht] at hle
  | coe t =>
    rw [ht] at hle
    norm_cast at hle ⊢
    omega

/-- Under the unit-drop condition, let the label go up by `1` from the active corner `d` to the next
corner `φ d`, which is active. If `d` has the successor `j`, then `φ d` has a successor `k`, and `j`
is the successor of `k`. Both `φ d` and `k` are closer to their successors than `d`. -/
theorem exists_closureSucc_facePerm_of_label_eq_add_one (h : M.IsUnitDrop ℓ A) (hd : d ∈ A)
    (hφ : M.facePerm d ∈ A) (hℓ : ℓ (M.facePerm d) = ℓ d + 1)
    (hdj : M.closureSucc ℓ A d = some j) :
    ∃ k, M.closureSucc ℓ A (M.facePerm d) = some k ∧ M.closureSucc ℓ A k = some j ∧
      M.closureSuccTime ℓ A (M.facePerm d) < M.closureSuccTime ℓ A d ∧
      M.closureSuccTime ℓ A k < M.closureSuccTime ℓ A d := by
  -- The corner `j` is the first active corner after `φ d` with a label smaller by `2`.
  have h₂ := h.iterate_closureSucc hφ 1
  have hj : nextVisit M.facePerm {y | y ∈ A ∧ ℓ y = ℓ (M.facePerm d) - ((1 : ℕ) + 1)}
      (M.facePerm d) = some j := by
    rw [← hdj, closureSucc_def, show ℓ (M.facePerm d) - ((1 : ℕ) + 1) = ℓ d - 1 by push_cast; omega]
    exact nextVisit_apply_of_apply_notMem fun hmem ↦ by have := hmem.2; omega
  rw [hj] at h₂
  obtain ⟨k, hk, hkj⟩ : ∃ k, M.closureSucc ℓ A (M.facePerm d) = some k ∧
      M.closureSucc ℓ A k = some j := by
    simpa [flip, Option.bind_eq_some_iff] using h₂
  have hone : ((1 : ℕ) : ℕ∞) ≤ M.closureSuccTime ℓ A d :=
    mod_cast Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 closureSuccTime_ne_zero)
  have hlt := h.closureSuccTime_iterate_lt one_pos hd hdj hone hφ (by rw [iterate_one]; omega)
  rw [iterate_one] at hlt
  obtain ⟨t, ht, rfl⟩ := closureSucc_eq_some_iff_closureSuccTime.1 hk
  refine ⟨_, hk, hkj, hlt, ?_⟩
  have hkℓ := label_eq_of_closureSucc_eq_some hk
  rw [← iterate_succ_apply] at hk hkℓ ⊢
  refine h.closureSuccTime_iterate_lt t.succ_pos hd hdj ?_ (mem_of_closureSucc_eq_some hk)
    (by omega)
  rw [ht] at hlt
  exact_mod_cast Order.add_one_le_of_lt hlt

/-- **The length of the chain of successors.** Under the unit-drop condition, an active corner `d`
whose face is finite has no `j`-th successor exactly when every active corner of its face has a
label greater than `ℓ d - j`. The `0`-th successor is `d` itself. -/
theorem iterate_closureSucc_eq_none_iff (h : M.IsUnitDrop ℓ A) (hd : d ∈ A)
    (hdφ : d ∈ periodicPts M.facePerm) (j : ℕ) :
    (flip bind (M.closureSucc ℓ A))^[j] (some d) = none ↔
      ∀ d' ∈ A, M.faceOf d' = M.faceOf d → ℓ d - j < ℓ d' := by
  cases j with
  | zero => simpa using ⟨d, hd, rfl, le_rfl⟩
  | succ j =>
    rw [h.iterate_closureSucc hd, nextVisit_eq_none_iff]
    push_cast
    refine ⟨fun hnone d' hd' hf ↦ ?_, fun hlt n _ hn ↦ ?_⟩
    · by_contra! hle
      obtain ⟨n, -, rfl⟩ := (M.faceOf_eq_faceOf_iff_exists_iterate hdφ).1 hf
      obtain ⟨k, hk, -, hkA, hkm⟩ := h.exists_pos_iterate_label_eq hd hd' hle (by omega)
      exact hnone k hk ⟨hkA, hkm⟩
    · exact (hlt _ hn.1 (M.faceOf_iterate_facePerm n d)).ne' hn.2

/-- Under the unit-drop condition, an active corner whose face is finite has no successor exactly
when its label is minimal among the active corners of its face. -/
theorem closureSucc_eq_none_iff_forall_le (h : M.IsUnitDrop ℓ A) (hd : d ∈ A)
    (hdφ : d ∈ periodicPts M.facePerm) :
    M.closureSucc ℓ A d = none ↔ ∀ d' ∈ A, M.faceOf d' = M.faceOf d → ℓ d ≤ ℓ d' := by
  simpa [flip, Int.sub_one_lt_iff] using h.iterate_closureSucc_eq_none_iff hd hdφ 1

end IsUnitDrop

end CombinatorialMap

end TauCeti
