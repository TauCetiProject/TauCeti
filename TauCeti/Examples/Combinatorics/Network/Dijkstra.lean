/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import TauCeti.Combinatorics.Network.WeightedDistance.Dijkstra

import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# The invariant behind Dijkstra's method on small arrow families

Three arrow families on the vertices `0`, `1` and `2` test the hypotheses of
`TauCeti.isDist_add_of_min_leaving`.

* *A negative arrow breaks it.* Arrows `0 → 1` of weight `2`, `0 → 2` of weight `3` and `2 → 1` of
  weight `-2`, with `S = {0}`. The arrow `0 → 1` minimises `d x + w e'` over the arrows leaving
  `S`, with value `2`, but the distance from `0` to `1` is `1`, along `0 → 2 → 1`.
* *A minimum at an unreachable vertex.* One arrow `1 → 2` of weight `1`, with `S = {0, 1}`. The
  vertex `1` is not reachable from `0`, so `d 1 = ⊤`, and the distance from `0` to `2` is `⊤` too.
* *The source must lie in `S`.* Arrows `0 → 1` of weight `1`, `0 → 2` and `2 → 1` of weight `5`,
  with `S = {2}`. The only arrow leaving `S` is `2 → 1`, with `d 2 + 5 = 10`, while the distance
  from `0` to `1` is `1`.
-/

public section

namespace TauCeti.Examples.Dijkstra

/-! ### A negative arrow -/

namespace Negative

/-- The arrows `0 → 1`, `0 → 2` and `2 → 1`. -/
abbrev Hom (x y : Fin 3) : Type :=
  PLift (x = 0 ∧ y ≠ 0 ∨ x = 2 ∧ y = 1)

/-- Weight `2` on `0 → 1`, `3` on `0 → 2` and `-2` on `2 → 1`. -/
def weight : Assignment Hom ℤ :=
  fun x y _ ↦ if x = 2 then -2 else if y = 1 then 2 else 3

/-- The distances from `0`. -/
def dist : Fin 3 → WithTop ℤ :=
  fun v ↦ ((![0, 1, 3] v : ℤ) : WithTop ℤ)

/-- Every walk from `0` to `v` weighs at least `0`, `1` or `3`, for `v = 0`, `1` or `2`. -/
private theorem le_walkWeight {v : Fin 3} (p : ArrowWalk Hom 0 v) :
    ![0, 1, 3] v ≤ walkWeight weight p := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    have key : ∀ x y : Fin 3, (x = 0 ∧ y ≠ 0 ∨ x = 2 ∧ y = 1) →
        ![(0 : ℤ), 1, 3] y ≤ ![0, 1, 3] x + if x = 2 then -2 else if y = 1 then 2 else 3 := by
      decide
    rw [walkWeight_cons]
    have := key x y e.down
    simp only [weight] at *
    linarith

/-- The walk `0 → 2 → 1` of weight `1`. -/
private def viaTwo : ArrowWalk Hom 0 1 :=
  ((ArrowWalk.nil 0).cons (x := 2) ⟨by decide⟩).cons (x := 1) ⟨by decide⟩

private theorem walkWeight_viaTwo : walkWeight weight viaTwo = 1 := by
  rw [viaTwo, walkWeight_cons, walkWeight_cons, walkWeight_nil]
  decide

/-- The distance from `0` to `0` is `0`. -/
private theorem isDist_zero : IsDist weight 0 0 (dist 0) := by
  have h : IsShortest weight (ArrowWalk.nil 0) := isShortest_def.2 fun q ↦ by
    simpa [walkWeight_nil] using le_walkWeight q
  simpa [walkWeight_nil, dist] using h.isDist

/-- The distance from `0` to `1` is `1`. -/
example : IsDist weight 0 1 1 :=
  isDist_coe_iff.2 ⟨viaTwo, isShortest_def.2 fun q ↦ by
    simpa [walkWeight_viaTwo] using le_walkWeight q, walkWeight_viaTwo⟩

/-- All hypotheses of `TauCeti.isDist_add_of_min_leaving` other than nonnegativity hold for
`S = {0}` and the arrow `0 → 1`, but `d 0 + 2 = 2` is not the distance from `0` to `1`. -/
theorem not_isDist_add_of_min_leaving :
    (∀ x ∈ ({0} : Set (Fin 3)), IsDist weight 0 x (dist x)) ∧
    (∀ x ∈ ({0} : Set (Fin 3)), ∀ y ∉ ({0} : Set (Fin 3)), ∀ e' : Hom x y,
      dist 0 + (weight (x := 0) (y := 1) ⟨by decide⟩ : WithTop ℤ) ≤
        dist x + (weight e' : WithTop ℤ)) ∧
    ¬IsDist weight 0 1 (dist 0 + (weight (x := 0) (y := 1) ⟨by decide⟩ : WithTop ℤ)) := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rintro x rfl
    exact isDist_zero
  · rintro x rfl y hy e'
    have key : ∀ y : Fin 3, y ≠ 0 → (2 : ℤ) ≤ if y = 1 then 2 else 3 := by decide
    simpa [dist, weight] using WithTop.coe_le_coe.2 (key y hy)
  · have := h.le_walkWeight viaTwo
    rw [walkWeight_viaTwo] at this
    simp [dist, weight] at this

end Negative

/-! ### A minimum at an unreachable vertex -/

namespace Unreachable

/-- The single arrow `1 → 2`. -/
abbrev Hom (x y : Fin 3) : Type :=
  PLift (x = 1 ∧ y = 2)

/-- Weight `1` on every arrow. -/
def weight : Assignment Hom ℤ :=
  fun _ _ _ ↦ 1

/-- Every walk from `0` stays at `0`. -/
private theorem eq_zero_of_arrowWalk {v : Fin 3} (p : ArrowWalk Hom 0 v) : v = 0 := by
  induction p with
  | nil => rfl
  | @cons x y p e ih =>
    subst ih
    exact absurd e.down.1 (by decide)

/-- With `S = {0, 1}`, `d 0 = 0` and `d 1 = ⊤`, the arrow `1 → 2` gives the distance `⊤` from `0`
to `2`. -/
example : IsDist weight 0 2 ⊤ := by
  have h := isDist_add_of_min_leaving (s := 0) (S := {0, 1}) (d := ![0, ⊤, ⊤]) (w := weight)
    (fun _ _ _ ↦ zero_le_one) (by simp) ?_ (u := 1) (v := 2) (by simp) (by decide) ⟨by decide⟩ ?_
  · simpa using h
  · rintro x (rfl | rfl)
    · refine isDist_self_iff.2 ⟨rfl, fun c ↦ ?_⟩
      exact @Quiver.Path.addWeight_nonneg _ ⟨Hom⟩ ℤ _ _ _ (fun {_ _} e ↦ weight e)
        (fun _ ↦ zero_le_one) _ _ c
    · exact isDist_top_iff.2 ⟨fun p ↦ absurd (eq_zero_of_arrowWalk p) (by decide)⟩
  · simp

end Unreachable

/-! ### The source outside `S` -/

namespace SourceOutside

/-- The arrows `0 → 1`, `0 → 2` and `2 → 1`. -/
abbrev Hom (x y : Fin 3) : Type :=
  PLift (x = 0 ∧ y ≠ 0 ∨ x = 2 ∧ y = 1)

/-- Weight `1` on `0 → 1` and `5` on the other two arrows. -/
def weight : Assignment Hom ℤ :=
  fun x y _ ↦ if x = 0 ∧ y = 1 then 1 else 5

/-- Every walk from `0` to `v` weighs at least `0`, `1` or `5`, for `v = 0`, `1` or `2`. -/
private theorem le_walkWeight {v : Fin 3} (p : ArrowWalk Hom 0 v) :
    ![0, 1, 5] v ≤ walkWeight weight p := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    have key : ∀ x y : Fin 3, (x = 0 ∧ y ≠ 0 ∨ x = 2 ∧ y = 1) →
        ![(0 : ℤ), 1, 5] y ≤ ![0, 1, 5] x + if x = 0 ∧ y = 1 then 1 else 5 := by
      decide
    rw [walkWeight_cons]
    have := key x y e.down
    simp only [weight] at *
    linarith

/-- The arrow `0 → 2`, a shortest walk of weight `5`. -/
private def toTwo : ArrowWalk Hom 0 2 :=
  (ArrowWalk.nil 0).cons (x := 2) ⟨by decide⟩

/-- The arrow `0 → 1`, a walk of weight `1`. -/
private def toOne : ArrowWalk Hom 0 1 :=
  (ArrowWalk.nil 0).cons (x := 1) ⟨by decide⟩

/-- For `S = {2}` the distances on `S` are known and `2 → 1` is the only arrow leaving `S`, but
`d 2 + 5 = 10` is not the distance from `0` to `1`. -/
theorem not_isDist_add_of_min_leaving :
    (∀ x ∈ ({2} : Set (Fin 3)), IsDist weight 0 x 5) ∧
    (∀ x ∈ ({2} : Set (Fin 3)), ∀ y ∉ ({2} : Set (Fin 3)), ∀ e' : Hom x y,
      (5 : WithTop ℤ) + (weight (x := 2) (y := 1) ⟨by decide⟩ : WithTop ℤ) ≤
        5 + (weight e' : WithTop ℤ)) ∧
    ¬IsDist weight 0 1 (5 + (weight (x := 2) (y := 1) ⟨by decide⟩ : WithTop ℤ)) := by
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rintro x rfl
    have hw : walkWeight weight toTwo = 5 := by
      rw [toTwo, walkWeight_cons, walkWeight_nil]
      decide
    exact isDist_coe_iff.2 ⟨toTwo, isShortest_def.2 fun q ↦ by
      simpa [hw] using le_walkWeight q, hw⟩
  · rintro x rfl y hy e'
    obtain ⟨h, -⟩ | ⟨-, rfl⟩ := e'.down
    · exact absurd h (by decide)
    · exact le_rfl
  · have := h.le_walkWeight toOne
    rw [toOne, walkWeight_cons, walkWeight_nil] at this
    norm_num [weight] at this

end SourceOutside

end TauCeti.Examples.Dijkstra
