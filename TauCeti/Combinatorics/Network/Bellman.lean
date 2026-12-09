/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.WeightedDistance

import Mathlib.Data.Fintype.EquivFin

/-!
# The Bellman equations

For a weight `w : TauCeti.Assignment Q R` on the arrows of an arrow family `Q` and a source `s`,
a function `y : V → WithTop R` solves the Bellman equations at `s` when `y s = 0` and, at every
other vertex `v`, `y v` is the least of the values `y u + w e` over the arrows `e` from `u` to
`v`, and `⊤` when there is no such arrow or all of these values are `⊤`. These are the min-plus
equations of shortest walks: the distances from `s` satisfy them, and under a condition on closed
walks they are the only solution.

The equations are stated without any infimum. The minimum at `v ≠ s` is expressed by two
conditions: `y v ≤ y u + w e` for every arrow `e` from `u` to `v`, and either `y v = ⊤` or
`y v = y u + w e` for some such arrow. The source is excluded, so that a closed walk through `s`
does not enter its equation.

The distances solve the equations whenever they exist. Conversely, a solution is bounded above by
the weight of every walk from `s` as soon as the closed walks at `s` have nonnegative weight, so
the distances are the greatest solution. If every closed walk of positive length has positive
weight and the vertices are finitely many, the solution is unique: following arrows at which the
equation is tight backwards from a vertex of finite value reaches `s`, because a closed walk of
tight arrows would have weight zero. Closed walks of weight zero do break uniqueness, and so do
infinitely many vertices.

## Main definitions

* `TauCeti.IsBellman w s y`: `y` solves the Bellman equations of `w` at the source `s`.

## Main results

* `TauCeti.isBellman_of_isDist`: the distances from `s`, when they exist, solve the Bellman
  equations.
* `TauCeti.IsBellman.le_walkWeight`: if the closed walks at `s` have nonnegative weight, a
  solution is at most the weight of every walk from `s`.
* `TauCeti.isGreatest_isBellman`: the distances from `s` are the greatest solution.
* `TauCeti.IsBellman.isDist` and `TauCeti.IsBellman.unique`: on finitely many vertices, if every
  closed walk of positive length has positive weight, a solution is the distance from `s`, so
  there is only one.

## References

* [Bellman1958] R. Bellman, *On a routing problem*, Quarterly of Applied Mathematics 16 (1958),
  87–90.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {R : Type*}

/-- The Bellman equations of the weight `w` at the source `s` for a function `y` with values in
`WithTop R`: `y s = 0` and, for every `v ≠ s`, `y v` is the least of the values `y u + w e` over
the arrows `e` from `u` to `v`, and `⊤` when there is no such arrow or all of these values are
`⊤`. -/
def IsBellman [Zero R] [Add R] [LE R] (w : Assignment Q R) (s : V) (y : V → WithTop R) : Prop :=
  y s = 0 ∧ ∀ v, v ≠ s →
    (∀ ⦃u : V⦄ (e : Q u v), y v ≤ y u + (w e : WithTop R)) ∧
    (y v = ⊤ ∨ ∃ (u : V) (e : Q u v), y v = y u + (w e : WithTop R))

section Defs

variable [Zero R] [Add R] [LE R] {w : Assignment Q R} {s : V} {y : V → WithTop R}

theorem isBellman_def :
    IsBellman w s y ↔ y s = 0 ∧ ∀ v, v ≠ s →
      (∀ ⦃u : V⦄ (e : Q u v), y v ≤ y u + (w e : WithTop R)) ∧
      (y v = ⊤ ∨ ∃ (u : V) (e : Q u v), y v = y u + (w e : WithTop R)) :=
  Iff.rfl

namespace IsBellman

/-- A solution of the Bellman equations vanishes at the source. -/
theorem apply_source (hy : IsBellman w s y) : y s = 0 :=
  hy.1

/-- Away from the source, a solution of the Bellman equations is at most `y u + w e` for every
arrow `e` from `u`. -/
theorem le_add (hy : IsBellman w s y) {u v : V} (hv : v ≠ s) (e : Q u v) :
    y v ≤ y u + (w e : WithTop R) :=
  (hy.2 v hv).1 e

/-- Away from the source, a solution of the Bellman equations is `⊤` or is attained along some
arrow into the vertex. -/
theorem eq_top_or_exists_eq_add (hy : IsBellman w s y) {v : V} (hv : v ≠ s) :
    y v = ⊤ ∨ ∃ (u : V) (e : Q u v), y v = y u + (w e : WithTop R) :=
  (hy.2 v hv).2

end IsBellman

end Defs

section AddMonoid

variable [AddMonoid R] {w : Assignment Q R} {s : V}

/-- The distances from `s`, when they exist at every vertex, solve the Bellman equations at `s`.
No finiteness is assumed. -/
theorem isBellman_of_isDist [PartialOrder R] [AddLeftReflectLE R] [AddRightMono R]
    {d : V → WithTop R} (hd : ∀ v, IsDist w s v (d v)) : IsBellman w s d := by
  have hle ⦃u v : V⦄ (e : Q u v) : d v ≤ d u + (w e : WithTop R) := by
    induction hdu : d u using WithTop.recTopCoe with
    | top => rw [WithTop.top_add]; exact le_top
    | coe a =>
      obtain ⟨p, -, rfl⟩ := isDist_coe_iff.1 (hdu ▸ hd u)
      rw [← WithTop.coe_add, ← walkWeight_cons]
      exact (hd v).le_walkWeight (p.cons e)
  refine ⟨(isDist_self_iff.1 (hd s)).1, fun v hv ↦ ⟨fun u e ↦ hle e, ?_⟩⟩
  induction hdv : d v using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe a =>
    right
    obtain ⟨q, -, rfl⟩ := isDist_coe_iff.1 (hdv ▸ hd v)
    cases q with
    | nil => exact absurd rfl hv
    | @cons u _ q e =>
      refine ⟨u, e, le_antisymm (hdv ▸ hle e) ?_⟩
      rw [walkWeight_cons, WithTop.coe_add]
      exact add_le_add_left ((hd u).le_walkWeight q) _

/-- If every closed walk at `s` has nonnegative weight, for instance when `w` is conservative, a
solution of the Bellman equations at `s` is at most the weight of every walk from `s`. -/
theorem IsBellman.le_walkWeight [Preorder R] [AddRightMono R] {y : V → WithTop R}
    (hy : IsBellman w s y) (hs : ∀ c : ArrowWalk Q s s, 0 ≤ walkWeight w c) {v : V}
    (p : ArrowWalk Q s v) : y v ≤ ((walkWeight w p : R) : WithTop R) := by
  induction p with
  | nil => rw [hy.apply_source, walkWeight_nil, WithTop.coe_zero]
  | @cons u v p e ih =>
    by_cases hv : v = s
    · subst hv
      rw [hy.apply_source]
      exact WithTop.coe_nonneg.2 (hs _)
    · calc y v ≤ y u + (w e : WithTop R) := hy.le_add hv e
        _ ≤ ((walkWeight w p : R) : WithTop R) + (w e : WithTop R) := add_le_add_left ih _
        _ = ((walkWeight w (ArrowWalk.cons p e) : R) : WithTop R) := by
          rw [walkWeight_cons, WithTop.coe_add]

/-- The distances from `s`, when they exist at every vertex, are the greatest solution of the
Bellman equations at `s`. -/
theorem isGreatest_isBellman [PartialOrder R] [AddLeftReflectLE R] [AddRightMono R]
    {d : V → WithTop R} (hd : ∀ v, IsDist w s v (d v)) :
    IsGreatest {y | IsBellman w s y} d := by
  refine ⟨isBellman_of_isDist hd, fun y hy v ↦ ?_⟩
  induction hdv : d v using WithTop.recTopCoe with
  | top => exact le_top
  | coe a =>
    obtain ⟨p, -, rfl⟩ := isDist_coe_iff.1 (hdv ▸ hd v)
    exact IsBellman.le_walkWeight hy (isDist_self_iff.1 (hd s)).2 p

/-- Along a walk all of whose arrows are tight for `y`, that is `y b = y a + w e` for each of its
arrows `e` from `a` to `b`, the value of `y` rises by the weight of the walk. -/
private theorem eq_add_walkWeight_of_forall_mem_arrows {y : V → WithTop R} {a b : V}
    (p : ArrowWalk Q a b)
    (hp : ∀ x ∈ p.arrows, y x.2.1 = y x.1 + (w x.2.2 : WithTop R)) :
    y b = y a + ((walkWeight w p : R) : WithTop R) := by
  induction p with
  | nil => rw [walkWeight_nil, WithTop.coe_zero, add_zero]
  | @cons c d p e ih =>
    rw [ArrowWalk.arrows_cons] at hp
    rw [hp ⟨c, d, e⟩ (by simp), ih fun x hx ↦ hp x (List.mem_append_left _ hx), walkWeight_cons,
      WithTop.coe_add, add_assoc]

/-- Following tight arrows backwards from a vertex of finite value that no walk from `s` reaches
with its value: for every `n` there is a walk of tight arrows with `n` arrows ending there, whose
source again has finite value and is not reached from `s` with its value. -/
private theorem exists_tight_walk [Preorder R] {y : V → WithTop R} (hy : IsBellman w s y)
    (n : ℕ) {v : V} (hv : y v ≠ ⊤)
    (hnv : ¬∃ q : ArrowWalk Q s v, ((walkWeight w q : R) : WithTop R) = y v) :
    ∃ (u : V) (p : ArrowWalk Q u v), p.length = n ∧ y u ≠ ⊤ ∧
      (¬∃ q : ArrowWalk Q s u, ((walkWeight w q : R) : WithTop R) = y u) ∧
      ∀ x ∈ p.arrows, y x.2.1 = y x.1 + (w x.2.2 : WithTop R) := by
  induction n with
  | zero => exact ⟨v, ArrowWalk.nil v, rfl, hv, hnv, by simp⟩
  | succ n ih =>
    obtain ⟨u, p, hpn, hu, hnu, hp⟩ := ih
    have hus : u ≠ s := by
      rintro rfl
      exact hnu ⟨ArrowWalk.nil u, by rw [walkWeight_nil, WithTop.coe_zero, hy.apply_source]⟩
    obtain hu' | ⟨u', e, he⟩ := hy.eq_top_or_exists_eq_add hus
    · exact (hu hu').elim
    refine ⟨u', ((ArrowWalk.nil u').cons e).comp p, ?_, ?_, ?_, ?_⟩
    · simp [hpn, Nat.add_comm]
    · intro hu'
      rw [hu', WithTop.top_add] at he
      exact hu he
    · rintro ⟨q, hq⟩
      exact hnu ⟨q.cons e, by rw [walkWeight_cons, WithTop.coe_add, hq, he]⟩
    · intro x hx
      rw [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil] at hx
      obtain hx | hx := List.mem_append.1 hx
      · rw [List.nil_append, List.mem_singleton] at hx
        subst hx
        exact he
      · exact hp x hx

/-- On finitely many vertices, if every closed walk of positive length has positive weight, a
finite value of a solution of the Bellman equations at `s` is the weight of a walk from `s`. -/
theorem IsBellman.exists_walkWeight_eq [Finite V] [Preorder R] [IsLeftCancelAdd R]
    (hpos : ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), 0 < c.length → 0 < walkWeight w c)
    {y : V → WithTop R} (hy : IsBellman w s y) {v : V} (hv : y v ≠ ⊤) :
    ∃ p : ArrowWalk Q s v, ((walkWeight w p : R) : WithTop R) = y v := by
  classical
  by_contra hnv
  have := Fintype.ofFinite V
  obtain ⟨u, p, hpn, hu, -, hp⟩ := exists_tight_walk hy (Fintype.card V) hv hnv
  -- A walk with `Fintype.card V` arrows repeats a vertex, so it runs around a closed walk `c`.
  have hnp : ¬p.IsPath := fun h ↦ by
    have := ((ArrowWalk.isPath_def p).1 h).length_le_card
    simp only [ArrowWalk.vertices, Quiver.Path.vertices_length, ArrowWalk.length] at this hpn
    omega
  obtain ⟨x, p₁, c, p₂, hc, rfl⟩ := ArrowWalk.exists_eq_comp_comp_of_not_isPath hnp
  simp only [ArrowWalk.arrows_comp, List.mem_append] at hp
  -- The arrows of `p₁` and of `c` are tight, so `y x` is finite and `c` has weight zero.
  have hx := eq_add_walkWeight_of_forall_mem_arrows p₁ fun a ha ↦ hp a (Or.inl ha)
  have hcx := eq_add_walkWeight_of_forall_mem_arrows c fun a ha ↦ hp a (Or.inr (Or.inl ha))
  induction hyu : y u using WithTop.recTopCoe with
  | top => exact hu hyu
  | coe b =>
    rw [hyu, ← WithTop.coe_add] at hx
    rw [hx, ← WithTop.coe_add, WithTop.coe_eq_coe, left_eq_add] at hcx
    exact (hpos c hc).ne' hcx

/-- **Uniqueness for the Bellman equations.** On finitely many vertices, if every closed walk of
positive length has positive weight, a solution of the Bellman equations at `s` is the distance
from `s` at every vertex. -/
theorem IsBellman.isDist [Finite V] [Preorder R] [AddRightMono R] [IsLeftCancelAdd R]
    (hpos : ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), 0 < c.length → 0 < walkWeight w c)
    {y : V → WithTop R} (hy : IsBellman w s y) (v : V) : IsDist w s v (y v) := by
  have hs (c : ArrowWalk Q s s) : 0 ≤ walkWeight w c := by
    cases c with
    | nil => rw [walkWeight_nil]
    | cons c e => exact (hpos (ArrowWalk.cons c e) (by simp)).le
  by_cases hv : y v = ⊤
  · rw [hv, isDist_top_iff]
    exact ⟨fun p ↦ WithTop.not_top_le_coe _ (hv ▸ hy.le_walkWeight hs p)⟩
  · obtain ⟨p, hp⟩ := hy.exists_walkWeight_eq hpos hv
    rw [← hp]
    exact IsShortest.isDist <| isShortest_def.2 fun q ↦
      WithTop.coe_le_coe.1 (hp ▸ hy.le_walkWeight hs q)

/-- On finitely many vertices, if every closed walk of positive length has positive weight, the
Bellman equations at `s` have at most one solution. -/
theorem IsBellman.unique [Finite V] [PartialOrder R] [AddRightMono R] [IsLeftCancelAdd R]
    (hpos : ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), 0 < c.length → 0 < walkWeight w c)
    {y y' : V → WithTop R} (hy : IsBellman w s y) (hy' : IsBellman w s y') : y = y' :=
  funext fun v ↦ (hy.isDist hpos v).unique (hy'.isDist hpos v)

end AddMonoid

end TauCeti
