/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import TauCeti.Combinatorics.Network.WeightedDistance.Basic

import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Potentials of arrow weights

For a weight `w : TauCeti.Assignment Q R` on the arrows of an arrow family `Q`, a *potential* is
a function `y : V → R` on the vertices that rises along each arrow by at most the weight of the
arrow: `y v ≤ y u + w e` for every arrow `e` from `u` to `v`. Potentials are the feasible
solutions of the linear program dual to the shortest walk problem, and they certify lower bounds
for the weights of walks.

Summing the defining inequalities along a walk gives weak duality: a potential rises from `s` to
`t` by at most the weight of any walk from `s` to `t`. In particular a weight with a potential has
no closed walk of negative weight; and if the weights cancel on the right, a potential that rises
from `s` to `t` by exactly the weight of a walk rises by exactly the weight of each of its arrows.
Conversely, on finitely many arrows a conservative weight has a potential: the least weight of a
path ending at `v`, over all starting vertices, is one. For weights in a linearly ordered
commutative group strong duality holds as well: the largest rise of a potential from `s` to `t` is
the weight of a shortest walk from `s` to `t`.

Reweighting by a function `y : V → R` replaces the weight of an arrow `e` from `u` to `v` by
`w e + y u - y v`. This changes the weight of every walk from `s` to `t` by the same amount
`y s - y t`, so it keeps the shortest walks, and the reweighted arrows are nonnegative exactly when
`y` is a potential. This is how a potential reduces shortest walks with weights of either sign to
shortest walks with nonnegative weights.

## Main definitions

* `TauCeti.IsPotential w y`: `y` rises along each arrow by at most the weight of the arrow.
* `TauCeti.reweight w y`: the weight `w` reweighted by `y`.

## Main results

* `TauCeti.IsPotential.le_add_walkWeight`: weak duality, `y t ≤ y s + walkWeight w p` for every
  walk `p` from `s` to `t`.
* `TauCeti.exists_isPotential_iff`: on finitely many arrows, a potential exists if and only if
  the weight is conservative.
* `TauCeti.IsConservative.exists_isPotential_mem`: on finitely many arrows, a conservative weight
  with values in an additive submonoid has a potential with values in that submonoid.
* `TauCeti.isGreatest_isPotential_sub`: for a conservative weight in a linearly ordered
  commutative group on finitely many arrows, the weight of a shortest walk from `s` to `t` is the
  greatest rise `y t - y s` of a potential.
* `TauCeti.IsPotential.eq_add_of_mem_arrows`: for right-cancellative weights, a potential that
  rises by exactly the weight of a walk rises by exactly the weight of each of its arrows.
* `TauCeti.walkWeight_reweight`, `TauCeti.isShortest_reweight_iff` and
  `TauCeti.isPotential_iff_forall_reweight_nonneg`: reweighting changes walk weights by the
  difference of the values at the ends, keeps the shortest walks, and gives nonnegative weights
  exactly for potentials.

## References

* [Schrijver2017] A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes,
  CWI/UvA, version of March 23, 2017, Chapter 1, for potentials and shortest paths.
* [Erickson2019] J. Erickson, *Algorithms*, first edition, 2019, §9.3, pp. 311–312, for
  reweighting by a potential.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {R : Type*}

section Potential

/-- A potential for the arrow weight `w`: a function on the vertices that rises along each arrow
by at most the weight of the arrow. -/
def IsPotential [Add R] [LE R] (w : Assignment Q R) (y : V → R) : Prop :=
  ∀ ⦃u v : V⦄ (e : Q u v), y v ≤ y u + w e

theorem isPotential_def [Add R] [LE R] {w : Assignment Q R} {y : V → R} :
    IsPotential w y ↔ ∀ ⦃u v : V⦄ (e : Q u v), y v ≤ y u + w e :=
  Iff.rfl

variable [AddMonoid R] {w : Assignment Q R} {y : V → R}

/-- **Weak duality**: a potential rises from `s` to `t` by at most the weight of any walk from
`s` to `t`. -/
theorem IsPotential.le_add_walkWeight [Preorder R] [AddRightMono R] (hy : IsPotential w y)
    {s t : V} (p : ArrowWalk Q s t) : y t ≤ y s + walkWeight w p := by
  induction p with
  | nil => rw [walkWeight_nil, add_zero]
  | cons p e ih =>
    rw [walkWeight_cons, ← add_assoc]
    exact (hy e).trans (add_le_add_left ih _)

/-- If a potential rises from `s` to `t` by exactly the weight of a walk `p`, then it rises by
exactly the weight of each arrow of `p`: the potential inequality is an equality along `p`. -/
theorem IsPotential.eq_add_of_mem_arrows [PartialOrder R] [AddRightMono R] [AddRightReflectLE R]
    (hy : IsPotential w y) {s t : V} {p : ArrowWalk Q s t} (hp : y t = y s + walkWeight w p) :
    ∀ a ∈ p.arrows, y a.2.1 = y a.1 + w a.2.2 := by
  induction p with
  | nil => simp
  | @cons u t q e ih =>
    rw [walkWeight_cons, ← add_assoc] at hp
    -- Both potential inequalities along the last arrow and along `q` must be equalities.
    have hq : y u = y s + walkWeight w q := le_antisymm (hy.le_add_walkWeight q)
      (le_of_add_le_add_right (hp.symm.le.trans (hy e)))
    have he : y t = y u + w e := le_antisymm (hy e) (by rw [hq, ← hp])
    intro a ha
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih hq a ha
    · exact he

/-- A weight with a potential is conservative: every closed walk has nonnegative weight. -/
theorem IsPotential.isConservative [Preorder R] [AddRightMono R] [AddLeftReflectLE R]
    (hy : IsPotential w y) : IsConservative w := isConservative_def.2 fun v c ↦
  le_of_add_le_add_left ((add_zero (y v)).trans_le (hy.le_add_walkWeight c))

/-- On finitely many arrows, a conservative weight has a potential. -/
theorem IsConservative.exists_isPotential [Finite (Σ x y, Q x y)] [LinearOrder R]
    [AddLeftMono R] [AddRightMono R] (hw : IsConservative w) : ∃ y : V → R, IsPotential w y := by
  have hmin (v : V) : ∃ m : R, (∃ (u : V) (q : ArrowWalk Q u v), q.IsPath ∧ walkWeight w q = m) ∧
      ∀ (u : V) (q : ArrowWalk Q u v), q.IsPath → m ≤ walkWeight w q := by
    obtain ⟨m, hm, hle⟩ := Set.exists_min_image _ id
      (ArrowWalk.finite_walkWeight_isPath_target w v)
      ⟨0, v, ArrowWalk.nil v, ArrowWalk.isPath_nil v, walkWeight_nil w v⟩
    exact ⟨m, hm, fun u q hq ↦ hle _ ⟨u, q, hq, rfl⟩⟩
  choose y hy hle using hmin
  refine ⟨y, fun u v e ↦ ?_⟩
  obtain ⟨u', q, -, hq⟩ := hy u
  obtain ⟨q', hq', hle'⟩ := hw.exists_isPath_walkWeight_le (q.cons e)
  calc y v ≤ walkWeight w q' := hle v u' q' hq'
    _ ≤ walkWeight w (q.cons e) := hle'
    _ = y u + w e := by rw [walkWeight_cons, hq]

/-- On finitely many arrows, a potential exists if and only if the weight is conservative, that
is, no closed walk has negative weight. -/
theorem exists_isPotential_iff [Finite (Σ x y, Q x y)] [LinearOrder R] [AddLeftReflectLE R]
    [AddRightMono R] : (∃ y : V → R, IsPotential w y) ↔ IsConservative w :=
  ⟨fun ⟨_, hy⟩ ↦ hy.isConservative, fun hw ↦
    let : AddLeftMono R := addLeftMono_of_addLeftStrictMono R
    hw.exists_isPotential⟩

/-- On finitely many arrows, a conservative weight in a linearly ordered monoid whose values lie in
an additive submonoid `H` (for instance an additive subgroup) has a potential with values in
`H`. -/
theorem IsConservative.exists_isPotential_mem {S : Type*} [SetLike S R] [AddSubmonoidClass S R]
    [Finite (Σ x y, Q x y)] [LinearOrder R] [AddLeftMono R] [AddRightMono R] (H : S)
    (hw : IsConservative w) (hH : ∀ ⦃u v : V⦄ (e : Q u v), w e ∈ H) :
    ∃ y : V → R, IsPotential w y ∧ ∀ v, y v ∈ H := by
  -- Apply the existence of potentials to the weight with values in the ordered monoid `H`.
  have : AddLeftMono H := ⟨fun a _ _ h ↦ by
    rw [← Subtype.coe_le_coe] at h ⊢
    simpa only [AddMemClass.coe_add] using add_le_add_right h (a : R)⟩
  have : AddRightMono H := ⟨fun a _ _ h ↦ by
    rw [← Subtype.coe_le_coe] at h ⊢
    simpa only [AddMemClass.coe_add] using add_le_add_left h (a : R)⟩
  let wH : Assignment Q H := fun _ _ e ↦ ⟨w e, hH e⟩
  have hwH : IsConservative wH := isConservative_def.2 fun v c ↦ by
    rw [← Subtype.coe_le_coe, ZeroMemClass.coe_zero, ← AddSubmonoidClass.coe_subtype,
      @Quiver.Path.map_addWeight V ⟨Q⟩]
    exact isConservative_def.1 hw c
  obtain ⟨y, hy⟩ := hwH.exists_isPotential
  exact ⟨fun v ↦ y v, fun u v e ↦ Subtype.coe_le_coe.2 (isPotential_def.1 hy e),
    fun v ↦ (y v).property⟩

end Potential

section AddCommGroup

variable [AddCommGroup R] {w : Assignment Q R} {y : V → R}

/-- **Weak duality** in a commutative group: a potential rises from `s` to `t` by at most the
weight of any walk from `s` to `t`. -/
theorem IsPotential.sub_le_walkWeight [PartialOrder R] [IsOrderedAddMonoid R]
    (hy : IsPotential w y) {s t : V} (p : ArrowWalk Q s t) : y t - y s ≤ walkWeight w p :=
  sub_le_iff_le_add'.2 (hy.le_add_walkWeight p)

/-- **Strong duality** for shortest walks: for a conservative weight in a linearly ordered
commutative group on finitely many arrows, the weight of a shortest walk from `s` to `t` is the
greatest rise `y t - y s` of a potential `y`. -/
theorem isGreatest_isPotential_sub [Finite (Σ x y, Q x y)] [LinearOrder R] [IsOrderedAddMonoid R]
    (hw : IsConservative w) {s t : V} {p : ArrowWalk Q s t} (hp : IsShortest w p) :
    IsGreatest ((fun y : V → R ↦ y t - y s) '' {y | IsPotential w y}) (walkWeight w p) := by
  refine ⟨?_, ?_⟩
  · -- Shift a potential `y₀` up by a constant `M` and lower it to the weight of a shortest walk
    -- from `s` wherever that is smaller. For `M` large enough the result is `0` at `s` and the
    -- weight of `p` at `t`.
    obtain ⟨y₀, hy₀⟩ := hw.exists_isPotential
    let M := max (-y₀ s) (walkWeight w p - y₀ t)
    have hmin (v : V) : ∃ m : R, m ≤ y₀ v + M ∧ (∀ q : ArrowWalk Q s v, m ≤ walkWeight w q) ∧
        (m = y₀ v + M ∨ ∃ q : ArrowWalk Q s v, m = walkWeight w q) := by
      by_cases h : Nonempty (ArrowWalk Q s v)
      · obtain ⟨q, -, hq⟩ := exists_isPath_isShortest w h fun _ c _ _ ↦ isConservative_def.1 hw c
        refine ⟨min (walkWeight w q) (y₀ v + M), min_le_right _ _,
          fun q' ↦ (min_le_left _ _).trans (isShortest_def.1 hq q'), ?_⟩
        rcases min_choice (walkWeight w q) (y₀ v + M) with h | h
        · exact Or.inr ⟨q, h⟩
        · exact Or.inl h
      · exact ⟨y₀ v + M, le_rfl, fun q ↦ (h ⟨q⟩).elim, Or.inl rfl⟩
    choose y hyM hyle hyeq using hmin
    have hpot : IsPotential w y := by
      intro u v e
      rcases hyeq u with hu | ⟨q, hq⟩
      · calc y v ≤ y₀ v + M := hyM v
          _ ≤ y₀ u + w e + M := add_le_add_left (hy₀ e) M
          _ = y u + w e := by rw [hu, add_right_comm]
      · calc y v ≤ walkWeight w (q.cons e) := hyle v _
          _ = y u + w e := by rw [walkWeight_cons, hq]
    have hys : y s = 0 := by
      refine le_antisymm ((hyle s (ArrowWalk.nil s)).trans_eq (walkWeight_nil w s)) ?_
      rcases hyeq s with h | ⟨q, hq⟩
      · rw [h, ← neg_le_iff_add_nonneg']
        exact le_max_left _ _
      · exact hq ▸ isConservative_def.1 hw q
    have hyt : y t = walkWeight w p := by
      refine le_antisymm (hyle t p) ?_
      rcases hyeq t with h | ⟨q, hq⟩
      · rw [h, ← sub_le_iff_le_add']
        exact le_max_right _ _
      · exact hq ▸ isShortest_def.1 hp q
    exact ⟨y, hpot, by simp only [hys, hyt, sub_zero]⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.sub_le_walkWeight p

/-- The weight `w` reweighted by `y`: an arrow `e` from `u` to `v` weighs `w e + y u - y v`. -/
def reweight (w : Assignment Q R) (y : V → R) : Assignment Q R :=
  fun u v e ↦ w e + y u - y v

@[simp]
theorem reweight_apply (w : Assignment Q R) (y : V → R) {u v : V} (e : Q u v) :
    reweight w y e = w e + y u - y v :=
  (rfl)

/-- Reweighting by `y` changes the weight of a walk from `s` to `t` by `y s - y t`. This is not a
simp lemma, since simp first rewrites `reweight` inside the weight function by `reweight_apply`
and `Quiver.Path.addWeight_cons`, after which its left-hand side no longer occurs. -/
theorem walkWeight_reweight (w : Assignment Q R) (y : V → R) {s t : V} (p : ArrowWalk Q s t) :
    walkWeight (reweight w y) p = walkWeight w p + y s - y t := by
  induction p with
  | nil => rw [walkWeight_nil, walkWeight_nil, zero_add, sub_self]
  | cons p e ih =>
    rw [walkWeight_cons, walkWeight_cons, ih, reweight_apply]
    abel

variable [PartialOrder R] [IsOrderedAddMonoid R]

/-- Reweighting keeps the shortest walks. -/
@[simp]
theorem isShortest_reweight_iff {s t : V} {p : ArrowWalk Q s t} :
    IsShortest (reweight w y) p ↔ IsShortest w p := by
  simp only [isShortest_def, walkWeight_reweight, sub_le_sub_iff_right, add_le_add_iff_right]

/-- A function is a potential exactly when reweighting by it makes every arrow nonnegative. -/
theorem isPotential_iff_forall_reweight_nonneg :
    IsPotential w y ↔ ∀ ⦃u v : V⦄ (e : Q u v), 0 ≤ reweight w y e := by
  simp only [isPotential_def, reweight_apply, sub_nonneg, add_comm (w _)]

end AddCommGroup

end TauCeti
