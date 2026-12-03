/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Dynamics.ForwardOrbit

/-!
# Spanning arborescences and the arborescence sum

A spanning arborescence of a finite vertex type `V` converging to a root `r` is recorded by its
parent function `p : V → V`: the root is fixed, and every vertex reaches the root under
iteration of `p`. Each vertex `v ≠ r` then has exactly one arc `v → p v`, and following these
arcs from any vertex leads to `r`. For a weight function `w : V → V → R` on ordered pairs of
vertices, the weight of an arborescence is the product of the weights `w v (p v)` of its arcs,
and the arborescence sum at `r` is the sum of these weights over all arborescences converging to
`r`. With all weights `1` in `ℕ` it is the number of arborescences converging to `r`; an arc of
weight `0` makes its arborescence contribute nothing. This sum is the right-hand side of the
directed matrix-tree theorem.

## Main definitions

* `TauCeti.IsArborescence r p`: the parent function `p` is a spanning arborescence converging
  to `r`.
* `TauCeti.arborescenceSum w r`: the sum over the arborescences `p` converging to `r` of
  `∏ v ∈ univ.erase r, w v (p v)`.

## Main results

* `TauCeti.IsArborescence.apply_eq_self_iff`: the root is the only fixed point of an
  arborescence, so a loop is never one of its arcs.
* `TauCeti.IsArborescence.iterate_card_sub_one`: `Fintype.card V - 1` iterations of `p` take
  every vertex to the root.
* `TauCeti.isArborescence_iff_iterate_card_sub_one`: the converse, which makes
  `IsArborescence r` decidable.
* `TauCeti.IsArborescence.reflTransGen` and `TauCeti.exists_isArborescence_of_forall_reflTransGen`:
  every vertex reaches `r` by steps of a relation exactly when some arborescence converging to `r`
  has all its arcs in that relation.
* `TauCeti.map_arborescenceSum`: a ring homomorphism maps the arborescence sum of `w` to the
  arborescence sum of the image weights.
* `TauCeti.arborescenceSum_nonneg`, `TauCeti.arborescenceSum_pos_iff`: for weights that are
  nonnegative off the diagonal, the arborescence sum at `r` is nonnegative, and it is positive
  exactly when every vertex reaches `r` along arcs of positive weight.
* `TauCeti.arborescenceSum_of_forall_eq_const`: if the star at `r` is the only arborescence
  converging to `r`, the arborescence sum at `r` is `∏ v ∈ univ.erase r, w v r`.
* `TauCeti.arborescenceSum_of_subsingleton`: on one vertex the arborescence sum is `1`.
* `TauCeti.arborescenceSum_of_univ_eq_pair`: on two vertices the arborescence sum at one vertex
  is the weight of the arc from the other vertex to it.
* `TauCeti.arborescenceSum_fin_two_zero`, `TauCeti.arborescenceSum_fin_two_one`: the two-vertex
  case on `Fin 2`.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Chapter 10, p. 191 (oriented subtrees with root `r`).
-/

public section

open Finset Function

namespace TauCeti

section IsArborescence

variable {V : Type*} {r : V} {p : V → V}

/-- The parent function `p : V → V` is a spanning arborescence converging to the root `r`: the
root is fixed, and every vertex reaches the root under iteration of `p`. -/
def IsArborescence (r : V) (p : V → V) : Prop :=
  p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r

/-- The definition of an arborescence. -/
theorem isArborescence_def :
    IsArborescence r p ↔ p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r :=
  Iff.rfl

/-- An arborescence fixes its root. -/
theorem IsArborescence.apply_root (h : IsArborescence r p) : p r = r :=
  h.1

/-- In an arborescence every vertex reaches the root under iteration of the parent function. -/
theorem IsArborescence.exists_iterate_eq (h : IsArborescence r p) (v : V) :
    ∃ k : ℕ, p^[k] v = r :=
  h.2 v

/-- The constant function with value `r` is an arborescence converging to `r`: the star with
centre `r`. -/
@[simp]
theorem isArborescence_const (r : V) : IsArborescence r fun _ ↦ r :=
  ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩

/-- The root is the only fixed point of an arborescence: `p v ≠ v` for every `v ≠ r`, so a
loop is never an arc of an arborescence. -/
theorem IsArborescence.apply_eq_self_iff (h : IsArborescence r p) {v : V} :
    p v = v ↔ v = r := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h.apply_root⟩
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  rwa [iterate_fixed hv] at hk

/-- If every arc `v → p v` of an arborescence converging to `r` lies in a relation `rel`, then
every vertex reaches `r` by steps of `rel`. -/
theorem IsArborescence.reflTransGen {rel : V → V → Prop} (h : IsArborescence r p)
    (hrel : ∀ v, v ≠ r → rel v (p v)) (v : V) : Relation.ReflTransGen rel v r := by
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  induction k generalizing v with
  | zero => exact hk ▸ .refl
  | succ k ih =>
    by_cases hv : v = r
    · exact hv ▸ .refl
    · exact .head (hrel v hv) (ih (p v) (by rwa [← iterate_succ_apply]))

/-- `u` reaches `r` in at most `k` steps of `rel`. -/
private def ReachWithin (rel : V → V → Prop) (r : V) : ℕ → V → Prop
  | 0, u => u = r
  | k + 1, u => u = r ∨ ∃ b, rel u b ∧ ReachWithin rel r k b

/-- If every vertex reaches `r` by steps of a relation `rel`, then some arborescence converging to
`r` has all its arcs `v → p v` in `rel`: send each `v ≠ r` to a `rel`-successor strictly closer to
`r`. -/
theorem exists_isArborescence_of_forall_reflTransGen {rel : V → V → Prop}
    (h : ∀ v, Relation.ReflTransGen rel v r) :
    ∃ p, IsArborescence r p ∧ ∀ v, v ≠ r → rel v (p v) := by
  classical
  have hex (v : V) : ∃ k, ReachWithin rel r k v := by
    induction h v using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, .inr ⟨_, hab, hk⟩⟩
  -- `d v` is the number of steps from `v` to `r`; every `v ≠ r` has a successor closer to `r`.
  let d : V → ℕ := fun v ↦ Nat.find (hex v)
  have hstep (v : V) (hv : v ≠ r) : ∃ b, rel v b ∧ d b < d v := by
    have hd : ReachWithin rel r (d v) v := Nat.find_spec (hex v)
    obtain ⟨k, hk⟩ : ∃ k, d v = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hv (by rwa [h0] at hd)
    rw [hk] at hd
    obtain hvr | ⟨b, hb, hbk⟩ := hd
    · exact absurd hvr hv
    · exact ⟨b, hb, (Nat.find_min' _ hbk).trans_lt (hk ▸ k.lt_succ_self)⟩
  choose! q hq hqd using hstep
  refine ⟨fun v ↦ if v = r then r else q v, ⟨by simp, fun v ↦ ?_⟩,
    fun v hv ↦ by simpa [hv] using hq v hv⟩
  induction hn : d v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = r
    · exact ⟨0, hv⟩
    · obtain ⟨k, hk⟩ := ih (d (q v)) (hn ▸ hqd v hv) (q v) rfl
      exact ⟨k + 1, by simpa [hv] using hk⟩

variable [Fintype V]

/-- In an arborescence on `n` vertices, `n - 1` iterations of the parent function take every
vertex to the root. -/
theorem IsArborescence.iterate_card_sub_one (h : IsArborescence r p) (v : V) :
    p^[Fintype.card V - 1] v = r := by
  obtain ⟨k, hk, hkr⟩ :=
    mem_forwardOrbit_iff_exists_lt_card.1 (mem_forwardOrbit.2 (h.exists_iterate_eq v))
  rw [Nat.card_eq_fintype_card] at hk
  rw [← Nat.sub_add_cancel (Nat.le_sub_one_of_lt hk), iterate_add_apply, hkr,
    iterate_fixed h.apply_root]

/-- A parent function is an arborescence converging to `r` exactly when it fixes `r` and
`Fintype.card V - 1` of its iterations take every vertex to `r`. -/
theorem isArborescence_iff_iterate_card_sub_one :
    IsArborescence r p ↔ p r = r ∧ ∀ v, p^[Fintype.card V - 1] v = r :=
  ⟨fun h ↦ ⟨h.apply_root, h.iterate_card_sub_one⟩, fun h ↦ ⟨h.1, fun v ↦ ⟨_, h.2 v⟩⟩⟩

/-- Being an arborescence converging to `r` is decidable. -/
instance [DecidableEq V] (r : V) : DecidablePred (IsArborescence r) := fun _ ↦
  decidable_of_iff _ isArborescence_iff_iterate_card_sub_one.symm

end IsArborescence

section arborescenceSum

variable {V : Type*} [Fintype V] [DecidableEq V] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The weighted arborescence sum at the root `r`: the sum, over all spanning arborescences `p`
converging to `r`, of the product of the weights `w v (p v)` of their arcs. -/
def arborescenceSum (w : V → V → R) (r : V) : R :=
  ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v)

/-- The definition of the arborescence sum. -/
theorem arborescenceSum_def (w : V → V → R) (r : V) :
    arborescenceSum w r = ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v) :=
  (rfl)

/-- A ring homomorphism `f` maps the arborescence sum of `w` at `r` to the arborescence sum of
the weights `f (w u v)` at `r`. -/
theorem map_arborescenceSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (w : V → V → R) (r : V) :
    f (arborescenceSum w r) = arborescenceSum (fun u v ↦ f (w u v)) r := by
  simp [arborescenceSum, map_sum, map_prod]

/-- If the constant function with value `r` is the only arborescence converging to `r`, then the
arborescence sum at `r` is the product of the weights `w v r` over the vertices `v ≠ r`. -/
theorem arborescenceSum_of_forall_eq_const (w : V → V → R) {r : V}
    (h : ∀ p, IsArborescence r p → p = fun _ ↦ r) :
    arborescenceSum w r = ∏ v ∈ univ.erase r, w v r := by
  have hfilter : univ.filter (IsArborescence r) = {fun _ ↦ r} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h p, fun hp ↦ hp ▸ isArborescence_const r⟩
  simp [arborescenceSum, hfilter]

/-- On a vertex type with at most one vertex, the arborescence sum is `1`. -/
@[simp]
theorem arborescenceSum_of_subsingleton [Subsingleton V] (w : V → V → R) (r : V) :
    arborescenceSum w r = 1 := by
  rw [arborescenceSum_of_forall_eq_const w fun _ _ ↦ Subsingleton.elim _ _]
  have herase : univ.erase r = ∅ := by
    ext v
    simp [Subsingleton.elim v r]
  simp [herase]

/-- On two vertices `r` and `v`, the arborescence sum at `r` is the weight of the arc from `v`
to `r`. -/
theorem arborescenceSum_of_univ_eq_pair (w : V → V → R) {r v : V} (hvr : v ≠ r)
    (huniv : (univ : Finset V) = {r, v}) :
    arborescenceSum w r = w v r := by
  have hmem (u : V) : u = r ∨ u = v := by
    simpa [huniv] using mem_univ u
  rw [arborescenceSum_of_forall_eq_const w fun p hp ↦ funext fun u ↦ ?_]
  · rw [huniv, erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hvr.symm),
      prod_singleton]
  rcases hmem u with rfl | rfl
  · exact hp.apply_root
  · exact (hmem (p u)).resolve_right fun h ↦ hvr (hp.apply_eq_self_iff.1 h)

section Order

variable [PartialOrder R] {w : V → V → R}

/-- For weights that are nonnegative off the diagonal, the weight of an arborescence is
nonnegative, since none of its arcs is a loop. -/
private theorem prod_nonneg_of_isArborescence [IsOrderedRing R]
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v) {r : V} {p : V → V} (hp : IsArborescence r p) :
    0 ≤ ∏ v ∈ univ.erase r, w v (p v) :=
  prod_nonneg fun v hv ↦ hw v (p v) fun h ↦ ne_of_mem_erase hv (hp.apply_eq_self_iff.1 h.symm)

/-- If the weights are nonnegative off the diagonal, then so is every arborescence sum. The loop
weights may have any sign, since a loop is never an arc of an arborescence. -/
theorem arborescenceSum_nonneg [IsOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v) (r : V) :
    0 ≤ arborescenceSum w r :=
  sum_nonneg fun _ hp ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hp).2

/-- For weights that are nonnegative off the diagonal, the arborescence sum at `r` is positive
exactly when every vertex reaches `r` along arcs of positive weight. -/
theorem arborescenceSum_pos_iff [IsStrictOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v)
    {r : V} : 0 < arborescenceSum w r ↔ ∀ v, Relation.ReflTransGen (fun a b ↦ 0 < w a b) v r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Some arborescence has nonzero weight, so all its arcs have positive weight.
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    have hp := (mem_filter.1 hp).2
    refine hp.reflTransGen fun v hv ↦ (hw v (p v) fun h ↦ hv ?_).lt_of_ne fun h0 ↦ hne ?_
    · exact hp.apply_eq_self_iff.1 h.symm
    · exact prod_eq_zero (mem_erase.2 ⟨hv, mem_univ v⟩) h0.symm
  · obtain ⟨p, hp, hpos⟩ := exists_isArborescence_of_forall_reflTransGen h
    refine (prod_pos (s := univ.erase r) fun v hv ↦ hpos v (ne_of_mem_erase hv)).trans_le ?_
    exact single_le_sum (f := fun q : V → V ↦ ∏ v ∈ univ.erase r, w v (q v))
      (fun _ hq ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hq).2)
      (mem_filter.2 ⟨mem_univ p, hp⟩)

end Order

/-- On `Fin 2` the arborescence sum at `0` is the weight of the arc from `1` to `0`. -/
theorem arborescenceSum_fin_two_zero (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 0 = w 1 0 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

/-- On `Fin 2` the arborescence sum at `1` is the weight of the arc from `0` to `1`. -/
theorem arborescenceSum_fin_two_one (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 1 = w 0 1 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

end arborescenceSum

end TauCeti
