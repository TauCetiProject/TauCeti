/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Contraction
import TauCeti.Logic.Equiv.Option

/-!
# Forgetting a marking of a stable dual graph

Forgetting the marking `none` of a dual graph with markings indexed by `Option ι` is reindexing
its markings along `some : ι → Option ι`, `TauCeti.DualGraph.reindex`.

Forgetting one marking of a stable `(n + 1)`-pointed curve of genus `g` is the input of Knudsen's
single-marking contraction. Write `B = ω(s₁ + ⋯ + sₙ)` for the log-canonical sheaf of the curve
with the remaining markings. Its degree on a component is the log-canonical degree of the
corresponding vertex after forgetting, which drops by one on the component carrying the
forgotten marking and is unchanged elsewhere. This file proves the dual-graph form of the
fibrewise facts behind the contraction:

* `B` is nef: the graph with the marking forgotten is semistable;
* at most one component has degree zero, and it carries the forgotten marking;
* in the stable range `2g - 2 + n > 0` that component is a rational tail with exactly one
  remaining marking or a rational bridge with no remaining marking, by
  `TauCeti.DualGraph.isRationalTail_or_isRationalBridge_of_logCanonicalDegree_eq_zero`, so it is
  contracted by a single stabilization step;
* that step yields a stable graph, and when it contracts a tail the log-canonical degrees of the
  remaining vertices are those of `B`, by
  `TauCeti.DualGraph.IsSemistable.logCanonicalDegree_contractTail`. This is the numerical
  dual-graph analogue of `B` being the pullback of the log-canonical sheaf of the contracted
  curve; it does not prove the sheaf-level formula.

In particular, after forgetting one marking of a stable graph in the stable range, stabilization
takes at most one step.

## Main results

* `TauCeti.DualGraph.IsStable.isSemistable_reindex_of_card_eq_succ`: reindexing the markings of a
  stable graph along any injection that misses exactly one of them leaves a semistable graph.
* `TauCeti.DualGraph.logCanonicalDegree_reindex_some`: forgetting the marking `none` lowers the
  log-canonical degree of the vertex carrying it by one.
* `TauCeti.DualGraph.IsStable.isSemistable_reindex_some`: forgetting a marking of a stable graph
  leaves a semistable graph.
* `TauCeti.DualGraph.IsStable.subsingleton_logCanonicalDegree_reindex_some_eq_zero`: at most one
  vertex then has log-canonical degree zero.
* `TauCeti.DualGraph.IsStable.isStable_reindex_some_iff`: the graph stays stable exactly when the
  vertex carrying the forgotten marking does not have log-canonical degree one.
* `TauCeti.DualGraph.IsStable.isStable_of_stabilizationStep_reindex_some`: a stabilization step
  then yields a stable graph.
* `TauCeti.DualGraph.IsStable.exists_reflGen_stabilizationStep_reindex_some_isStable`: in the
  stable range, at most one stabilization step makes the graph stable again.
* `TauCeti.DualGraph.logCanonicalDegree_reindex_of_range_eq`,
  `TauCeti.DualGraph.IsStable.subsingleton_logCanonicalDegree_reindex_eq_zero`,
  `TauCeti.DualGraph.IsStable.isStable_reindex_iff`,
  `TauCeti.DualGraph.IsStable.isStable_of_stabilizationStep_reindex` and
  `TauCeti.DualGraph.IsStable.exists_reflGen_stabilizationStep_reindex_isStable`: the same results
  for reindexing along any injection that misses exactly one marking.
* `TauCeti.DualGraph.logCanonicalDegree_reindex_succAbove`,
  `TauCeti.DualGraph.logCanonicalDegree_reindex_succ` and
  `TauCeti.DualGraph.logCanonicalDegree_reindex_castSucc`: the degree formula for forgetting the
  `i`-th, the first and the last of `n + 1` markings indexed by `Fin (n + 1)`.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, §1 and Proposition 2.1 (p. 174), for the
  contraction forgetting one marking.
* [Stacks, Tag 0E7N](https://stacks.math.columbia.edu/tag/0E7N), contracting rational tails and
  rational bridges.
-/

public section

namespace TauCeti

namespace DualGraph

open Finset

universe u v

variable {ι : Type v}

/-! ### Forgetting one marking along an injection -/

section Injective

variable {κ : Type*} [Fintype ι] [Fintype κ] {G : DualGraph.{u} ι} {e : κ → ι}

/-- **Forgetting one marking keeps the log-canonical sheaf nef.** Reindexing the markings of a
stable graph along an injection that misses exactly one of them leaves a semistable graph. -/
theorem IsStable.isSemistable_reindex_of_card_eq_succ (hG : G.IsStable)
    (he : Function.Injective e) (hcard : Fintype.card ι = Fintype.card κ + 1) :
    (G.reindex e).IsSemistable :=
  (isSemistable_iff _).mpr fun x ↦ by
    have h₁ := G.isStable_iff.mp hG x
    have h₂ := G.logCanonicalDegree_le_logCanonicalDegree_reindex_add he x
    omega

end Injective

/-! ### Forgetting the marking `none` -/

section Forget

variable [Fintype ι] (G : DualGraph.{u} (Option ι))

/-- Forgetting the marking `none` removes it from the vertex carrying it. -/
theorem numMarkings_reindex_some (x : G.Vertex) :
    (G.reindex some).numMarkings x + (if G.marking none = x then 1 else 0) = G.numMarkings x := by
  simp only [numMarkings_def, card_filter, Fintype.sum_option]
  omega

/-- Forgetting the marking `none` lowers the log-canonical degree of the vertex carrying it by one
and leaves the other log-canonical degrees unchanged. -/
@[simp]
theorem logCanonicalDegree_reindex_some (x : G.Vertex) :
    (G.reindex some).logCanonicalDegree x =
      G.logCanonicalDegree x - if G.marking none = x then 1 else 0 := by
  have := G.numMarkings_reindex_some x
  rw [logCanonicalDegree_def, logCanonicalDegree_def, genus_reindex, valence_reindex]
  split_ifs at this ⊢ <;> omega

variable {G}

/-- **Forgetting a marking keeps the log-canonical sheaf nef.** Forgetting one marking of a stable
graph leaves a semistable graph. -/
theorem IsStable.isSemistable_reindex_some (hG : G.IsStable) : (G.reindex some).IsSemistable :=
  hG.isSemistable_reindex_of_card_eq_succ (Option.some_injective _) Fintype.card_option

/-- After forgetting one marking of a stable graph, a vertex has log-canonical degree zero exactly
when it carries the forgotten marking and had log-canonical degree one. -/
theorem IsStable.logCanonicalDegree_reindex_some_eq_zero_iff (hG : G.IsStable) {x : G.Vertex} :
    (G.reindex some).logCanonicalDegree x = 0 ↔
      G.marking none = x ∧ G.logCanonicalDegree x = 1 := by
  have := G.isStable_iff.mp hG x
  rw [logCanonicalDegree_reindex_some]
  split_ifs with h <;> simp [h] <;> omega

/-- After forgetting one marking of a stable graph, at most one vertex has log-canonical degree
zero. `IsStable.logCanonicalDegree_reindex_some_eq_zero_iff` says when a vertex does. -/
theorem IsStable.subsingleton_logCanonicalDegree_reindex_some_eq_zero (hG : G.IsStable) :
    {x : G.Vertex | (G.reindex some).logCanonicalDegree x = 0}.Subsingleton :=
  fun _ hx _ hy ↦ ((hG.logCanonicalDegree_reindex_some_eq_zero_iff.mp hx).1.symm.trans
    (hG.logCanonicalDegree_reindex_some_eq_zero_iff.mp hy).1)

/-- A stable graph stays stable after forgetting the marking `none` exactly when the vertex
carrying that marking does not have log-canonical degree one. -/
theorem IsStable.isStable_reindex_some_iff (hG : G.IsStable) :
    (G.reindex some).IsStable ↔ G.logCanonicalDegree (G.marking none) ≠ 1 := by
  refine ⟨fun h hd ↦ ?_, fun h ↦ (isStable_iff _).mpr fun x ↦ ?_⟩
  · have h0 := hG.logCanonicalDegree_reindex_some_eq_zero_iff.mpr ⟨rfl, hd⟩
    have := (isStable_iff _).mp h (G.marking none)
    omega
  · refine lt_of_le_of_ne ((isSemistable_iff _).mp hG.isSemistable_reindex_some x) fun h0 ↦ ?_
    obtain ⟨rfl, hd⟩ := hG.logCanonicalDegree_reindex_some_eq_zero_iff.mp h0.symm
    exact h hd

/-- After forgetting one marking of a stable graph, every vertex other than one of nonpositive
log-canonical degree has positive log-canonical degree. -/
theorem IsStable.logCanonicalDegree_reindex_some_pos_of_ne (hG : G.IsStable) {x y : G.Vertex}
    (hx : (G.reindex some).logCanonicalDegree x ≤ 0) (hy : y ≠ x) :
    0 < (G.reindex some).logCanonicalDegree y := by
  have hx₀ := le_antisymm hx ((isSemistable_iff _).mp hG.isSemistable_reindex_some x)
  have hmx := (hG.logCanonicalDegree_reindex_some_eq_zero_iff.mp hx₀).1
  have := G.isStable_iff.mp hG y
  rw [logCanonicalDegree_reindex_some, ite_eq_right (hmx.trans_ne hy.symm)]
  omega

/-- A stabilization step after forgetting one marking of a stable graph yields a stable graph. -/
theorem IsStable.isStable_of_stabilizationStep_reindex_some (hG : G.IsStable)
    {H : DualGraph.{u} ι} (h : StabilizationStep (G.reindex some) H) : H.IsStable := by
  cases h with
  | contractTail hx hm =>
    have hdeg := hx.logCanonicalDegree_eq
    refine (isStable_iff _).mpr fun ⟨y, hy⟩ ↦ ?_
    rw [hG.isSemistable_reindex_some.logCanonicalDegree_contractTail hx hm y hy]
    exact hG.logCanonicalDegree_reindex_some_pos_of_ne (by omega) hy
  | @contractBridge x hx hm =>
    have hdeg := hx.logCanonicalDegree_eq
    have hm₀ := (G.reindex some).numMarkings_eq_zero_iff.mpr hm
    refine (isStable_iff _).mpr fun ⟨y, hy⟩ ↦ ?_
    rw [logCanonicalDegree_contractBridge]
    exact hG.logCanonicalDegree_reindex_some_pos_of_ne (by omega) hy

/-- **Stabilization after forgetting a marking takes at most one step.** In the stable range
`2g - 2 + n > 0` for the remaining `n` markings, forgetting one marking of a stable graph gives a
graph which is either stable or becomes stable after a single stabilization step. -/
theorem IsStable.exists_reflGen_stabilizationStep_reindex_some_isStable (hG : G.IsStable)
    (hrange : 0 < 2 * (G.arithmeticGenus : ℤ) - 2 + Fintype.card ι) :
    ∃ H, Relation.ReflGen StabilizationStep (G.reindex some) H ∧ H.IsStable := by
  by_cases hs : (G.reindex some).IsStable
  · exact ⟨_, .refl, hs⟩
  · obtain ⟨H, hH⟩ := (G.reindex some).exists_stabilizationStep_of_not_isStable
      (by rwa [arithmeticGenus_reindex]) hs
    exact ⟨H, .single hH, hG.isStable_of_stabilizationStep_reindex_some hH⟩

end Forget

/-! ### Forgetting one marking along any injection

An injection `e : κ → ι` that misses exactly the marking `i` extends to an equivalence
`f : Option κ ≃ ι` with `f ∘ some = e` and `f none = i`. Reindexing `G.reindex f` along `some` is
definitionally `G.reindex (f ∘ some)`, which equals `G.reindex e` by the first of these equations.
So the results above for the marking `none` apply to `G.reindex f`. -/

section Injective

variable {κ : Type*} {e : κ → ι} [Fintype ι] [Fintype κ]

/-- Forgetting the marking `i`, by reindexing along an injection that misses exactly `i`, lowers the
log-canonical degree of the vertex carrying it by one and leaves the other log-canonical degrees
unchanged. -/
theorem logCanonicalDegree_reindex_of_range_eq (G : DualGraph.{u} ι) (he : Function.Injective e)
    {i : ι} (hi : Set.range e = {i}ᶜ) (x : G.Vertex) :
    (G.reindex e).logCanonicalDegree x =
      G.logCanonicalDegree x - if G.marking i = x then 1 else 0 := by
  obtain ⟨f, rfl, rfl⟩ := he.exists_equiv_option_of_range_eq hi
  refine ((G.reindex f).logCanonicalDegree_reindex_some x).trans ?_
  rw [logCanonicalDegree_reindex_equiv, marking_reindex]

variable {G : DualGraph.{u} ι}

/-- After forgetting the marking `i` of a stable graph, by reindexing along an injection that misses
exactly `i`, a vertex has log-canonical degree zero exactly when it carries `i` and had
log-canonical degree one. -/
theorem IsStable.logCanonicalDegree_reindex_eq_zero_iff (hG : G.IsStable)
    (he : Function.Injective e) {i : ι} (hi : Set.range e = {i}ᶜ) {x : G.Vertex} :
    (G.reindex e).logCanonicalDegree x = 0 ↔ G.marking i = x ∧ G.logCanonicalDegree x = 1 := by
  obtain ⟨f, rfl, rfl⟩ := he.exists_equiv_option_of_range_eq hi
  rw [← G.logCanonicalDegree_reindex_equiv f]
  exact ((isStable_reindex_equiv_iff G f).mpr hG).logCanonicalDegree_reindex_some_eq_zero_iff

/-- A stable graph stays stable after forgetting the marking `i`, by reindexing along an injection
that misses exactly `i`, if and only if the vertex carrying `i` does not have log-canonical degree
one. -/
theorem IsStable.isStable_reindex_iff (hG : G.IsStable) (he : Function.Injective e) {i : ι}
    (hi : Set.range e = {i}ᶜ) :
    (G.reindex e).IsStable ↔ G.logCanonicalDegree (G.marking i) ≠ 1 := by
  obtain ⟨f, rfl, rfl⟩ := he.exists_equiv_option_of_range_eq hi
  rw [← G.logCanonicalDegree_reindex_equiv f]
  exact ((isStable_reindex_equiv_iff G f).mpr hG).isStable_reindex_some_iff

/-- After reindexing the markings of a stable graph along an injection that misses exactly one of
them, at most one vertex has log-canonical degree zero.
`IsStable.logCanonicalDegree_reindex_eq_zero_iff` says when a vertex does. -/
theorem IsStable.subsingleton_logCanonicalDegree_reindex_eq_zero (hG : G.IsStable)
    (he : Function.Injective e) (hcard : Fintype.card ι = Fintype.card κ + 1) :
    {x : G.Vertex | (G.reindex e).logCanonicalDegree x = 0}.Subsingleton := by
  obtain ⟨f, rfl⟩ := he.exists_equiv_option_of_card_eq_succ (by simpa using hcard)
  exact ((isStable_reindex_equiv_iff G f).mpr
    hG).subsingleton_logCanonicalDegree_reindex_some_eq_zero

/-- A stabilization step after reindexing the markings of a stable graph along an injection that
misses exactly one of them yields a stable graph. -/
theorem IsStable.isStable_of_stabilizationStep_reindex (hG : G.IsStable)
    (he : Function.Injective e) (hcard : Fintype.card ι = Fintype.card κ + 1)
    {H : DualGraph.{u} κ} (h : StabilizationStep (G.reindex e) H) : H.IsStable := by
  obtain ⟨f, rfl⟩ := he.exists_equiv_option_of_card_eq_succ (by simpa using hcard)
  exact ((isStable_reindex_equiv_iff G f).mpr hG).isStable_of_stabilizationStep_reindex_some h

/-- **Stabilization after forgetting a marking takes at most one step.** Reindex the markings of a
stable graph along an injection that misses exactly one of them, and let `n` be the number of the
remaining ones. In the stable range `2g - 2 + n > 0` the graph is then stable or becomes stable
after a single stabilization step. -/
theorem IsStable.exists_reflGen_stabilizationStep_reindex_isStable (hG : G.IsStable)
    (he : Function.Injective e) (hcard : Fintype.card ι = Fintype.card κ + 1)
    (hrange : 0 < 2 * (G.arithmeticGenus : ℤ) - 2 + Fintype.card κ) :
    ∃ H, Relation.ReflGen StabilizationStep (G.reindex e) H ∧ H.IsStable := by
  obtain ⟨f, rfl⟩ := he.exists_equiv_option_of_card_eq_succ (by simpa using hcard)
  exact ((isStable_reindex_equiv_iff G f).mpr
    hG).exists_reflGen_stabilizationStep_reindex_some_isStable (by rwa [arithmeticGenus_reindex])

end Injective

/-! ### Forgetting one of `n + 1` markings

Forgetting the `i`-th of `n + 1` markings is reindexing along `Fin.succAbove i`. Forgetting the
first one is reindexing along `Fin.succ = Fin.succAbove 0`, and forgetting the last one is
reindexing along `Fin.castSucc = Fin.succAbove (Fin.last n)`. -/

section SuccAbove

variable {n : ℕ} (G : DualGraph.{u} (Fin (n + 1))) (i : Fin (n + 1))

/-- Forgetting the `i`-th marking lowers the log-canonical degree of the vertex carrying it by one
and leaves the other log-canonical degrees unchanged. -/
@[simp]
theorem logCanonicalDegree_reindex_succAbove (x : G.Vertex) :
    (G.reindex i.succAbove).logCanonicalDegree x =
      G.logCanonicalDegree x - if G.marking i = x then 1 else 0 :=
  G.logCanonicalDegree_reindex_of_range_eq Fin.succAbove_right_injective (Fin.range_succAbove i) x

/-- Forgetting the first marking lowers the log-canonical degree of the vertex carrying it by one
and leaves the other log-canonical degrees unchanged. -/
@[simp]
theorem logCanonicalDegree_reindex_succ (x : G.Vertex) :
    (G.reindex Fin.succ).logCanonicalDegree x =
      G.logCanonicalDegree x - if G.marking 0 = x then 1 else 0 := by
  rw [← Fin.succAbove_zero, logCanonicalDegree_reindex_succAbove]

/-- Forgetting the last marking lowers the log-canonical degree of the vertex carrying it by one
and leaves the other log-canonical degrees unchanged. -/
@[simp]
theorem logCanonicalDegree_reindex_castSucc (x : G.Vertex) :
    (G.reindex Fin.castSucc).logCanonicalDegree x =
      G.logCanonicalDegree x - if G.marking (Fin.last n) = x then 1 else 0 := by
  rw [← Fin.succAbove_last, logCanonicalDegree_reindex_succAbove]

end SuccAbove

end DualGraph

end TauCeti
