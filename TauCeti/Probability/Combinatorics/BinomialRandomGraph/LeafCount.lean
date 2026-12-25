/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Combinatorics.SimpleGraph.LeafCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Moments of the vertices of degree one in `G(V, p)`

Let `n = |V|` and `r = 1 - p`. This file computes the first two moments of the number of vertices
of degree one of the binomial random graph `G(V, p)` on a finite vertex type, and of the number of
neighbours of degree one of a fixed vertex `v`, the vertices whose only neighbour is `v`. With
`e₁ = (n - 1) p r ^ (n - 2)`, the probability that a given vertex has degree one:

* the number `Dᵥ` of neighbours of degree one of `v` has mean `e₁` and second moment
  `e₁ + (n - 1) (n - 2) p ^ 2 r ^ (2 n - 5)`;
* the number `Y` of vertices of degree one has mean `n e₁` and variance
  `n e₁ (1 - e₁) + n (n - 1) (p r ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 r ^ (2 n - 5) - e₁ ^ 2)`.

These are the moments in the normal approximation of the number of isolated vertices of `G(V, p)`
by its size-bias coupling, which erases the edges at a uniformly chosen vertex `v`: this isolates
`v` and its `Dᵥ` neighbours of degree one, and `Y = ∑ᵥ Dᵥ` (Ross, *Fundamentals of Stein's
method*, Example 3.9 and Theorem 3.17).

The computation rests on the law of the neighbour set of one vertex and the joint law of the
neighbour sets of two distinct vertices `u` and `u'`: each is read off the edges among the `n - 1`,
respectively `2 n - 3`, pairs containing one of them
(`SimpleGraph.binomialRandom_real_setOf_edgeSet_inter_eq`). Both `u` and `u'` have degree one
when they are attached to each other, with probability `p r ^ (2 n - 4)`, or to two vertices
outside `{u, u'}`, with probability `p ^ 2 r ^ (2 n - 5)` for each choice of these vertices.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq`: the neighbour set of `u` is a given set
  `s ∌ u` with probability `p ^ #s * r ^ (n - 1 - #s)`;
* `SimpleGraph.binomialRandom_real_setOf_exists_neighborSet_eq_singleton`: a vertex has degree one
  with probability `e₁`;
* `SimpleGraph.integral_leafNeighborCount`, `SimpleGraph.integral_leafNeighborCount_sq`: the first
  two moments of `Dᵥ`;
* `SimpleGraph.integral_leafCount`, `SimpleGraph.integral_leafCount_sq`,
  `SimpleGraph.variance_leafCount`: the mean, second moment and variance of `Y`.

At `n ≤ 2` the terms carrying the exponent `2 n - 5`, computed in `ℕ`, carry a factor `n - 2` or
`n (n - 1)` that vanishes, so the formulas hold for every finite vertex type.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (p : I)

/-- The non-diagonal pairs containing `u`. -/
private def incPairs [DecidableEq V] (u : V) : Finset (Sym2 V) :=
  (univ.erase u).image fun x => s(u, x)

private theorem mem_incPairs [DecidableEq V] {u : V} {e : Sym2 V} :
    e ∈ incPairs u ↔ ∃ x, x ≠ u ∧ s(u, x) = e := by
  simp [incPairs]

private theorem incPairs_subset_compl_diagSet [DecidableEq V] (u : V) :
    (incPairs u : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_incPairs.1 he
  simpa [eq_comm] using hx

private theorem card_incPairs [DecidableEq V] (u : V) : #(incPairs u) = Fintype.card V - 1 := by
  rw [incPairs, card_image_of_injective _ fun _ _ h => Sym2.congr_right.1 h,
    card_erase_of_mem (mem_univ u), card_univ]

private theorem image_subset_incPairs [DecidableEq V] {u : V} {s : Finset V} (hu : u ∉ s) :
    s.image (fun x => s(u, x)) ⊆ incPairs u := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  exact mem_incPairs.2 ⟨x, fun h => hu (h ▸ hx), rfl⟩

omit [Fintype V] in
private theorem card_image_mk [DecidableEq V] (u : V) (s : Finset V) :
    #(s.image fun x => s(u, x)) = #s :=
  card_image_of_injective _ fun _ _ h => Sym2.congr_right.1 h

/-- The neighbour set of `u` is `s` exactly when the edges among the pairs containing `u` are the
pairs joining `u` to `s`. -/
private theorem neighborSet_eq_iff [DecidableEq V] (G : SimpleGraph V) {u : V} {s : Finset V}
    (hu : u ∉ s) : G.neighborSet u = s ↔
      G.edgeSet ∩ incPairs u = ((s.image fun x => s(u, x) : Finset (Sym2 V)) : Set (Sym2 V)) := by
  constructor
  · intro h
    ext e
    simp only [Set.mem_inter_iff, mem_coe, mem_incPairs, coe_image, Set.mem_image]
    constructor
    · rintro ⟨he, x, -, rfl⟩
      exact ⟨x, by rw [← mem_coe, ← h]; exact he, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x, fun hxu => hu (hxu ▸ hx), rfl⟩
      rw [mem_edgeSet, ← mem_neighborSet, h]
      exact hx
  · intro h
    ext x
    simp only [mem_neighborSet, mem_coe]
    by_cases hx : x = u
    · subst hx
      simp [hu]
    · have hmem := Set.ext_iff.1 h s(u, x)
      simp only [Set.mem_inter_iff, mem_edgeSet, mem_coe, mem_incPairs, coe_image,
        Set.mem_image, Sym2.congr_right] at hmem
      simpa [hx] using hmem

/-- **Neighbourhood laws.** In `G(V, p)` the neighbour set of a vertex `u` is a given finite set
`s` not containing `u` with probability `p ^ #s * (1 - p) ^ (|V| - 1 - #s)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq {u : V} {s : Finset V} (hu : u ∉ s) :
    G(V, p).real {G | G.neighborSet u = s} =
      (p : ℝ) ^ #s * (1 - p : ℝ) ^ (Fintype.card V - 1 - #s) := by
  classical
  simp_rw [neighborSet_eq_iff _ hu]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p (incPairs_subset_compl_diagSet u)
    (image_subset_incPairs hu), card_image_mk, card_incPairs]

/-- Two distinct vertices `u` and `v` have `2 |V| - 3` pairs containing one of them. -/
private theorem card_incPairs_union [DecidableEq V] {u v : V} (huv : u ≠ v) :
    #(incPairs u ∪ incPairs v) = 2 * Fintype.card V - 3 := by
  have hinter : incPairs u ∩ incPairs v = {s(u, v)} := by
    ext e
    simp only [mem_inter, mem_incPairs, mem_singleton]
    constructor
    · rintro ⟨⟨x, -, rfl⟩, y, -, hy⟩
      rcases Sym2.eq_iff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h.symm huv
      · rw [← h]
    · rintro rfl
      exact ⟨⟨v, huv.symm, rfl⟩, u, huv, Sym2.eq_swap⟩
  have h := card_union_add_card_inter (incPairs u) (incPairs v)
  rw [hinter, card_singleton, card_incPairs, card_incPairs] at h
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
  omega

/-- For two distinct vertices `u` and `v` and sets `s ∌ u` and `t ∌ v` that agree on whether `u`
and `v` are adjacent, the neighbour sets of `u` and `v` are `s` and `t` exactly when the edges among
the pairs containing `u` or `v` are the pairs joining `u` to `s` and `v` to `t`. -/
private theorem neighborSet_eq_and_neighborSet_eq_iff [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (huv : u ≠ v) {s t : Finset V} (hu : u ∉ s) (hv : v ∉ t) (hst : v ∈ s ↔ u ∈ t) :
    G.neighborSet u = s ∧ G.neighborSet v = t ↔ G.edgeSet ∩ ↑(incPairs u ∪ incPairs v) =
      ↑((s.image fun x => s(u, x)) ∪ t.image fun x => s(v, x)) := by
  set A := s.image fun x => s(u, x)
  set B := t.image fun x => s(v, x)
  have hA : A ⊆ incPairs u := image_subset_incPairs hu
  have hB : B ⊆ incPairs v := image_subset_incPairs hv
  -- A pair of `A` containing `v` is `s(u, v)`, which then also lies in `B`, and symmetrically.
  have hAB : ∀ e ∈ A, e ∈ incPairs v → e ∈ B := by
    intro e he hev
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨y, -, hy⟩ := mem_incPairs.1 hev
    rcases Sym2.eq_iff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h huv.symm
    · rw [← h]
      exact mem_image.2 ⟨u, hst.1 (h ▸ hx), Sym2.eq_swap⟩
  have hBA : ∀ e ∈ B, e ∈ incPairs u → e ∈ A := by
    intro e he heu
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨y, -, hy⟩ := mem_incPairs.1 heu
    rcases Sym2.eq_iff.1 hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h huv
    · rw [← h]
      exact mem_image.2 ⟨v, hst.2 (h ▸ hx), Sym2.eq_swap⟩
  rw [neighborSet_eq_iff G hu, neighborSet_eq_iff G hv, coe_union, coe_union]
  simp only [Set.ext_iff, Set.mem_inter_iff, Set.mem_union, mem_coe]
  constructor
  · rintro ⟨h₁, h₂⟩ e
    constructor
    · rintro ⟨hE, hI | hJ⟩
      · exact .inl ((h₁ e).1 ⟨hE, hI⟩)
      · exact .inr ((h₂ e).1 ⟨hE, hJ⟩)
    · rintro (he | he)
      · exact ⟨((h₁ e).2 he).1, .inl (hA he)⟩
      · exact ⟨((h₂ e).2 he).1, .inr (hB he)⟩
  · intro h
    refine ⟨fun e => ⟨fun ⟨hE, hI⟩ => ?_, fun he => ⟨((h e).2 (.inl he)).1, hA he⟩⟩,
      fun e => ⟨fun ⟨hE, hJ⟩ => ?_, fun he => ⟨((h e).2 (.inr he)).1, hB he⟩⟩⟩
    · rcases (h e).1 ⟨hE, .inl hI⟩ with he | he
      · exact he
      · exact hBA e he hI
    · rcases (h e).1 ⟨hE, .inr hJ⟩ with he | he
      · exact hAB e he hJ
      · exact he

/-- The joint law of the neighbour sets of two distinct vertices `u` and `v`, for neighbour sets
`s` and `t` that agree on whether `u` and `v` are adjacent. -/
private theorem measureReal_neighborSet_eq_and_neighborSet_eq [DecidableEq V] {u v : V}
    (huv : u ≠ v) {s t : Finset V} (hu : u ∉ s) (hv : v ∉ t) (hst : v ∈ s ↔ u ∈ t) :
    G(V, p).real {G | G.neighborSet u = s ∧ G.neighborSet v = t} =
      (p : ℝ) ^ #(s.image (fun x => s(u, x)) ∪ t.image fun x => s(v, x)) *
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3 -
          #(s.image (fun x => s(u, x)) ∪ t.image fun x => s(v, x))) := by
  have hS : ((incPairs u ∪ incPairs v : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [coe_union]
    exact Set.union_subset (incPairs_subset_compl_diagSet u) (incPairs_subset_compl_diagSet v)
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff _ huv hu hv hst]
  rw [binomialRandom_real_setOf_edgeSet_inter_eq p hS
    (union_subset_union (image_subset_incPairs hu) (image_subset_incPairs hv)),
    card_incPairs_union huv]

omit [Fintype V] in
/-- No vertex is its own only neighbour. -/
private theorem setOf_neighborSet_eq_self (u : V) :
    {G : SimpleGraph V | G.neighborSet u = {u}} = ∅ :=
  Set.eq_empty_of_forall_notMem fun G (h : G.neighborSet u = {u}) =>
    G.notMem_neighborSet_self (by rw [h]; exact Set.mem_singleton u)

omit [Fintype V] in
/-- If the only neighbour of `u` is `u'`, then `u` is a neighbour of `u'`. -/
private theorem measureReal_neighborSet_eq_and_neighborSet_eq_of_ne {u u' w : V} (hw : w ≠ u) :
    G(V, p).real {G | G.neighborSet u = {u'} ∧ G.neighborSet u' = {w}} = 0 := by
  have hempty : {G : SimpleGraph V | G.neighborSet u = {u'} ∧ G.neighborSet u' = {w}} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun G hG => hw ?_
    obtain ⟨h₁, h₂⟩ := hG
    have hadj : G.Adj u' u := ((G.mem_neighborSet u u').1 (h₁ ▸ Set.mem_singleton u')).symm
    rw [← mem_neighborSet, h₂] at hadj
    exact hadj.symm
  rw [hempty, measureReal_empty]

/-- A vertex is attached to a vertex other than itself with probability `p * (1 - p) ^ (|V| - 2)`.
-/
private theorem measureReal_neighborSet_eq_singleton {u w : V} (hw : w ≠ u) :
    G(V, p).real {G | G.neighborSet u = {w}} = p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  classical
  have h := binomialRandom_real_setOf_neighborSet_eq p (s := {w}) (u := u) (by simpa using hw.symm)
  rw [coe_singleton] at h
  rw [h, card_singleton, pow_one, Nat.sub_sub]

/-- Two distinct vertices are attached to each other with probability
`p * (1 - p) ^ (2 |V| - 4)`. -/
private theorem measureReal_neighborSet_eq_and_neighborSet_eq_swap {u v : V} (huv : u ≠ v) :
    G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet v = {u}} =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) := by
  classical
  have h := measureReal_neighborSet_eq_and_neighborSet_eq p huv (s := {v}) (t := {u})
    (by simpa using huv) (by simpa using huv.symm) (by simp)
  have hAB : (({v} : Finset V).image (fun x => s(u, x)) ∪ ({u} : Finset V).image
      fun x => s(v, x)) = {s(u, v)} := by
    simp [Sym2.eq_swap]
  simp only [coe_singleton, hAB, card_singleton, pow_one] at h
  rw [h, show 2 * Fintype.card V - 3 - 1 = 2 * Fintype.card V - 4 by omega]

/-- Two distinct vertices `u` and `v` are attached to vertices `w` and `w'` outside `{u, v}` with
probability `p ^ 2 * (1 - p) ^ (2 |V| - 5)`. -/
private theorem measureReal_neighborSet_eq_and_neighborSet_eq_of_notMem {u v w w' : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) (hw'u : w' ≠ u) (hw'v : w' ≠ v) :
    G(V, p).real {G | G.neighborSet u = {w} ∧ G.neighborSet v = {w'}} =
      p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  classical
  have h := measureReal_neighborSet_eq_and_neighborSet_eq p huv (s := {w}) (t := {w'})
    (by simpa using hwu.symm) (by simpa using hw'v.symm)
    (by simp [hwv.symm, hw'u.symm])
  have hne : s(u, w) ≠ s(v, w') := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact huv h
    · exact hwv h
  have hAB : #(({w} : Finset V).image (fun x => s(u, x)) ∪ ({w'} : Finset V).image
      fun x => s(v, x)) = 2 := by
    rw [image_singleton, image_singleton, ← insert_eq, card_pair hne]
  simp only [coe_singleton, hAB] at h
  rw [h, show 2 * Fintype.card V - 3 - 2 = 2 * Fintype.card V - 5 by omega]

omit [Fintype V] in
/-- An event requiring `u` to be its own only neighbour is null. -/
private theorem measureReal_neighborSet_eq_self_and (u : V) (P : SimpleGraph V → Prop) :
    G(V, p).real {G | G.neighborSet u = {u} ∧ P G} = 0 := by
  have h : {G : SimpleGraph V | G.neighborSet u = {u} ∧ P G} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G (hG : G.neighborSet u = {u} ∧ P G) =>
      (setOf_neighborSet_eq_self u).subset hG.1
  rw [h, measureReal_empty]

omit [Fintype V] in
/-- An event requiring `u` to be its own only neighbour is null. -/
private theorem measureReal_and_neighborSet_eq_self (u : V) (P : SimpleGraph V → Prop) :
    G(V, p).real {G | P G ∧ G.neighborSet u = {u}} = 0 := by
  have h : {G : SimpleGraph V | P G ∧ G.neighborSet u = {u}} = ∅ :=
    Set.eq_empty_of_forall_notMem fun G (hG : P G ∧ G.neighborSet u = {u}) =>
      (setOf_neighborSet_eq_self u).subset hG.2
  rw [h, measureReal_empty]

/-- The number of vertices outside a pair of distinct vertices. -/
private theorem cast_card_compl_pair [DecidableEq V] {u v : V} (huv : u ≠ v) :
    ((#({u, v}ᶜ : Finset V) : ℕ) : ℝ) = Fintype.card V - 2 := by
  rw [card_compl, card_pair huv,
    Nat.cast_sub (Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩ : 1 < Fintype.card V), Nat.cast_two]

/-- A vertex `u` is attached to some vertex with probability `(|V| - 1) p (1 - p) ^ (|V| - 2)`,
as a sum over the vertex it is attached to. -/
private theorem sum_measureReal_neighborSet_eq_singleton (u : V) :
    ∑ w, G(V, p).real {G | G.neighborSet u = {w}} =
      (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
  classical
  rw [← add_sum_erase _ _ (mem_univ u), setOf_neighborSet_eq_self, measureReal_empty, zero_add,
    sum_congr rfl fun w hw => measureReal_neighborSet_eq_singleton p (ne_of_mem_erase hw),
    sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨u⟩), Nat.cast_one]

/-- **Probability of degree one.** In `G(V, p)` a vertex has degree one with probability
`(|V| - 1) p (1 - p) ^ (|V| - 2)`. -/
theorem binomialRandom_real_setOf_exists_neighborSet_eq_singleton (u : V) :
    G(V, p).real {G | ∃ w, G.neighborSet u = {w}} =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  have hunion : {G : SimpleGraph V | ∃ w, G.neighborSet u = {w}} =
      ⋃ w ∈ (univ : Finset V), {G | G.neighborSet u = {w}} := by
    ext G
    simp
  have hdisj : ((univ : Finset V) : Set V).PairwiseDisjoint
      fun w => {G : SimpleGraph V | G.neighborSet u = {w}} := by
    intro w _ w' _ hww'
    refine Set.disjoint_left.2 fun G (h : G.neighborSet u = {w}) (h' : G.neighborSet u = {w'}) =>
      hww' (Set.singleton_eq_singleton_iff.1 (h.symm.trans h'))
  rw [hunion, measureReal_biUnion_finset hdisj fun _ _ => .of_discrete,
    sum_measureReal_neighborSet_eq_singleton, mul_assoc]

/-- Two distinct vertices `u` and `u'` both have degree one with probability
`p (1 - p) ^ (2 |V| - 4) + (|V| - 2) ^ 2 p ^ 2 (1 - p) ^ (2 |V| - 5)`, as a sum over the vertices
they are attached to: either to each other, or to two vertices outside `{u, u'}`. -/
private theorem sum_sum_measureReal_neighborSet_eq_and_neighborSet_eq {u u' : V} (huu' : u ≠ u') :
    ∑ v, ∑ v', G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
        (Fintype.card V - 2) ^ 2 * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
  classical
  -- A vertex attached to `u'` other than `u` makes `u'` adjacent to two vertices.
  have hzero {v v' : V} (hv : v ≠ u') (hv' : v' = u) :
      G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} = 0 := by
    rw [hv', show {G : SimpleGraph V | G.neighborSet u = {v} ∧ G.neighborSet u' = {u}} =
      {G | G.neighborSet u' = {u} ∧ G.neighborSet u = {v}} from Set.ext fun _ => and_comm]
    exact measureReal_neighborSet_eq_and_neighborSet_eq_of_ne p hv
  -- For `v` outside `{u, u'}` only the vertices `v'` outside `{u, u'}` contribute.
  have hout {v : V} (hv : v ∈ ({u, u'}ᶜ : Finset V)) :
      ∑ v', G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} =
        (Fintype.card V - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hv
    rw [← sum_add_sum_compl {u, u'}, sum_pair huu', hzero hv.2 rfl,
      measureReal_and_neighborSet_eq_self, zero_add, zero_add,
      sum_congr rfl fun v' hv' => by
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at hv'
        exact measureReal_neighborSet_eq_and_neighborSet_eq_of_notMem p huu' hv.1 hv.2 hv'.1
          hv'.2,
      sum_const, nsmul_eq_mul, cast_card_compl_pair huu']
  rw [← sum_add_sum_compl {u, u'}, sum_pair huu', sum_congr rfl fun v hv => hout hv, sum_const,
    nsmul_eq_mul, cast_card_compl_pair huu',
    sum_eq_zero fun v' _ => measureReal_neighborSet_eq_self_and p u _, zero_add,
    sum_eq_single u (fun v' _ hv' => measureReal_neighborSet_eq_and_neighborSet_eq_of_ne p hv')
      (fun h => absurd (mem_univ u) h),
    measureReal_neighborSet_eq_and_neighborSet_eq_swap p huu']
  ring

/-- The second moments of the attachment indicators: the expected product of the numbers of
vertices attached to `v` and to `v'`. -/
private theorem integral_leafNeighborCount_mul (v v' : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) * G.leafNeighborCount v' ∂G(V, p) =
      ∑ u, ∑ u', G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} := by
  simp_rw [leafNeighborCount_eq_sum_indicator, sum_mul_sum, ← Pi.mul_apply (f := Set.indicator _ _),
    ← Set.inter_indicator_one]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun u' _ => ?_
  rw [integral_indicator_one (.of_discrete)]
  rfl

/-- **Mean number of neighbours of degree one.** In `G(V, p)` the expected number of vertices
whose only neighbour is `v` is `(|V| - 1) p (1 - p) ^ (|V| - 2)`. -/
theorem integral_leafNeighborCount (v : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) ∂G(V, p) =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  classical
  simp_rw [leafNeighborCount_eq_sum_indicator]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp_rw [integral_indicator_one (.of_discrete)]
  rw [← add_sum_erase _ _ (mem_univ v), setOf_neighborSet_eq_self, measureReal_empty, zero_add,
    sum_congr rfl fun u hu => measureReal_neighborSet_eq_singleton p (ne_of_mem_erase hu).symm,
    sum_const, card_erase_of_mem (mem_univ v), card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.2 ⟨v⟩)]
  push_cast
  ring

/-- **Second moment of the number of neighbours of degree one.** In `G(V, p)` the expected square
of the number of vertices whose only neighbour is `v` is
`e₁ + (|V| - 1) (|V| - 2) p ^ 2 (1 - p) ^ (2 |V| - 5)`, where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)`
is its mean. -/
theorem integral_leafNeighborCount_sq (v : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) ^ 2 ∂G(V, p) =
      (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
        (Fintype.card V - 1) * (Fintype.card V - 2) * p ^ 2 *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  classical
  -- Only distinct vertices `u, u'` both attached to `v` contribute; `u = u'` gives the mean.
  have hrow {u : V} (hu : u ∈ univ.erase v) :
      ∑ u', G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v}} =
        p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
          (Fintype.card V - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    have huv : u ≠ v := ne_of_mem_erase hu
    rw [← sum_add_sum_compl {u, v}, sum_pair huv]
    simp only [and_self]
    rw [measureReal_neighborSet_eq_singleton p huv.symm, measureReal_and_neighborSet_eq_self,
      add_zero, sum_congr rfl fun u' hu' => by
        simp only [mem_compl, mem_insert, mem_singleton, not_or] at hu'
        exact measureReal_neighborSet_eq_and_neighborSet_eq_of_notMem p (Ne.symm hu'.1)
          huv.symm (Ne.symm hu'.2) huv.symm (Ne.symm hu'.2),
      sum_const, nsmul_eq_mul, cast_card_compl_pair huv]
  simp_rw [sq]
  rw [integral_leafNeighborCount_mul, ← add_sum_erase _ _ (mem_univ v),
    sum_eq_zero fun u' _ => measureReal_neighborSet_eq_self_and p v _, zero_add,
    sum_congr rfl fun u hu => hrow hu, sum_const, card_erase_of_mem (mem_univ v), card_univ,
    nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨v⟩), Nat.cast_one]
  ring

/-- **Mean number of vertices of degree one.** In `G(V, p)` the expected number of vertices of
degree one is `|V| e₁`, where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)` is the probability that a
given vertex has degree one. -/
theorem integral_leafCount :
    ∫ G, (G.leafCount : ℝ) ∂G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
  simp_rw [← sum_leafNeighborCount, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  simp_rw [integral_leafNeighborCount]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The second moment of the number of vertices of degree one, as a sum over pairs `(u, u')` of
vertices of the probabilities that they are attached to given vertices `v` and `v'`. -/
private theorem integral_leafCount_sq_eq_sum :
    ∫ G, (G.leafCount : ℝ) ^ 2 ∂G(V, p) = ∑ u, ∑ u', ∑ v, ∑ v',
      G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} := by
  simp_rw [← sum_leafNeighborCount, Nat.cast_sum, sq, sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  rw [sum_congr rfl fun v _ => (integral_finsetSum _ fun _ _ => Integrable.of_finite).trans
    (sum_congr rfl fun v' _ => integral_leafNeighborCount_mul p v v')]
  -- Sum first over the attachment vertices `v, v'` of a pair of vertices `u, u'`.
  calc _ = ∑ v, ∑ u, ∑ v', ∑ u',
        G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u, ∑ v, ∑ v', ∑ u',
        G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} := sum_comm
    _ = ∑ u, ∑ v, ∑ u', ∑ v',
        G(V, p).real {G | G.neighborSet u = {v} ∧ G.neighborSet u' = {v'}} :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

/-- **Second moment of the number of vertices of degree one.** In `G(V, p)` the expected square of
the number of vertices of degree one is
`|V| e₁ + |V| (|V| - 1) (p (1 - p) ^ (2 |V| - 4) + (|V| - 2) ^ 2 p ^ 2 (1 - p) ^ (2 |V| - 5))`,
where `e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)`. The second summand counts the ordered pairs of
distinct vertices of degree one: attached to each other, or to vertices outside the pair. -/
theorem integral_leafCount_sq :
    ∫ G, (G.leafCount : ℝ) ^ 2 ∂G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
          (Fintype.card V - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
  classical
  -- For `u' = u` the two attachment vertices agree.
  have hdiag (u : V) : ∑ v, ∑ v', G(V, p).real {G | G.neighborSet u = {v} ∧
      G.neighborSet u = {v'}} =
        (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := by
    rw [← sum_measureReal_neighborSet_eq_singleton p u]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single v (fun v' _ hv' => ?_) (fun h => absurd (mem_univ v) h)]
    · simp only [and_self]
    have h : {G : SimpleGraph V | G.neighborSet u = {v} ∧ G.neighborSet u = {v'}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun G (hG : G.neighborSet u = {v} ∧ _) =>
        hv' (Set.singleton_eq_singleton_iff.1 (hG.1.symm.trans hG.2)).symm
    rw [h, measureReal_empty]
  rw [integral_leafCount_sq_eq_sum, sum_congr rfl fun u _ => (add_sum_erase _ _ (mem_univ u)).symm]
  simp_rw [hdiag]
  rw [sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun u' hu' =>
      sum_sum_measureReal_neighborSet_eq_and_neighborSet_eq p (ne_of_mem_erase hu').symm)]
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · simp
  rw [Nat.cast_sub (Fintype.card_pos_iff.2 ⟨v⟩), Nat.cast_one]
  ring

/-- **Variance of the number of vertices of degree one.** In `G(V, p)`, with
`e₁ = (|V| - 1) p (1 - p) ^ (|V| - 2)` the probability that a given vertex has degree one, the
number of vertices of degree one has variance
`|V| e₁ (1 - e₁) + |V| (|V| - 1) (c - e₁ ^ 2)`, where
`c = p (1 - p) ^ (2 |V| - 4) + (|V| - 2) ^ 2 p ^ 2 (1 - p) ^ (2 |V| - 5)` is the probability that
two given distinct vertices both have degree one. -/
theorem variance_leafCount :
    variance (fun G : SimpleGraph V => (G.leafCount : ℝ)) G(V, p) =
      Fintype.card V * ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) *
          (1 - (Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * (Fintype.card V - 1) * (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
          (Fintype.card V - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) -
          ((Fintype.card V - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) ^ 2) := by
  rw [variance_eq_sub MemLp.of_discrete]
  simp only [Pi.pow_apply]
  rw [integral_leafCount_sq, integral_leafCount]
  ring

end SimpleGraph
