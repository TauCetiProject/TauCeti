/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.GroupTheory.GroupAction.Primitive.OrbitalGraph
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Metric
import TauCeti.Combinatorics.SimpleGraph.MooreBound

/-!
# Distinguishers and Babai's bound for uniprimitive groups

Let a group `G` act on a finite set `α` of `n` points. A point `z` *distinguishes* `x` from `y`
when no element of `G` that fixes `z` carries `x` to `y`, that is, when `(x, z)` and `(y, z)` lie in
different orbits of `G` on pairs. If `g` carries `x` to `y`, every point distinguishing `x` from `y`
is moved by `g`, so a lower bound for the number of distinguishers bounds the number of points
moved by a group element.

Babai proved that in a primitive action that is not doubly transitive any two distinct points have
at least `√n / 2` distinguishers. This file proves his theorem, in the form `n ≤ 4 * d ^ 2` where
`d` is the number of points distinguishing the given pair.

## The proof

Write `D(a, b)` for the set of points distinguishing `a` from `b`. Its size is constant on the
orbits of pairs, and `D(a, c) ⊆ D(a, b) ∪ D(b, c)`. So if `D(x, y)` has `d` elements, then
`#D(a, b) ≤ k * d` for points `a`, `b` at distance `k` in the orbital graph `Γ` of `(x, y)`, which
is connected since the action is primitive.

* *Every distance in `Γ` is at most two.* It is enough to find a pair with `√n` distinguishers. For
  distinct `x` and `z` the orbit `O` of `x` under the stabilizer of `z` satisfies `n ≤ (n - #O) ^ 2`
  (`MulAction.card_le_sq_card_filter_notMem_orbit_stabilizer`). To see this, let `Δ` be the orbital
  graph of `(z, x)`. If `Δ` is not complete, its complement is connected; it then has diameter two,
  because `G` is transitive on the edges of `Δ` and one of them joins two points with a common
  neighbour in the complement. So `n ≤ w ^ 2 + 1` for the degree `w` of the complement, and
  `O` misses `z` and its `w` neighbours. If `Δ` is complete, then `O` has `(n - 1) / 2` points,
  since the action is not doubly transitive. Now average over `y` the number of points
  distinguishing `x` from `y`.
* *Some distance in `Γ` is at least three.* Then some `a` and `b` are at distance exactly three.
  Their neighbourhoods are disjoint and consist of points distinguishing `a` from `b`, so
  `2 * k ≤ 3 * d` for the degree `k` of `Γ`. On the other hand `n - 1 ≤ k * d`: a point `z ≠ a`
  distinguishes `a` from one of its neighbours, as otherwise the orbit of `a` under the stabilizer
  of `z` would be closed under adjacency in the connected graph `Γ`.

The second estimate replaces Babai's count along a spanning tree of the suborbits.

## Main definitions

* `MulAction.orbitalDistinguishers G x y`: the finset of the points distinguishing `x` from `y`.

## Main results

* `MulAction.smul_ne_of_mem_orbitalDistinguishers`: the points distinguishing `x` from `g • x` are
  moved by `g`.
* `MulAction.exists_card_le_sq_card_orbitalDistinguishers`: in a primitive action that is not
  doubly transitive, every point `x` has at least `√n` points distinguishing it from some `y`.
* `MulAction.card_le_four_mul_sq_card_orbitalDistinguishers` and
  `MulAction.sqrt_card_div_two_le_card_orbitalDistinguishers`: **Babai's theorem**.
* `MulAction.card_le_four_mul_sq_card_filter_smul_ne`: under the same hypotheses, a group element
  that acts nontrivially moves at least `√n / 2` points.

## References

* L. Babai, *On the order of uniprimitive permutation groups*, Ann. of Math. 113 (1981), 553–568.
* L. Babai, *Primitive coherent configurations and the order of uniprimitive permutation groups*,
  notes with an appendix by T. Hayes, 2018,
  <http://people.cs.uchicago.edu/~laci/papers/uni-update.pdf>.
-/

public section

open Finset

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α] [Fintype α] {x y z a b : α}

/-! ### Distinguishers -/

section Defs

variable (G) in
open Classical in
/-- The points **distinguishing** `x` from `y` in the action of `G`: the points `z` such that `x`
and `y` lie in different orbits of the stabilizer of `z`. -/
noncomputable def orbitalDistinguishers (x y : α) : Finset α :=
  {z | y ∉ orbit (stabilizer G z) x}

/-- A point distinguishes `x` from `y` when `y` is not in the orbit of `x` under its stabilizer. -/
theorem mem_orbitalDistinguishers_iff_notMem_orbit :
    z ∈ orbitalDistinguishers G x y ↔ y ∉ orbit (stabilizer G z) x := by
  simp [orbitalDistinguishers]

/-- A point distinguishes `x` from `y` when no group element fixing it carries `x` to `y`. -/
theorem mem_orbitalDistinguishers :
    z ∈ orbitalDistinguishers G x y ↔ ∀ g : G, g • z = z → g • x ≠ y := by
  simp [mem_orbitalDistinguishers_iff_notMem_orbit, mem_orbit_iff, Subgroup.smul_def]

theorem notMem_orbitalDistinguishers :
    z ∉ orbitalDistinguishers G x y ↔ ∃ g : G, g • z = z ∧ g • x = y := by
  simp [mem_orbitalDistinguishers]

variable (G) in
/-- No point distinguishes a point from itself. -/
@[simp]
theorem orbitalDistinguishers_self (x : α) : orbitalDistinguishers G x x = ∅ :=
  eq_empty_of_forall_notMem fun _ ↦
    notMem_orbitalDistinguishers.2 ⟨1, one_smul G _, one_smul G _⟩

variable (G) in
/-- The points distinguishing `x` from `y` also distinguish `y` from `x`. -/
theorem orbitalDistinguishers_comm (x y : α) :
    orbitalDistinguishers G x y = orbitalDistinguishers G y x := by
  ext z
  rw [mem_orbitalDistinguishers_iff_notMem_orbit, mem_orbitalDistinguishers_iff_notMem_orbit,
    mem_orbit_symm]

variable (G) in
/-- Each of two distinct points distinguishes them. -/
theorem left_mem_orbitalDistinguishers (hxy : x ≠ y) : x ∈ orbitalDistinguishers G x y :=
  mem_orbitalDistinguishers.2 fun _ hg ↦ hg.trans_ne hxy

variable (G) in
/-- Each of two distinct points distinguishes them. -/
theorem right_mem_orbitalDistinguishers (hxy : x ≠ y) : y ∈ orbitalDistinguishers G x y :=
  orbitalDistinguishers_comm G y x ▸ left_mem_orbitalDistinguishers G hxy.symm

@[simp]
theorem orbitalDistinguishers_eq_empty_iff : orbitalDistinguishers G x y = ∅ ↔ x = y := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  by_contra hxy
  exact notMem_empty x (h ▸ left_mem_orbitalDistinguishers G hxy)

/-- A group element `g` moves every point that distinguishes `x` from `g • x`. -/
theorem smul_ne_of_mem_orbitalDistinguishers {g : G} (hz : z ∈ orbitalDistinguishers G x (g • x)) :
    g • z ≠ z :=
  fun hgz ↦ mem_orbitalDistinguishers.1 hz g hgz rfl

/-- The points distinguishing `g • x` from `g • y` are the translates of those distinguishing `x`
from `y`. -/
@[simp]
theorem smul_mem_orbitalDistinguishers_smul (g : G) :
    g • z ∈ orbitalDistinguishers G (g • x) (g • y) ↔ z ∈ orbitalDistinguishers G x y := by
  rw [← not_iff_not, notMem_orbitalDistinguishers, notMem_orbitalDistinguishers]
  refine ⟨fun ⟨k, hkz, hkx⟩ ↦ ⟨g⁻¹ * k * g, ?_, ?_⟩, fun ⟨k, hkz, hkx⟩ ↦ ⟨g * k * g⁻¹, ?_, ?_⟩⟩ <;>
    simp [mul_smul, *]

/-- The number of points distinguishing `x` from `y` depends only on the orbit of the pair. -/
@[simp]
theorem card_orbitalDistinguishers_smul (g : G) (x y : α) :
    #(orbitalDistinguishers G (g • x) (g • y)) = #(orbitalDistinguishers G x y) :=
  (card_equiv (toPerm g) fun z ↦ by
    simp [-smul_mem_orbitalDistinguishers_smul,
      (smul_mem_orbitalDistinguishers_smul (x := x) (y := y) (z := z) g)]).symm

/-- A point distinguishing `x` from `z` distinguishes `x` from `y` or `y` from `z`. -/
theorem orbitalDistinguishers_subset_union [DecidableEq α] (x y z : α) :
    orbitalDistinguishers G x z ⊆
      orbitalDistinguishers G x y ∪ orbitalDistinguishers G y z := by
  intro w hw
  by_contra h
  rw [mem_union, not_or, notMem_orbitalDistinguishers, notMem_orbitalDistinguishers] at h
  obtain ⟨⟨g, hg, rfl⟩, k, hk, rfl⟩ := h
  exact mem_orbitalDistinguishers.1 hw (k * g) (by rw [mul_smul, hg, hk]) (mul_smul k g x)

end Defs

/-! ### Distinguishers along an orbital graph -/

section Walk

/-- Adjacent points of the orbital graph of `(x, y)` have as many distinguishers as `x` and `y`. -/
theorem card_orbitalDistinguishers_eq_of_adj (h : (orbitalGraph G x y).Adj a b) :
    #(orbitalDistinguishers G a b) = #(orbitalDistinguishers G x y) := by
  obtain ⟨-, ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩⟩ := orbitalGraph_adj.1 h
  · exact card_orbitalDistinguishers_smul g x y
  · rw [orbitalDistinguishers_comm, card_orbitalDistinguishers_smul]

/-- The number of points distinguishing the ends of a walk in the orbital graph of `(x, y)` is at
most the length of the walk times the number of points distinguishing `x` from `y`. -/
theorem card_orbitalDistinguishers_le_length_mul (p : (orbitalGraph G x y).Walk a b) :
    #(orbitalDistinguishers G a b) ≤ p.length * #(orbitalDistinguishers G x y) := by
  classical
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    calc #(orbitalDistinguishers G u w)
        ≤ #(orbitalDistinguishers G u v) + #(orbitalDistinguishers G v w) :=
          (card_le_card (orbitalDistinguishers_subset_union u v w)).trans (card_union_le _ _)
      _ ≤ #(orbitalDistinguishers G x y) + p.length * #(orbitalDistinguishers G x y) :=
          Nat.add_le_add (card_orbitalDistinguishers_eq_of_adj h).le ih
      _ = (SimpleGraph.Walk.cons h p).length * #(orbitalDistinguishers G x y) := by
          rw [SimpleGraph.Walk.length_cons]; ring

/-- In a primitive action, the number of points distinguishing `a` from `b` is at most their
distance in the orbital graph of `(x, y)` times the number of points distinguishing `x` from `y`. -/
theorem card_orbitalDistinguishers_le_dist_mul [IsPreprimitive G α] (hxy : x ≠ y) (a b : α) :
    #(orbitalDistinguishers G a b) ≤
      (orbitalGraph G x y).dist a b * #(orbitalDistinguishers G x y) := by
  obtain ⟨p, hp⟩ := (connected_orbitalGraph (G := G) hxy).exists_walk_length_eq_dist a b
  exact hp ▸ card_orbitalDistinguishers_le_length_mul p

/-- If two points are at distance three in the orbital graph of `(x, y)`, their neighbourhoods are
disjoint sets of points distinguishing them. -/
private theorem degree_add_degree_le_of_dist_eq_three {a b : α}
    [Fintype ((orbitalGraph G x y).neighborSet a)] [Fintype ((orbitalGraph G x y).neighborSet b)]
    (h : (orbitalGraph G x y).dist a b = 3) :
    (orbitalGraph G x y).degree a + (orbitalGraph G x y).degree b ≤
      #(orbitalDistinguishers G a b) := by
  classical
  have hno (c : α) (hac : (orbitalGraph G x y).Adj a c) (hbc : (orbitalGraph G x y).Adj b c) :
      False := by
    have := hac.dist_le_two hbc.symm
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_union_of_disjoint (disjoint_left.2 fun c hac hbc ↦
      hno c (by simpa using hac) (by simpa using hbc))]
  refine card_le_card fun c hc ↦ mem_orbitalDistinguishers.2 fun g hgc hgab ↦ ?_
  have hiff : (orbitalGraph G x y).Adj b c ↔ (orbitalGraph G x y).Adj a c := by
    simpa [hgab, hgc] using orbitalGraph_adj_smul_smul (x := x) (y := y) (a := a) (b := c) g
  simp only [mem_union, SimpleGraph.mem_neighborFinset, hiff, or_self] at hc
  exact hno c hc (hiff.2 hc)

end Walk

/-! ### Orbits of a point stabilizer -/

section Suborbit

omit [Fintype α] in
/-- If the orbital graph of `(z, x)` is not complete, then every point is within two steps of `z` in
its complement. -/
private theorem eccent_compl_orbitalGraph_le_two [IsPreprimitive G α]
    (hzx : z ≠ x) (htop : orbitalGraph G z x ≠ ⊤) : (orbitalGraph G z x)ᶜ.eccent z ≤ 2 := by
  classical
  set Δ := orbitalGraph G z x with hΔ
  have hact (g : G) ⦃a b : α⦄ (h : Δᶜ.Adj a b) : Δᶜ.Adj (g • a) (g • b) := by
    simpa [SimpleGraph.compl_adj, hΔ] using h
  have hadj : Δ.Adj z x := orbitalGraph_adj_self G hzx
  have hconn : Δᶜ.Preconnected :=
    SimpleGraph.preconnected_of_isPreprimitive hact (by simpa using htop)
  -- Some edge of `Δ`, hence every edge, joins two points with a common neighbour in `Δᶜ`.
  obtain ⟨u, v, w, hvu, hvw, huw, hne⟩ := hconn.exists_adj_adj_not_adj_ne fun h ↦
    (SimpleGraph.compl_adj Δ z x).1 (h ▸ hzx : Δᶜ.Adj z x) |>.2 hadj
  have huw' : Δ.Adj u w := by simpa [SimpleGraph.compl_adj, hne] using huw
  have hcommon {b : α} (hb : Δ.Adj z b) : ∃ c, Δᶜ.Adj z c ∧ Δᶜ.Adj c b := by
    have key {u w : α} (h : ∃ g : G, g • z = u ∧ g • x = w) (hvu : Δᶜ.Adj v u)
        (hvw : Δᶜ.Adj v w) : ∃ c, Δᶜ.Adj z c ∧ Δᶜ.Adj c x := by
      obtain ⟨g, rfl, rfl⟩ := h
      exact ⟨g⁻¹ • v, by simpa using hact g⁻¹ hvu.symm, by simpa using hact g⁻¹ hvw⟩
    obtain ⟨c, hzc, hcx⟩ : ∃ c, Δᶜ.Adj z c ∧ Δᶜ.Adj c x :=
      ((orbitalGraph_adj_of_ne hzx).1 huw').elim (key · hvu hvw) (key · hvw hvu)
    obtain ⟨g, hz, hx⟩ | ⟨g, hz, hx⟩ := (orbitalGraph_adj_of_ne hzx).1 hb
    · exact ⟨g • c, by simpa [hz] using hact g hzc, by simpa [hx] using hact g hcx⟩
    · exact ⟨g • c, by simpa [hx] using (hact g hcx).symm, by simpa [hz] using (hact g hzc).symm⟩
  refine (SimpleGraph.eccent_le_iff _ _).2 fun b ↦ ?_
  rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hconn z b)]
  norm_cast
  by_cases hb : Δ.Adj z b
  · obtain ⟨c, hzc, hcb⟩ := hcommon hb
    exact hzc.dist_le_two hcb
  · by_cases hbz : z = b
    · simp [hbz]
    · have := SimpleGraph.dist_eq_one_iff_adj.2 ((SimpleGraph.compl_adj Δ z b).2 ⟨hbz, hb⟩)
      omega

/-- If the orbital graph of `(z, x)` is not complete, then the points outside the orbit of `x`
under the stabilizer of `z` are at least `√n` in number. -/
private theorem card_le_sq_of_orbitalGraph_ne_top [IsPreprimitive G α]
    [DecidablePred (· ∈ orbit (stabilizer G z) x)]
    (hzx : z ≠ x) (htop : orbitalGraph G z x ≠ ⊤) :
    Fintype.card α ≤ #{b | b ∉ orbit (stabilizer G z) x} ^ 2 := by
  classical
  set Δ := orbitalGraph G z x with hΔ
  have hact (g : G) ⦃a b : α⦄ (h : Δᶜ.Adj a b) : Δᶜ.Adj (g • a) (g • b) := by
    simpa [SimpleGraph.compl_adj, hΔ] using h
  have hn := SimpleGraph.card_le_mooreBound_of_eccent_le (k := Δᶜ.degree z)
    (fun b ↦ (SimpleGraph.degree_eq_of_pretransitive hact b z).le)
    (eccent_compl_orbitalGraph_le_two hzx htop)
  rw [TauCeti.mooreBound_two] at hn
  -- The orbit of `x` misses `z` and its neighbours in `Δᶜ`.
  have hle : Δᶜ.degree z + 1 ≤ #{b | b ∉ orbit (stabilizer G z) x} := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ z)]
    refine card_le_card fun b hb ↦ mem_filter.2 ⟨mem_univ b, ?_⟩
    rintro ⟨⟨g, hg⟩, rfl⟩
    obtain hb | hb := mem_insert.1 hb
    · exact hzx (smul_left_cancel g ((mem_stabilizer_iff.1 hg).trans hb.symm))
    · refine ((SimpleGraph.compl_adj _ _ _).1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hb)).2 ?_
      exact (orbitalGraph_adj_of_ne hzx).2 (.inl ⟨g, mem_stabilizer_iff.1 hg, rfl⟩)
  nlinarith

variable (G) in
omit [Fintype α] in
/-- The points `a` for which `(a, z)` lies in the orbital of `(z, x)` are as many as the points `b`
for which `(z, b)` does. -/
private theorem ncard_setOf_exists_smul_eq [Finite α] [IsPretransitive G α] (z x : α) :
    {a | ∃ g : G, g • z = a ∧ g • x = z}.ncard = (orbit (stabilizer G z) x).ncard := by
  obtain ⟨g, hg⟩ := exists_smul_eq G x z
  rw [ncard_orbit_stabilizer_comm, ← Set.ncard_smul_set g (orbit _ z)]
  congr 1
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl, hk⟩
    exact ⟨⟨g⁻¹ * k, by rw [mem_stabilizer_iff, mul_smul, hk, ← hg, inv_smul_smul]⟩,
      mul_smul g⁻¹ k z⟩
  · rintro ⟨k, hk⟩
    exact ⟨g * k, (mul_smul g k z).trans (eq_inv_smul_iff.1 hk),
      by rw [mul_smul, mem_stabilizer_iff.1 k.property, hg]⟩

/-- If the orbital graph of `(z, x)` is complete and the action is not doubly transitive, then the
points outside the orbit of `x` under the stabilizer of `z` are at least `√n` in number: that orbit
has `(n - 1) / 2` points. -/
private theorem card_le_sq_of_orbitalGraph_eq_top [IsPretransitive G α]
    [DecidablePred (· ∈ orbit (stabilizer G z) x)]
    (h2 : ¬IsMultiplyPretransitive G α 2) (hzx : z ≠ x) (htop : orbitalGraph G z x = ⊤) :
    Fintype.card α ≤ #{b | b ∉ orbit (stabilizer G z) x} ^ 2 := by
  classical
  let r (a b : α) : Prop := ∃ g : G, g • z = a ∧ g • x = b
  have hr {a b : α} (g : G) (h : r a b) : r (g • a) (g • b) := by
    obtain ⟨k, rfl, rfl⟩ := h
    exact ⟨g * k, mul_smul g k z, mul_smul g k x⟩
  have hr' {a b : α} (g : G) : r (g • a) (g • b) ↔ r a b :=
    ⟨fun h ↦ by simpa using hr g⁻¹ h, hr g⟩
  have hor {a b : α} (hab : a ≠ b) : r a b ∨ r b a :=
    (orbitalGraph_adj_of_ne hzx).1 (htop ▸ hab : (orbitalGraph G z x).Adj a b)
  -- The orbital is not symmetric, as the action is not doubly transitive.
  have hasymm {a b : α} (hab : r a b) : ¬r b a := by
    intro hba
    have hxz : r x z := by
      obtain ⟨g, rfl, rfl⟩ := hab
      exact (hr' g).1 hba
    refine h2 (is_two_pretransitive_iff.2 fun {a b c d} hab hcd ↦ ?_)
    have hall {a b : α} (hab : a ≠ b) : r a b :=
      (hor hab).elim id fun ⟨g, hb, ha⟩ ↦ ha ▸ hb ▸ hr g hxz
    obtain ⟨g, rfl, rfl⟩ := hall hab
    obtain ⟨k, rfl, rfl⟩ := hall hcd
    exact ⟨k * g⁻¹, by simp [mul_smul], by simp [mul_smul]⟩
  have horbit (b : α) : b ∈ orbit (stabilizer G z) x ↔ r z b :=
    ⟨fun ⟨g, hg⟩ ↦ ⟨g, g.property, hg⟩, fun ⟨g, hz, hx⟩ ↦ ⟨⟨g, hz⟩, hx⟩⟩
  have hdeg : #{b | r z b} = #{a | r a z} := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_filter_univ, coe_filter_univ,
      ncard_setOf_exists_smul_eq G z x]
    simp_rw [← horbit]
    rw [Set.ofPred_mem_eq]
  simp only [horbit]
  have hsplit : (univ : Finset α).filter (¬r z ·) = insert z ({a | r a z} : Finset α) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    refine ⟨fun hb ↦ or_iff_not_imp_left.2 fun hbz ↦ (hor hbz).resolve_right hb, ?_⟩
    rintro (rfl | hb)
    · exact fun ⟨g, hz, hx⟩ ↦ hzx (smul_left_cancel g (hz.trans hx.symm))
    · exact hasymm hb
  have hz : z ∉ ({a | r a z} : Finset α) := fun h ↦
    hasymm (mem_filter.1 h).2 (mem_filter.1 h).2
  have hn := card_filter_add_card_filter_not (s := (univ : Finset α)) (r z ·)
  rw [hsplit, card_insert_of_notMem hz, hdeg, card_univ] at hn
  rw [hsplit, card_insert_of_notMem hz]
  nlinarith

/-- In a primitive action on `n` points that is not doubly transitive, an orbit of the stabilizer
of `z` on the points other than `z` misses at least `√n` points. -/
theorem card_le_sq_card_filter_notMem_orbit_stabilizer [IsPreprimitive G α]
    [DecidablePred (· ∈ orbit (stabilizer G z) x)]
    (h2 : ¬IsMultiplyPretransitive G α 2) (hzx : z ≠ x) :
    Fintype.card α ≤ #{b | b ∉ orbit (stabilizer G z) x} ^ 2 := by
  classical
  by_cases htop : orbitalGraph G z x = ⊤
  · exact card_le_sq_of_orbitalGraph_eq_top h2 hzx htop
  · exact card_le_sq_of_orbitalGraph_ne_top hzx htop

end Suborbit

/-! ### Babai's theorem -/

section Babai

variable [IsPreprimitive G α]

/-- In a primitive action on `n` points that is not doubly transitive, every point `x` has a
partner `y` with at least `√n` points distinguishing `x` from `y`. -/
theorem exists_card_le_sq_card_orbitalDistinguishers
    (h2 : ¬IsMultiplyPretransitive G α 2) (x : α) :
    ∃ y, Fintype.card α ≤ #(orbitalDistinguishers G x y) ^ 2 := by
  classical
  have : Nontrivial α := not_subsingleton_iff_nontrivial.1 fun _ ↦
    h2 (is_two_pretransitive_iff.2 fun hab ↦ absurd (Subsingleton.elim _ _) hab)
  by_contra! h
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨x⟩
  -- Double count the pairs of points `z`, `y` other than `x` with `z` distinguishing `x` from `y`.
  refine lt_irrefl _ (card_nsmul_lt_card_nsmul_of_lt_of_le (R := ℕ)
    (s := univ.erase x) (t := univ.erase x) (m := (Fintype.card α - 1).sqrt)
    (n := (Fintype.card α - 1).sqrt) (fun z y ↦ z ∈ orbitalDistinguishers G x y) ?_ ?_ ?_)
  · obtain ⟨y, hy⟩ := exists_ne x
    exact ⟨y, mem_erase.2 ⟨hy, mem_univ y⟩⟩
  · intro z hz
    have hle := card_le_sq_card_filter_notMem_orbit_stabilizer h2 (ne_of_mem_erase hz)
    refine Nat.sqrt_lt'.2 (lt_of_lt_of_le (by omega) (hle.trans ?_))
    refine Nat.pow_le_pow_left (card_le_card fun y hy ↦ ?_) 2
    have hy := (mem_filter.1 hy).2
    refine mem_filter.2 ⟨mem_erase.2 ⟨?_, mem_univ y⟩,
      mem_orbitalDistinguishers_iff_notMem_orbit.2 hy⟩
    rintro rfl
    exact hy (mem_orbit_self y)
  · refine fun y _ ↦ (card_le_card (t := orbitalDistinguishers G x y) fun z hz ↦
      (mem_filter.1 hz).2).trans (Nat.le_sqrt'.2 ?_)
    have := h y
    omega

/-- In a primitive action, each point other than `a` distinguishes `a` from one of its neighbours
in the orbital graph of `(x, y)`; so the degree of the graph times the number of points
distinguishing `x` from `y` is at least `n - 1`. -/
private theorem card_le_degree_mul_add_one (hxy : x ≠ y) (a : α)
    [Fintype ((orbitalGraph G x y).neighborSet a)] :
    Fintype.card α ≤ (orbitalGraph G x y).degree a * #(orbitalDistinguishers G x y) + 1 := by
  classical
  have hcover : univ.erase a ⊆
      ((orbitalGraph G x y).neighborFinset a).biUnion (orbitalDistinguishers G a) := by
    intro w hw
    by_contra h
    simp only [mem_biUnion, SimpleGraph.mem_neighborFinset, not_exists, not_and,
      mem_orbitalDistinguishers_iff_notMem_orbit, not_not] at h
    -- Otherwise the orbit of `a` under the stabilizer of `w` is closed under adjacency.
    have hclosed (c : α) (hc : (orbitalGraph G x y).Reachable a c) :
        c ∈ orbit (stabilizer G w) a := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at hc
      induction hc with
      | refl => exact mem_orbit_self a
      | @tail c e _ hce ih =>
        obtain ⟨g, rfl⟩ := ih
        have hae : (orbitalGraph G x y).Adj a ((g : G)⁻¹ • e) := by
          simpa [Subgroup.smul_def] using (orbitalGraph_adj_smul_smul (g : G)⁻¹).2 hce
        simpa [Subgroup.smul_def] using mem_orbit_of_mem_orbit g (h _ hae)
    obtain ⟨g, hg⟩ := hclosed w ((connected_orbitalGraph hxy).preconnected a w)
    exact ne_of_mem_erase hw (smul_left_cancel g ((mem_stabilizer_iff.1 g.property).trans hg.symm))
  have := (card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ fun c hc ↦
    (card_orbitalDistinguishers_eq_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 hc)).le)
  rw [card_erase_of_mem (mem_univ a), card_univ, SimpleGraph.card_neighborFinset_eq_degree] at this
  omega

/-- **Babai's theorem.** In a primitive action on `n` points that is not doubly transitive, the
number `d` of points distinguishing two given distinct points satisfies `n ≤ 4 * d ^ 2`. -/
theorem card_le_four_mul_sq_card_orbitalDistinguishers (h2 : ¬IsMultiplyPretransitive G α 2)
    (hxy : x ≠ y) : Fintype.card α ≤ 4 * #(orbitalDistinguishers G x y) ^ 2 := by
  classical
  have hconn := connected_orbitalGraph (G := G) hxy
  by_cases hdist : ∀ a b, (orbitalGraph G x y).dist a b ≤ 2
  · obtain ⟨b, hb⟩ := exists_card_le_sq_card_orbitalDistinguishers h2 x
    calc Fintype.card α ≤ #(orbitalDistinguishers G x b) ^ 2 := hb
      _ ≤ (2 * #(orbitalDistinguishers G x y)) ^ 2 := Nat.pow_le_pow_left
          ((card_orbitalDistinguishers_le_dist_mul hxy x b).trans
            (Nat.mul_le_mul_right _ (hdist x b))) 2
      _ = 4 * #(orbitalDistinguishers G x y) ^ 2 := by ring
  · push Not at hdist
    obtain ⟨a, b, hab⟩ := hdist
    obtain ⟨p⟩ := hconn.preconnected a b
    obtain ⟨c, -, hc⟩ := p.exists_mem_support_dist_eq (x := a) (j := 3) (by simp) (by omega)
    have hk := degree_add_degree_le_of_dist_eq_three hc
    rw [SimpleGraph.degree_eq_of_pretransitive
      (fun (g : G) _ _ ↦ (orbitalGraph_adj_smul_smul g).2) c a] at hk
    have h3 := hk.trans (card_orbitalDistinguishers_le_dist_mul hxy a c)
    rw [hc] at h3
    have hn := card_le_degree_mul_add_one (G := G) hxy a
    have hd : 0 < #(orbitalDistinguishers G x y) :=
      card_pos.2 ⟨x, left_mem_orbitalDistinguishers G hxy⟩
    nlinarith

/-- **Babai's theorem.** In a primitive action on `n` points that is not doubly transitive, any two
distinct points are distinguished by at least `√n / 2` points. -/
theorem sqrt_card_div_two_le_card_orbitalDistinguishers (h2 : ¬IsMultiplyPretransitive G α 2)
    (hxy : x ≠ y) : √(Fintype.card α) / 2 ≤ #(orbitalDistinguishers G x y) := by
  rw [div_le_iff₀ two_pos]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : (Fintype.card α : ℝ) ≤ 4 * (#(orbitalDistinguishers G x y) : ℝ) ^ 2 :=
    mod_cast card_le_four_mul_sq_card_orbitalDistinguishers h2 hxy
  linarith

/-- In a primitive action on `n` points that is not doubly transitive, the number `k` of points
moved by a group element that acts nontrivially satisfies `n ≤ 4 * k ^ 2`. -/
theorem card_le_four_mul_sq_card_filter_smul_ne [DecidableEq α]
    (h2 : ¬IsMultiplyPretransitive G α 2) {g : G} (hg : g • x ≠ x) :
    Fintype.card α ≤ 4 * #{z : α | g • z ≠ z} ^ 2 := by
  refine (card_le_four_mul_sq_card_orbitalDistinguishers h2 hg.symm).trans ?_
  gcongr
  exact fun z hz ↦ mem_filter.2 ⟨mem_univ z, smul_ne_of_mem_orbitalDistinguishers hz⟩

end Babai

end MulAction
