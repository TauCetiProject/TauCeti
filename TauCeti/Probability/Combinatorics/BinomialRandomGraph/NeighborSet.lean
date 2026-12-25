/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Neighbourhoods in `G(V, p)` and second moments of vertex counts

This file computes the law of the neighbourhoods of one or two vertices of the binomial random graph
`G(V, p)` on a finite vertex type with `n` vertices, and from it the first two moments of the
counts of isolated vertices and of vertices of degree one.

* The neighbourhood of a vertex `u` is a prescribed set `S ∌ u` with probability
  `p ^ #S * (1 - p) ^ (n - 1 - #S)`. For two distinct vertices `u, w` and sets `S, T` containing
  neither, `u, w` are nonadjacent with neighbourhoods `S, T` with probability
  `p ^ (#S + #T) * (1 - p) ^ ((n - 2 - #S) + (n - 2 - #T) + 1)`, and adjacent with neighbourhoods
  `S ∪ {w}, T ∪ {u}` with probability `p ^ (#S + #T + 1) * (1 - p) ^ ((n - 2 - #S) + (n - 2 - #T))`.
  Each of these events prescribes the status of every pair at `u` or `w`, so these are finite edge
  pattern probabilities.
* The number `X` of isolated vertices has variance
  `μ (1 - (1 - p) ^ (n - 1)) + n (n - 1) p (1 - p) ^ (2 n - 3)`, where `μ = n (1 - p) ^ (n - 1)`
  is its mean.
* The number `D_v` of neighbours of degree one of a vertex `v`, that is the number of vertices whose
  only neighbour is `v`, has mean `e₁ = (n - 1) p (1 - p) ^ (n - 2)` and second moment
  `e₁ + (n - 1) (n - 2) p ^ 2 (1 - p) ^ (2 n - 5)`.
* The number `Y = ∑ᵥ D_v` of vertices of degree one has variance
  `n e₁ (1 - e₁) + n (n - 1) (c - e₁ ^ 2)`, where
  `c = p (1 - p) ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5)` is the probability that two
  given vertices both have degree one.

These are the moments that enter the normal approximation of the number of isolated vertices by its
size-bias coupling, which erases the edges at a uniformly chosen vertex `I`: the difference of the
two counts is `D_I` plus the indicator that `I` is not isolated.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq`: the law of one neighbourhood;
* `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq` and
  `SimpleGraph.binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert`: the
  joint law of two neighbourhoods;
* `SimpleGraph.variance_sum_indicator_isIsolated`: the variance of the number of isolated vertices;
* `SimpleGraph.integral_sum_indicator_neighborSet_eq_singleton` and
  `SimpleGraph.integral_sq_sum_indicator_neighborSet_eq_singleton`: the first two moments of the
  number of neighbours of degree one of a vertex;
* `SimpleGraph.variance_sum_sum_indicator_neighborSet_eq_singleton`: the variance of the number of
  vertices of degree one.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Example 3.9 and
  Theorem 3.17.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped Finset

namespace SimpleGraph

variable {V : Type*}

section Star

variable [DecidableEq V]

/-- The pairs joining `u` to the vertices of `X`. -/
private def star (u : V) (X : Finset V) : Finset (Sym2 V) := X.image fun x ↦ s(u, x)

private theorem mem_star {u : V} {X : Finset V} {e : Sym2 V} :
    e ∈ star u X ↔ ∃ x ∈ X, s(u, x) = e := by
  rw [star, Finset.mem_image]

private theorem card_star (u : V) (X : Finset V) : #(star u X) = #X := by
  rw [star, Finset.card_image_of_injective _ fun _ _ h ↦ Sym2.congr_right.1 h]

private theorem coe_star_subset_compl_diagSet {u : V} {X : Finset V} (hu : u ∉ X) :
    (star u X : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_star.1 (Finset.mem_coe.1 he)
  simpa using fun h : u = x ↦ hu (h ▸ hx)

private theorem coe_star_subset_edgeSet {G : SimpleGraph V} {u : V} {X : Finset V} :
    (star u X : Set (Sym2 V)) ⊆ G.edgeSet ↔ ∀ x ∈ X, G.Adj u x := by
  simp [Set.subset_def, mem_star]

private theorem disjoint_coe_star_edgeSet {G : SimpleGraph V} {u : V} {X : Finset V} :
    Disjoint (star u X : Set (Sym2 V)) G.edgeSet ↔ ∀ x ∈ X, ¬ G.Adj u x := by
  simp [Set.disjoint_left, mem_star]

private theorem disjoint_star_self {u : V} {X Y : Finset V} (h : Disjoint X Y) :
    Disjoint (star u X) (star u Y) := by
  refine Finset.disjoint_left.2 fun e hX hY ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_star.1 hX
  obtain ⟨y, hy, hxy⟩ := mem_star.1 hY
  exact Finset.disjoint_left.1 h hx (Sym2.congr_right.1 hxy ▸ hy)

private theorem disjoint_star_star {u w : V} (huw : u ≠ w) {X Y : Finset V} (hX : w ∉ X) :
    Disjoint (star u X) (star w Y) := by
  refine Finset.disjoint_left.2 fun e hXe hYe ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_star.1 hXe
  obtain ⟨y, -, hxy⟩ := mem_star.1 hYe
  rcases Sym2.eq_iff.1 hxy with ⟨h, -⟩ | ⟨h, -⟩
  · exact huw h.symm
  · exact hX (h.symm ▸ hx)

private theorem mk_notMem_star {u w : V} {X : Finset V} (hX : w ∉ X) : s(u, w) ∉ star u X :=
  fun h ↦ by
    obtain ⟨x, hx, hxw⟩ := mem_star.1 h
    exact hX (Sym2.congr_right.1 hxw ▸ hx)

/-- The neighbourhood of `u` is `S` exactly when `u` is adjacent to every vertex of `S` and to no
other vertex. -/
private theorem neighborSet_eq_iff [Fintype V] {G : SimpleGraph V} {u : V}
    {S : Finset V} :
    G.neighborSet u = S ↔
      (star u S : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (star u (Finset.univ \ insert u S) : Set (Sym2 V)) G.edgeSet := by
  rw [coe_star_subset_edgeSet, disjoint_coe_star_edgeSet, Set.ext_iff]
  simp only [mem_neighborSet, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_insert, not_or]
  refine ⟨fun h ↦ ⟨fun x hx ↦ (h x).2 hx, fun x hx ↦ fun hux ↦ hx.2 ((h x).1 hux)⟩,
    fun ⟨h₁, h₂⟩ x ↦ ⟨fun hux ↦ ?_, h₁ x⟩⟩
  by_contra hx
  exact h₂ x ⟨(G.ne_of_adj hux).symm, hx⟩ hux

section Pair

variable {u w : V} {S T : Finset V}

/-- The pairs other than `s(u, w)` that join `u` to `S` or `w` to `T`. -/
private def pairIn (u w : V) (S T : Finset V) : Finset (Sym2 V) := star u S ∪ star w T

private theorem coe_pairIn_subset_compl_diagSet (huS : u ∉ S) (hwT : w ∉ T) :
    (pairIn u w S T : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [pairIn, Finset.coe_union]
  exact Set.union_subset (coe_star_subset_compl_diagSet huS) (coe_star_subset_compl_diagSet hwT)

private theorem mk_notMem_pairIn (hwS : w ∉ S) (huT : u ∉ T) : s(u, w) ∉ pairIn u w S T := by
  rw [pairIn, Finset.mem_union, not_or]
  exact ⟨mk_notMem_star hwS, by rw [Sym2.eq_swap]; exact mk_notMem_star huT⟩

private theorem coe_pairIn_subset_edgeSet {G : SimpleGraph V} :
    (pairIn u w S T : Set (Sym2 V)) ⊆ G.edgeSet ↔ (∀ x ∈ S, G.Adj u x) ∧ ∀ x ∈ T, G.Adj w x := by
  rw [pairIn, Finset.coe_union, Set.union_subset_iff, coe_star_subset_edgeSet,
    coe_star_subset_edgeSet]

private theorem card_pairIn (huw : u ≠ w) (hwS : w ∉ S) : #(pairIn u w S T) = #S + #T := by
  rw [pairIn, Finset.card_union_of_disjoint (disjoint_star_star huw hwS), card_star, card_star]

variable [Fintype V]

/-- The pairs other than `s(u, w)` that join `u` to a vertex outside `S` or `w` to a vertex
outside `T`. -/
private def pairOut (u w : V) (S T : Finset V) : Finset (Sym2 V) :=
  star u (Finset.univ \ insert u (insert w S)) ∪ star w (Finset.univ \ insert w (insert u T))

private theorem disjoint_coe_pairOut_edgeSet {G : SimpleGraph V} :
    Disjoint (pairOut u w S T : Set (Sym2 V)) G.edgeSet ↔
      (∀ x, ¬x = u ∧ ¬x = w ∧ x ∉ S → ¬ G.Adj u x) ∧
        ∀ x, ¬x = w ∧ ¬x = u ∧ x ∉ T → ¬ G.Adj w x := by
  simp only [pairOut, Finset.coe_union, Set.disjoint_union_left, disjoint_coe_star_edgeSet,
    Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]

/-- Two vertices `u ≠ w` are nonadjacent with neighbourhoods `S` and `T` exactly when the pairs of
`pairIn` are edges and neither `s(u, w)` nor a pair of `pairOut` is one. -/
private theorem neighborSet_eq_and_neighborSet_eq_iff {G : SimpleGraph V} (hwS : w ∉ S) :
    G.neighborSet u = S ∧ G.neighborSet w = T ↔
      (pairIn u w S T : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint ((insert s(u, w) (pairOut u w S T) : Finset (Sym2 V)) : Set (Sym2 V))
          G.edgeSet := by
  rw [Finset.coe_insert, Set.disjoint_insert_left, coe_pairIn_subset_edgeSet,
    disjoint_coe_pairOut_edgeSet, mem_edgeSet]
  simp only [Set.ext_iff, mem_neighborSet, Finset.mem_coe]
  grind [adj_comm]

/-- Two vertices `u ≠ w` are adjacent with neighbourhoods `insert w S` and `insert u T` exactly
when `s(u, w)` and the pairs of `pairIn` are edges and no pair of `pairOut` is one. -/
private theorem neighborSet_eq_insert_and_neighborSet_eq_insert_iff {G : SimpleGraph V} :
    G.neighborSet u = ↑(insert w S) ∧ G.neighborSet w = ↑(insert u T) ↔
      ((insert s(u, w) (pairIn u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint (pairOut u w S T : Set (Sym2 V)) G.edgeSet := by
  simp only [Finset.coe_insert, Set.insert_subset_iff, coe_pairIn_subset_edgeSet,
    disjoint_coe_pairOut_edgeSet, mem_edgeSet, Set.ext_iff, mem_neighborSet,
    Set.mem_insert_iff, Finset.mem_coe]
  grind [adj_comm]

private theorem coe_pairOut_subset_compl_diagSet :
    (pairOut u w S T : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  rw [pairOut, Finset.coe_union]
  exact Set.union_subset (coe_star_subset_compl_diagSet (by simp))
    (coe_star_subset_compl_diagSet (by simp))

private theorem disjoint_pairIn_pairOut (huw : u ≠ w) (hwS : w ∉ S) (huT : u ∉ T) :
    Disjoint (pairIn u w S T) (pairOut u w S T) := by
  rw [pairIn, pairOut, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right]
  have hS : Disjoint S (Finset.univ \ insert u (insert w S)) :=
    Finset.disjoint_sdiff.mono_right (Finset.sdiff_subset_sdiff le_rfl
      ((Finset.subset_insert w S).trans (Finset.subset_insert u _)))
  have hT : Disjoint T (Finset.univ \ insert w (insert u T)) :=
    Finset.disjoint_sdiff.mono_right (Finset.sdiff_subset_sdiff le_rfl
      ((Finset.subset_insert u T).trans (Finset.subset_insert w _)))
  exact ⟨⟨disjoint_star_self hS, disjoint_star_star huw hwS⟩,
    disjoint_star_star huw.symm huT, disjoint_star_self hT⟩

private theorem mk_notMem_pairOut : s(u, w) ∉ pairOut u w S T := by
  rw [pairOut, Finset.mem_union, not_or]
  exact ⟨mk_notMem_star (by simp), by rw [Sym2.eq_swap]; exact mk_notMem_star (by simp)⟩

private theorem card_pairOut (huw : u ≠ w) (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T)
    (hwT : w ∉ T) :
    #(pairOut u w S T) = Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T) := by
  rw [pairOut, Finset.card_union_of_disjoint (disjoint_star_star huw (by simp)), card_star,
    card_star, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_insert_of_notMem (by simp [huw, huS]), Finset.card_insert_of_notMem hwS,
    Finset.card_insert_of_notMem (by simp [huw.symm, hwT]), Finset.card_insert_of_notMem huT]
  omega

end Pair

end Star

variable [Fintype V] (p : I)

/-- The neighbourhood of a vertex `u` of `G(V, p)` is a prescribed set `S` of other vertices with
probability `p ^ #S * (1 - p) ^ (|V| - 1 - #S)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq {u : V} {S : Finset V} (hu : u ∉ S) :
    G(V, p).real {G | G.neighborSet u = S} =
      (p : ℝ) ^ #S * (1 - p : ℝ) ^ (Fintype.card V - 1 - #S) := by
  classical
  have hB : u ∉ Finset.univ \ insert u S := by simp
  simp_rw [neighborSet_eq_iff]
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p (coe_star_subset_compl_diagSet hu)
      (coe_star_subset_compl_diagSet hB)
      (disjoint_star_self (Finset.disjoint_sdiff.mono_right
        (Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert u S)))),
    card_star, card_star, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_insert_of_notMem hu, Finset.card_univ, Nat.sub_sub, add_comm 1]

/-- Two vertices `u ≠ w` of `G(V, p)` are nonadjacent with prescribed neighbourhoods `S` and `T`,
neither of which contains `u` or `w`, with probability
`p ^ (#S + #T) * (1 - p) ^ ((|V| - 2 - #S) + (|V| - 2 - #T) + 1)`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq {u w : V} (huw : u ≠ w)
    {S T : Finset V} (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T) (hwT : w ∉ T) :
    G(V, p).real {G | G.neighborSet u = S ∧ G.neighborSet w = T} =
      (p : ℝ) ^ (#S + #T) *
        (1 - p : ℝ) ^ (Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T) + 1) := by
  classical
  have hB : ((insert s(u, w) (pairOut u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      Sym2.diagSetᶜ := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (by simpa using huw) coe_pairOut_subset_compl_diagSet
  simp_rw [neighborSet_eq_and_neighborSet_eq_iff hwS]
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p
      (coe_pairIn_subset_compl_diagSet huS hwT) hB
      (Finset.disjoint_insert_right.2 ⟨mk_notMem_pairIn hwS huT,
        disjoint_pairIn_pairOut huw hwS huT⟩),
    card_pairIn huw hwS, Finset.card_insert_of_notMem mk_notMem_pairOut,
    card_pairOut huw huS hwS huT hwT]

/-- Two vertices `u ≠ w` of `G(V, p)` are adjacent with prescribed neighbourhoods `insert w S` and
`insert u T`, where neither `S` nor `T` contains `u` or `w`, with probability
`p ^ (#S + #T + 1) * (1 - p) ^ ((|V| - 2 - #S) + (|V| - 2 - #T))`. -/
theorem binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert [DecidableEq V]
    {u w : V} (huw : u ≠ w) {S T : Finset V} (huS : u ∉ S) (hwS : w ∉ S) (huT : u ∉ T)
    (hwT : w ∉ T) :
    G(V, p).real {G | G.neighborSet u = ↑(insert w S) ∧ G.neighborSet w = ↑(insert u T)} =
      (p : ℝ) ^ (#S + #T + 1) *
        (1 - p : ℝ) ^ (Fintype.card V - 2 - #S + (Fintype.card V - 2 - #T)) := by
  have hA : ((insert s(u, w) (pairIn u w S T) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      Sym2.diagSetᶜ := by
    rw [Finset.coe_insert]
    exact Set.insert_subset (by simpa using huw) (coe_pairIn_subset_compl_diagSet huS hwT)
  simp_rw [neighborSet_eq_insert_and_neighborSet_eq_insert_iff]
  rw [binomialRandom_real_setOf_subset_and_disjoint_edgeSet p hA coe_pairOut_subset_compl_diagSet
      (Finset.disjoint_insert_left.2 ⟨mk_notMem_pairOut, disjoint_pairIn_pairOut huw hwS huT⟩),
    Finset.card_insert_of_notMem (mk_notMem_pairIn hwS huT), card_pairIn huw hwS,
    card_pairOut huw huS hwS huT hwT]

/-! ### Moments of vertex counts -/

omit [Fintype V] in
/-- The mean of a sum of indicators is the sum of the probabilities. -/
private theorem integral_sum_indicator [Finite V] {ι : Type*} (s : Finset ι)
    (A : ι → Set (SimpleGraph V)) :
    ∫ G, ∑ i ∈ s, (A i).indicator (1 : SimpleGraph V → ℝ) G ∂G(V, p) =
      ∑ i ∈ s, G(V, p).real (A i) := by
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_one .of_discrete

omit [Fintype V] in
/-- The mean of a product of two sums of indicators is the sum of the probabilities of the
pairwise intersections. -/
private theorem integral_sum_indicator_mul_sum_indicator [Finite V] {ι κ : Type*} (s : Finset ι)
    (t : Finset κ) (A : ι → Set (SimpleGraph V)) (B : κ → Set (SimpleGraph V)) :
    ∫ G, (∑ i ∈ s, (A i).indicator (1 : SimpleGraph V → ℝ) G) *
        ∑ j ∈ t, (B j).indicator (1 : SimpleGraph V → ℝ) G ∂G(V, p) =
      ∑ i ∈ s, ∑ j ∈ t, G(V, p).real (A i ∩ B j) := by
  have h : ∀ G, (∑ i ∈ s, (A i).indicator (1 : SimpleGraph V → ℝ) G) *
      ∑ j ∈ t, (B j).indicator (1 : SimpleGraph V → ℝ) G =
        ∑ i ∈ s, ∑ j ∈ t, (A i ∩ B j).indicator (1 : SimpleGraph V → ℝ) G := fun G ↦ by
    simp_rw [Finset.sum_mul_sum, Set.inter_indicator_one, Pi.mul_apply]
  simp_rw [h]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ integral_sum_indicator p t _

omit [Fintype V] in
/-- A sum over the vertices whose term vanishes at `v` and is constant elsewhere. -/
private theorem sum_eq_of_eq_zero_of_ne [Fintype V] {g : V → ℝ} {c : ℝ} (v : V) (h₀ : g v = 0)
    (h : ∀ w, w ≠ v → g w = c) :
    ∑ w, g w = ((Fintype.card V : ℝ) - 1) * c := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), h₀, zero_add,
    Finset.sum_congr rfl fun w hw ↦ h w (Finset.ne_of_mem_erase hw), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_pred (Fintype.card_pos_iff.2 ⟨v⟩)]

omit [Fintype V] in
/-- A double sum over the vertices whose diagonal and off-diagonal terms are constant. -/
private theorem sum_sum_eq_of_forall_ne [Fintype V] {f : V → V → ℝ} {α β : ℝ}
    (hd : ∀ v, f v v = α) (ho : ∀ v w, v ≠ w → f v w = β) :
    ∑ v, ∑ w, f v w = Fintype.card V * (α + ((Fintype.card V : ℝ) - 1) * β) := by
  classical
  have h : ∀ v, ∑ w, f v w = α + ((Fintype.card V : ℝ) - 1) * β := fun v ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hd,
      Finset.sum_congr rfl fun w hw ↦ ho v w (Finset.ne_of_mem_erase hw).symm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_pred (Fintype.card_pos_iff.2 ⟨v⟩)]
  simp_rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The variance of the number of isolated vertices.** For the number `X` of isolated vertices of
`G(V, p)` on `n` vertices, with mean `μ = n (1 - p) ^ (n - 1)`,
`Var X = μ (1 - (1 - p) ^ (n - 1)) + n (n - 1) p (1 - p) ^ (2 n - 3)`. -/
theorem variance_sum_indicator_isIsolated :
    Var[fun G ↦ ∑ v, {H : SimpleGraph V | H.IsIsolated v}.indicator (1 : SimpleGraph V → ℝ) G;
        G(V, p)] =
      Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1) *
          (1 - (1 - p : ℝ) ^ (Fintype.card V - 1)) +
        Fintype.card V * ((Fintype.card V : ℝ) - 1) * p *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := by
  classical
  have h₁ : ∀ v : V, G(V, p).real {G | G.IsIsolated v} = (1 - p : ℝ) ^ (Fintype.card V - 1) :=
    fun v ↦ by simpa using binomialRandom_real_setOf_neighborSet_eq p (Finset.notMem_empty v)
  have h₂ : ∀ v w : V, v ≠ w →
      G(V, p).real ({G | G.IsIsolated v} ∩ {G | G.IsIsolated w}) =
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3) := fun v w hvw ↦ by
    have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨v, w, hvw⟩
    have h := binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq p hvw
      (Finset.notMem_empty v) (Finset.notMem_empty w) (Finset.notMem_empty v)
      (Finset.notMem_empty w)
    simp only [Finset.coe_empty, neighborSet_eq_empty, Finset.card_empty, add_zero, pow_zero,
      one_mul, Nat.sub_zero] at h
    rw [← Set.ofPred_and, h]
    congr 1
    omega
  rw [variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply, sq]
  rw [integral_sum_indicator_mul_sum_indicator, integral_sum_indicator,
    sum_sum_eq_of_forall_ne (fun v ↦ by rw [Set.inter_self, h₁]) h₂]
  simp_rw [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have key : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
      ((1 - p : ℝ) ^ (Fintype.card V - 1) * (1 - p : ℝ) ^ (Fintype.card V - 1) -
        (1 - p : ℝ) ^ (2 * Fintype.card V - 3) * (1 - p : ℝ)) = 0 := by
    generalize Fintype.card V = n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [← pow_add, ← pow_succ, show n + 2 - 1 + (n + 2 - 1) = 2 * (n + 2) - 3 + 1 by omega,
        sub_self, mul_zero]
  linear_combination -key

/-! ### Vertices of degree one -/

omit [Fintype V] in
/-- No vertex is its own only neighbour. -/
private theorem setOf_neighborSet_eq_singleton_self (v : V) :
    {G : SimpleGraph V | G.neighborSet v = {v}} = ∅ :=
  Set.eq_empty_of_forall_notMem fun G h ↦ G.irrefl (h.symm ▸ Set.mem_singleton v :
    v ∈ G.neighborSet v)

omit [Fintype V] in
/-- A vertex has at most one only neighbour. -/
private theorem setOf_neighborSet_eq_singleton_inter_of_ne {w v v' : V} (hvv' : v ≠ v') :
    {G : SimpleGraph V | G.neighborSet w = {v}} ∩ {G | G.neighborSet w = {v'}} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨h, h'⟩ ↦ hvv' (Set.singleton_eq_singleton_iff.1 (h ▸ h'))

omit [Fintype V] in
/-- If the only neighbour of `w` is `w'`, then the only neighbour of `w'`, if it has one, is
`w`. -/
private theorem setOf_neighborSet_eq_singleton_inter_eq_empty {w w' v' : V} (hv' : v' ≠ w) :
    {G : SimpleGraph V | G.neighborSet w = {w'}} ∩ {G | G.neighborSet w' = {v'}} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun G ⟨h, h'⟩ ↦ hv' ?_
  have hadj : G.Adj w w' := (Set.ext_iff.1 h w').2 rfl
  exact ((Set.ext_iff.1 h' w).1 hadj.symm).symm

omit [Fintype V] in
/-- The number of vertices other than two distinct vertices `w, w'`. -/
private theorem cast_card_erase_erase [Fintype V] [DecidableEq V] {w w' : V} (hww' : w ≠ w') :
    (#((Finset.univ.erase w).erase w') : ℝ) = (Fintype.card V : ℝ) - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hww'.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Nat.sub_sub,
    Nat.cast_sub (Fintype.one_lt_card_iff.2 ⟨w, w', hww'⟩)]
  norm_num

/-- A vertex `w` has the single neighbour `v ≠ w` with probability `p (1 - p) ^ (n - 2)`. -/
private theorem measureReal_setOf_neighborSet_eq_singleton {w v : V} (hwv : w ≠ v) :
    G(V, p).real {G | G.neighborSet w = {v}} = p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  classical
  simpa [Nat.sub_sub] using
    binomialRandom_real_setOf_neighborSet_eq p (S := {v}) (Finset.notMem_singleton.2 hwv)

/-- Two distinct vertices `w, w'` have single neighbours `v, v'` outside `{w, w'}` with probability
`p ^ 2 (1 - p) ^ (2 n - 5)`. -/
private theorem measureReal_setOf_neighborSet_eq_singleton_inter {w w' v v' : V} (hww' : w ≠ w')
    (hvw : v ≠ w) (hvw' : v ≠ w') (hv'w : v' ≠ w) (hv'w' : v' ≠ w') :
    G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
      p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  classical
  have hn : 2 < Fintype.card V := Fintype.two_lt_card_iff.2 ⟨w, w', v, hww', hvw.symm, hvw'.symm⟩
  have h := binomialRandom_real_setOf_neighborSet_eq_and_neighborSet_eq p hww'
    (Finset.notMem_singleton.2 hvw.symm) (Finset.notMem_singleton.2 hvw'.symm)
    (Finset.notMem_singleton.2 hv'w.symm) (Finset.notMem_singleton.2 hv'w'.symm)
  simp only [Finset.coe_singleton, Finset.card_singleton] at h
  rw [← Set.ofPred_and, h]
  congr 2
  omega

/-- Two distinct vertices are each other's only neighbour with probability
`p (1 - p) ^ (2 n - 4)`. -/
private theorem measureReal_setOf_neighborSet_eq_singleton_inter_swap {w w' : V} (hww' : w ≠ w') :
    G(V, p).real ({G | G.neighborSet w = {w'}} ∩ {G | G.neighborSet w' = {w}}) =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) := by
  classical
  have h := binomialRandom_real_setOf_neighborSet_eq_insert_and_neighborSet_eq_insert p hww'
    (Finset.notMem_empty w) (Finset.notMem_empty w') (Finset.notMem_empty w)
    (Finset.notMem_empty w')
  simp only [Finset.insert_empty, Finset.coe_singleton, Finset.card_empty, zero_add, pow_one,
    Nat.sub_zero] at h
  rw [← Set.ofPred_and, h]
  congr 2
  omega

/-- A vertex `w` has degree one with probability `(n - 1) p (1 - p) ^ (n - 2)`, as a sum over its
possible neighbours. -/
private theorem sum_measureReal_setOf_neighborSet_eq_singleton (w : V) :
    ∑ v, G(V, p).real {G | G.neighborSet w = {v}} =
      ((Fintype.card V : ℝ) - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) :=
  sum_eq_of_eq_zero_of_ne w (by rw [setOf_neighborSet_eq_singleton_self, measureReal_empty])
    fun _ hv ↦ measureReal_setOf_neighborSet_eq_singleton p hv.symm

/-- The probability that two distinct vertices `w, w'` both have degree one, as a double sum over
their possible neighbours: `p (1 - p) ^ (2 n - 4)` if they are joined, and
`(n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5)` if not. -/
private theorem sum_sum_measureReal_setOf_neighborSet_eq_singleton_inter {w w' : V}
    (hww' : w ≠ w') :
    ∑ v, ∑ v', G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
      p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
        ((Fintype.card V : ℝ) - 2) *
          (((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5))) := by
  classical
  have hw' : w' ∈ Finset.univ.erase w := Finset.mem_erase.2 ⟨hww'.symm, Finset.mem_univ _⟩
  -- the neighbour `v` of `w` is `w'` (then `w` is the neighbour of `w'`) or lies outside `{w, w'}`
  -- (then so does the neighbour `v'` of `w'`)
  have hF : ∀ v ∈ (Finset.univ.erase w).erase w',
      ∑ v', G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {v'}}) =
        ((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    intro v hv
    have hvw' : v ≠ w' := Finset.ne_of_mem_erase hv
    have hvw : v ≠ w := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
    have h₀ : G(V, p).real ({G | G.neighborSet w = {v}} ∩ {G | G.neighborSet w' = {w}}) = 0 := by
      rw [Set.inter_comm, setOf_neighborSet_eq_singleton_inter_eq_empty hvw', measureReal_empty]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), ← Finset.add_sum_erase _ _ hw', h₀,
      setOf_neighborSet_eq_singleton_self, Set.inter_empty, measureReal_empty, zero_add, zero_add,
      Finset.sum_congr rfl fun v' hv' ↦ measureReal_setOf_neighborSet_eq_singleton_inter p hww'
        hvw hvw' (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv'))
        (Finset.ne_of_mem_erase hv'),
      Finset.sum_const, nsmul_eq_mul, cast_card_erase_erase hww']
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), ← Finset.add_sum_erase _ _ hw',
    setOf_neighborSet_eq_singleton_self]
  simp only [Set.empty_inter, measureReal_empty, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single w (fun v' _ hv' ↦ by
      rw [setOf_neighborSet_eq_singleton_inter_eq_empty hv', measureReal_empty]) (by simp),
    measureReal_setOf_neighborSet_eq_singleton_inter_swap p hww', Finset.sum_congr rfl hF,
    Finset.sum_const, nsmul_eq_mul, cast_card_erase_erase hww']

/-- **The mean number of neighbours of degree one.** The number of neighbours of degree one of a
vertex `v` of `G(V, p)` on `n` vertices has mean `e₁ = (n - 1) p (1 - p) ^ (n - 2)`. -/
theorem integral_sum_indicator_neighborSet_eq_singleton (v : V) :
    ∫ G, ∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G
        ∂G(V, p) =
      ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) := by
  rw [integral_sum_indicator, mul_assoc]
  exact sum_eq_of_eq_zero_of_ne v (by rw [setOf_neighborSet_eq_singleton_self, measureReal_empty])
    fun w hw ↦ measureReal_setOf_neighborSet_eq_singleton p hw

/-- **The second moment of the number of neighbours of degree one.** The number of neighbours of
degree one of a vertex of `G(V, p)` on `n` vertices has second moment
`e₂ = e₁ + (n - 1) (n - 2) p ^ 2 (1 - p) ^ (2 n - 5)`, where `e₁ = (n - 1) p (1 - p) ^ (n - 2)` is
its mean. -/
theorem integral_sq_sum_indicator_neighborSet_eq_singleton (v : V) :
    ∫ G, (∑ w, {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G)
        ^ 2 ∂G(V, p) =
      ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * p ^ 2 *
          (1 - p : ℝ) ^ (2 * Fintype.card V - 5) := by
  classical
  simp_rw [sq]
  rw [integral_sum_indicator_mul_sum_indicator]
  -- the two vertices whose only neighbour is `v` coincide or are distinct, and differ from `v`
  have hw : ∀ w, w ≠ v →
      ∑ w', G(V, p).real ({G : SimpleGraph V | G.neighborSet w = {v}} ∩
          {G | G.neighborSet w' = {v}}) =
        p * (1 - p : ℝ) ^ (Fintype.card V - 2) +
          ((Fintype.card V : ℝ) - 2) * (p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5)) := by
    intro w hwv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), setOf_neighborSet_eq_singleton_self,
      Set.inter_empty, measureReal_empty, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩), Set.inter_self,
      measureReal_setOf_neighborSet_eq_singleton p hwv,
      Finset.sum_congr rfl fun w' hw' ↦
        have hw'v : w' ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw')
        measureReal_setOf_neighborSet_eq_singleton_inter p (Finset.ne_of_mem_erase hw').symm
          hwv.symm hw'v.symm hwv.symm hw'v.symm,
      Finset.sum_const, nsmul_eq_mul, cast_card_erase_erase hwv.symm]
  rw [sum_eq_of_eq_zero_of_ne v (by simp [setOf_neighborSet_eq_singleton_self]) hw]
  ring

/-- **The variance of the number of vertices of degree one.** For the number `Y` of vertices of
degree one of `G(V, p)` on `n` vertices, counted as the sum over the vertices `v` of the number of
vertices whose only neighbour is `v`, and with `e₁ = (n - 1) p (1 - p) ^ (n - 2)`,
`Var Y = n e₁ (1 - e₁) + n (n - 1) (p (1 - p) ^ (2 n - 4) + (n - 2) ^ 2 p ^ 2 (1 - p) ^ (2 n - 5) -
e₁ ^ 2)`. -/
theorem variance_sum_sum_indicator_neighborSet_eq_singleton :
    Var[fun G ↦ ∑ v, ∑ w,
        {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G;
        G(V, p)] =
      Fintype.card V * (((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) *
          (1 - ((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) +
        Fintype.card V * ((Fintype.card V : ℝ) - 1) *
          (p * (1 - p : ℝ) ^ (2 * Fintype.card V - 4) +
            ((Fintype.card V : ℝ) - 2) ^ 2 * p ^ 2 * (1 - p : ℝ) ^ (2 * Fintype.card V - 5) -
            (((Fintype.card V : ℝ) - 1) * p * (1 - p : ℝ) ^ (Fintype.card V - 2)) ^ 2) := by
  -- `Y` is the sum of the indicators of the events `{N(w) = {v}}` over the pairs `(w, v)`
  have hY : (fun G ↦ ∑ v, ∑ w,
        {H : SimpleGraph V | H.neighborSet w = {v}}.indicator (1 : SimpleGraph V → ℝ) G) =
      fun G ↦ ∑ x : V × V,
        {H : SimpleGraph V | H.neighborSet x.1 = {x.2}}.indicator (1 : SimpleGraph V → ℝ) G := by
    funext G
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hdiag : ∀ w, ∑ v, ∑ v', G(V, p).real
      ({G : SimpleGraph V | G.neighborSet w = {v}} ∩ {G | G.neighborSet w = {v'}}) =
        ((Fintype.card V : ℝ) - 1) * (p * (1 - p : ℝ) ^ (Fintype.card V - 2)) := fun w ↦ by
    rw [← sum_measureReal_setOf_neighborSet_eq_singleton p w]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single v (fun v' _ hv' ↦ by
      rw [setOf_neighborSet_eq_singleton_inter_of_ne hv'.symm, measureReal_empty]) (by simp),
      Set.inter_self]
  rw [hY, variance_eq_sub .of_discrete]
  simp only [Pi.pow_apply, sq]
  rw [integral_sum_indicator_mul_sum_indicator, integral_sum_indicator]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm,
    sum_sum_eq_of_forall_ne hdiag fun _ _ ↦
      sum_sum_measureReal_setOf_neighborSet_eq_singleton_inter p]
  simp_rw [sum_measureReal_setOf_neighborSet_eq_singleton, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

end SimpleGraph
