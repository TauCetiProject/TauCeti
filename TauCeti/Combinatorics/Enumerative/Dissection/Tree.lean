/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Dissection.SDissection
public import TauCeti.Combinatorics.Tree.Plane.Leaf.Span
public import TauCeti.Combinatorics.Tree.Plane.STree.Basic
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.BigOperators.Group.List.ConsecutivePairs
import TauCeti.Data.List.Chain

/-!
# The plane tree of a dissection of a convex polygon

For a convex polygon with at least three vertices, a dissection is recorded by a plane tree. The
internal vertices of the tree are the regions of the dissection and its leaves are the sides of
the polygon other than the root side, from left to right. The root chord is `(0, N - 1)`. The
children of a region correspond to its other sides, read from left to right. A diagonal of the
dissection leads to the next region. A side of the polygon leads to a leaf. A further copy of
either kind of chord, or of the root side, bounds a region with two sides and gives a vertex with
one child.

For `m ≥ 2` and a set `S` of natural numbers, this is a bijection from the `S`-dissections of the
`(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m` leaves and `r` internal vertices.
A region with `k + 1` sides becomes a vertex with `k` children.

## Main definitions

* `TauCeti.Polygon.dissectionTree D μ c`: the plane tree of the part of the dissection `(D, μ)`
  below the chord `c`. For the root side `c` this is the tree of the whole dissection.

## Main results

* `TauCeti.Polygon.leafCount_dissectionTree`: for pairwise noncrossing chords and `a < b`, the tree
  below `(a, b)` has `b - a` leaves.

For an `(m + 1)`-gon with `m ≥ 2`, any further copies are of diagonals in the dissection or sides of
the polygon, including the root side. Under these assumptions:

* `TauCeti.Polygon.size_dissectionTree`: the tree of a dissection with `r` regions has `m + r`
  vertices.
* `TauCeti.Polygon.isSTree_dissectionTree_iff`: the tree is an `S`-tree if and only if the
  dissection is an `S`-dissection.
* `TauCeti.Polygon.count_spans_dissectionTree`: the number of internal vertices spanning a chord is
  its number of further copies, plus one if it is a diagonal of the dissection or the root side.
* `TauCeti.Polygon.bijOn_dissectionTree`: sending a dissection to its tree is a bijection from the
  `S`-dissections of the `(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m + r`
  vertices, of which `m` are leaves.
* `TauCeti.Polygon.card_sDissections`: these two sets have the same cardinality.

## Implementation notes

An internal vertex of a plane tree spans the chord `(i, j)` if the leaves above it in the tree are
those with the numbers `i, …, j - 1` (`TauCeti.PlaneTree.spans`). The proof compares sums over the
internal vertices of the tree, of a function of the spanned chord and the number of children, with
sums over the regions below a chord. This one comparison gives the number of regions, the numbers of
their sides, and the multiset of the spanned chords. The bijection follows, because a plane tree is
determined by the multiset of the chords that its internal vertices span
(`TauCeti.PlaneTree.spans_injective`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (vi), p. 184.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  §I.5.3, pp. 73–74, for triangulations.
-/

public section

open Finset TauCeti.PlaneTree

namespace TauCeti

namespace Polygon

/-! ### The tree of a dissection -/

variable {S : Set ℕ} {N : ℕ} {D : Finset (Fin N × Fin N)} {μ : Fin N × Fin N →₀ ℕ}
  {c p e : Fin N × Fin N}

/-- The plane tree of the part of a dissection `D`, with `μ d` further copies of each chord `d`,
below the chord `c`. It starts with a chain of `μ c` vertices with one child each, one for each
further copy of `c`. If `c` is a side of the polygon, the chain ends in a leaf. Otherwise it ends in
the vertex of the region below `c`, whose children are the trees below the chords `(v, v')` for the
consecutive vertices `v < v'` of this region, from left to right.

In a dissection consecutive vertices of the region below `c` are nearer to each other than the
endpoints of `c`. The comparison in the definition makes the recursion terminate for every `D`; see
`TauCeti.Polygon.dissectionTree_of_two_le` for the equation without it. -/
def dissectionTree (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) (c : Fin N × Fin N) :
    PlaneTree Unit :=
  (fun t ↦ .node () [t])^[μ c] <|
    if IsSide N c then .leaf () else
      .node () <| ((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map fun p ↦
        if p.2.val - p.1.val < c.2.val - c.1.val then dissectionTree D μ p else .leaf ()
termination_by c.2.val - c.1.val

/-- The tree below a side is a chain of one vertex for each further copy of the side, ending in a
leaf. -/
theorem dissectionTree_of_isSide (hc : IsSide N c) :
    dissectionTree D μ c = (fun t ↦ .node () [t])^[μ c] (.leaf ()) := by
  rw [dissectionTree, ite_eq_left hc]

/-- For pairwise noncrossing chords, consecutive vertices of the region below `c` lie in `c`, and
they are nearer to each other than the endpoints of `c`. -/
private theorem of_mem_consecutivePairs_regionVertices (hD : ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e)
    (hc : c.1.val + 2 ≤ c.2.val)
    (hp : p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs) :
    c.1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ c.2 ∧ p.2.val - p.1.val < c.2.val - c.1.val := by
  have h₁ := (mem_regionVertices.1 ((mem_sort _).1 (List.of_mem_zip hp).1)).1
  have h₂ := (mem_regionVertices.1 ((mem_sort _).1
    (List.mem_of_mem_tail (List.of_mem_zip hp).2))).1
  have hlt : p.1 < p.2 := (sortedLT_sort _).isChain.rel_of_mem_consecutivePairs hp
  obtain ⟨k, hk, hk₁, hk₂, -⟩ := exists_mem_regionVertices_left hD hc
  have := (sortedLT_sort _).sortedLE.isChain.not_lt_and_lt_of_mem_consecutivePairs hp
    ((mem_sort _).2 hk)
  refine ⟨h₁.1, hlt, h₂.2, ?_⟩
  simp only [Fin.lt_def, Fin.le_def] at *
  omega

/-- For pairwise noncrossing chords, the tree below a chord `c` that is not a side is a chain of one
vertex for each further copy of `c`, ending in a vertex whose children are the trees below the
chords between consecutive vertices of the region below `c`. -/
theorem dissectionTree_of_two_le (hD : ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e)
    (hc : c.1.val + 2 ≤ c.2.val) :
    dissectionTree D μ c = (fun t ↦ .node () [t])^[μ c] (.node () <|
      ((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map (dissectionTree D μ)) := by
  rw [dissectionTree, ite_eq_right (by rw [isSide_iff]; omega)]
  congr 2
  exact List.map_congr_left fun p hp ↦
    ite_eq_left (of_mem_consecutivePairs_regionVertices hD hc hp).2.2.2

private theorem consecutivePairs_regionVertices_ne_nil (hc : c.1 < c.2) :
    ((regionVertices D c).sort (· ≤ ·)).consecutivePairs ≠ [] := by
  have h : 1 < #(regionVertices D c) := one_lt_card.2
    ⟨_, left_mem_regionVertices hc.le, _, right_mem_regionVertices hc.le, hc.ne⟩
  rw [← List.length_pos_iff]
  simp
  omega

/-- For pairwise noncrossing chords, the leaves of the tree below the chord `(a, b)` are the `b - a`
sides of the polygon below it. -/
theorem leafCount_dissectionTree (hD : ∀ d ∈ D, ∀ e ∈ D, ¬Crosses d e) (hc : c.1 < c.2) :
    (dissectionTree D μ c).leafCount = c.2.val - c.1.val := by
  induction hn : c.2.val - c.1.val using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hs : IsSide N c
  · rw [dissectionTree_of_isSide hs, leafCount_iterate_node_singleton, leafCount_leaf]
    rw [isSide_iff] at hs
    omega
  · have hc2 : c.1.val + 2 ≤ c.2.val := by
      rw [isSide_iff] at hs; rw [Fin.lt_def] at hc; omega
    rw [dissectionTree_of_two_le hD hc2, leafCount_iterate_node_singleton,
      leafCount_node_of_ne_nil _ (by simpa using consecutivePairs_regionVertices_ne_nil hc),
      List.map_map, ← hn]
    have htel := List.sum_consecutivePairs_sub_eq_sub (fun v : Fin N ↦ (v.val : ℤ))
      (head?_sort_regionVertices (D := D) hc.le) (getLast?_sort_regionVertices hc.le)
    zify [Fin.le_def.1 hc.le]
    rw [← htel, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    have hp' := of_mem_consecutivePairs_regionVertices hD hc2 hp
    simp only [Function.comp_apply]
    rw [ih _ (hn ▸ hp'.2.2.2) hp'.2.1 rfl, Nat.cast_sub (Fin.le_def.1 hp'.2.1.le)]

/-! ### Sums over the internal vertices are sums over the regions -/

/-- If the tree `T (v, v')` has `v' - v` leaves for the consecutive members `v, v'` of a list of
vertices, then a sum over the internal vertices of the forest of these trees is the sum of the sums
over the trees, with the leaves of `T (v, v')` numbered from `v`. -/
private theorem spanSum_map_consecutivePairs {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (T : Fin N × Fin N → PlaneTree Unit) {l : List (Fin N)} {a : Fin N} (ha : l.head? = some a)
    (hT : ∀ p ∈ l.consecutivePairs, p.1.val + (T p).leafCount = p.2.val) :
    PlaneForest.spanSum φ a (l.consecutivePairs.map T) =
      (l.consecutivePairs.map fun p ↦ (T p).spanSum φ p.1).sum := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    obtain rfl : x = a := by simpa using ha
    cases l with
    | nil => simp [List.consecutivePairs]
    | cons b l =>
      rw [List.consecutivePairs_cons_cons] at hT ⊢
      simp only [List.mem_cons, forall_eq_or_imp] at hT
      rw [List.map_cons, PlaneForest.spanSum_cons, hT.1, ih (by simp) hT.2, List.map_cons,
        List.sum_cons]

/-- The contribution of a chord `e` to a sum over the regions: `φ i j 1` for each further copy of
`e = (i, j)`, and, if `P` holds, `φ i j k` for the region below `e`, which has `k + 1` sides. -/
private def weight {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (D : Finset (Fin N × Fin N)) (μ : Fin N × Fin N →₀ ℕ) (e : Fin N × Fin N) (P : Prop)
    [Decidable P] : A :=
  μ e • φ e.1 e.2 1 + if P then φ e.1 e.2 (#(regionVertices D e) - 1) else 0

section Key

variable {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)

/-- A chord below `c`, other than `c`, that contributes to the sum is a diagonal of `D` or a
side. -/
private theorem mem_or_isSide_of_weight_ne_zero
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (he : e ≠ c)
    (h₁ : c.1 ≤ e.1) (h₂ : e.2 ≤ c.2) (hw : weight φ D μ e (e ∈ D) ≠ 0) : e ∈ D ∨ IsSide N e := by
  by_contra! h
  refine hw ?_
  have h0 : e ∉ μ.support := fun h' ↦ by
    have hr := isRootSide_iff.1 (((hμ e h').resolve_left h.1).resolve_left h.2)
    have := c.2.isLt
    rw [Fin.le_def] at h₁ h₂
    exact he (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  simp [weight, h.1, Finsupp.notMem_support_iff.1 h0]

/-- The endpoints of a diagonal of `D` or a side are in increasing order. -/
private theorem fst_lt_snd (hD : IsDissection N D) (he : e ∈ D ∨ IsSide N e) : e.1 < e.2 := by
  rw [Fin.lt_def]
  rcases he with he | he
  · have := ((isDiagonal_iff e).1 (hD.isDiagonal he)).1
    omega
  · have := isSide_iff.1 he
    omega

/-- Every chord that contributes and lies below `c`, other than `c`, lies below exactly one of the
chords between consecutive vertices of the region below `c`. -/
private theorem sum_consecutivePairs_weight (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : c.1.val + 2 ≤ c.2.val)
    (e : Fin N × Fin N) :
    (((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map fun p ↦
      if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0).sum =
      if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
  have hc' : c.1 ≤ c.2 := Fin.le_def.2 (by omega)
  by_cases hw : weight φ D μ e (e ∈ D) = 0
  · simp [hw]
  by_cases he : e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2
  · have heD := mem_or_isSide_of_weight_ne_zero φ hμ he.1 he.2.1 he.2.2 hw
    rw [ite_eq_left he]
    refine (sortedLT_sort _).sortedLE.isChain.sum_consecutivePairs_ite (fst_lt_snd hD heD)
      ⟨_, (mem_sort _).2 (left_mem_regionVertices hc'), he.2.1⟩
      ⟨_, (mem_sort _).2 (right_mem_regionVertices hc'), he.2.2⟩ (fun v hv hlt ↦ ?_) _
    rcases heD with heD | heD
    · exact (mem_regionVertices.1 ((mem_sort _).1 hv)).2 e heD he.1 he.2.1 he.2.2 hlt
    · simp only [isSide_iff, Fin.lt_def] at heD hlt
      omega
  · rw [ite_eq_right he]
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have hp' := of_mem_consecutivePairs_regionVertices (isDissection_iff.1 hD).2 hc hp
    refine ite_eq_right fun h ↦ he ⟨?_, hp'.1.trans h.1, h.2.trans hp'.2.2.1⟩
    rintro rfl
    simp only [Fin.le_def] at h
    omega

/-- The sum over the internal vertices of the tree below a side. -/
private theorem spanSum_dissectionTree_of_isSide (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : IsSide N c) :
    (dissectionTree D μ c).spanSum φ c.1 =
      ∑ e, if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
        weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0 := by
  rw [dissectionTree_of_isSide hc, spanSum_iterate_node_singleton, leafCount_leaf, spanSum_leaf,
    add_zero, sum_eq_single c _ (by simp)]
  · have : c ∉ D := fun h ↦ hc.not_isDiagonal (hD.isDiagonal h)
    simp [weight, this, hc, isSide_iff.1 hc]
  · intro e _ he
    refine ite_eq_right_iff.2 fun hin ↦ ?_
    simp only [he, false_and, or_false]
    by_contra hw
    have := fst_lt_snd hD (mem_or_isSide_of_weight_ne_zero φ hμ he hin.1 hin.2 hw)
    rw [isSide_iff] at hc
    simp only [Fin.lt_def, Fin.le_def] at this hin
    exact he (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- The sum over the regions below a chord `c` that is not a side splits into the contribution of
`c` and the contributions of the other chords below `c`. -/
private theorem ite_weight_eq_add (hs : ¬IsSide N c) (e : Fin N × Fin N) :
    (if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
      weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0) =
      (if e = c then μ c • φ c.1 c.2 1 + φ c.1 c.2 (#(regionVertices D c) - 1) else 0) +
        if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
  by_cases he : e = c
  · subst he
    simp [weight, hs]
  · simp [he]

/-- If the sum over the internal vertices of the tree below each chord `p` between consecutive
vertices of the region below `c` is the sum over the regions below `p`, then the sum over all these
trees is the sum over the regions below `c` other than the one at `c`. -/
private theorem spanSum_dissectionTree_forest (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : c.1.val + 2 ≤ c.2.val)
    (hpair : ∀ p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs,
      (dissectionTree D μ p).spanSum φ p.1 =
        ∑ e, if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0) :
    PlaneForest.spanSum φ c.1
        (((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map (dissectionTree D μ)) =
      ∑ e, if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
  have hncr := (isDissection_iff.1 hD).2
  have hleaf : ∀ p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs,
      p.1.val + (dissectionTree D μ p).leafCount = p.2.val := fun p hp ↦ by
    have hp' := (of_mem_consecutivePairs_regionVertices hncr hc hp).2.1
    rw [leafCount_dissectionTree hncr hp']
    rw [Fin.lt_def] at hp'
    omega
  have hswap := Multiset.sum_map_sum
    (m := (((regionVertices D c).sort (· ≤ ·)).consecutivePairs : Multiset (Fin N × Fin N)))
    (s := (univ : Finset (Fin N × Fin N)))
    (f := fun p e ↦ if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0)
  simp only [Multiset.map_coe, Multiset.sum_coe, sum_consecutivePairs_weight φ hD hμ hc] at hswap
  rw [spanSum_map_consecutivePairs φ _ (head?_sort_regionVertices (Fin.le_def.2 (by omega))) hleaf,
    List.map_congr_left hpair, hswap]

/-- **Regions and internal vertices.** A sum over the internal vertices of the tree below `c`, whose
leaves are numbered by the left endpoints of the sides below `c`, is the sum over the regions
below `c`. -/
private theorem spanSum_dissectionTree (hD : IsDissection N D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide N e ∨ IsRootSide N e) (hc : c.1 < c.2) :
    (dissectionTree D μ c).spanSum φ c.1 =
      ∑ e, if c.1 ≤ e.1 ∧ e.2 ≤ c.2 then
        weight φ D μ e (e ∈ D ∨ e = c ∧ ¬IsSide N c) else 0 := by
  induction hn : c.2.val - c.1.val using Nat.strong_induction_on generalizing c with
  | _ n ih =>
  by_cases hs : IsSide N c
  · exact spanSum_dissectionTree_of_isSide φ hD hμ hs
  have hc2 : c.1.val + 2 ≤ c.2.val := by
    rw [isSide_iff] at hs
    rw [Fin.lt_def] at hc
    omega
  have hncr := (isDissection_iff.1 hD).2
  have hleaf := leafCount_dissectionTree (μ := μ) hncr hc
  rw [dissectionTree_of_two_le hncr hc2, leafCount_iterate_node_singleton] at hleaf
  have hcadd : c.1.val + (c.2.val - c.1.val) = c.2.val := by omega
  -- the trees below the chords between consecutive vertices of the region
  have hpair : ∀ p ∈ ((regionVertices D c).sort (· ≤ ·)).consecutivePairs,
      (dissectionTree D μ p).spanSum φ p.1 =
        ∑ e, if p.1 ≤ e.1 ∧ e.2 ≤ p.2 then weight φ D μ e (e ∈ D) else 0 := by
    intro p hp
    have hp' := of_mem_consecutivePairs_regionVertices hncr hc2 hp
    rw [ih _ (hn ▸ hp'.2.2.2) hp'.2.1 rfl]
    refine sum_congr rfl fun e _ ↦ ?_
    have : e = p ∧ ¬IsSide N p → e ∈ D := fun h ↦ h.1 ▸
      (isSide_or_mem_of_mem_consecutivePairs_regionVertices hncr hp).resolve_left h.2
    simp only [weight, or_iff_left_of_imp this]
  calc (dissectionTree D μ c).spanSum φ c.1
      -- the chain of the copies of `c`, the region below `c`, and the trees behind its upper sides
    _ = μ c • φ c.1 c.2 1 + φ c.1 c.2 (#(regionVertices D c) - 1) + PlaneForest.spanSum φ c.1
          (((regionVertices D c).sort (· ≤ ·)).consecutivePairs.map (dissectionTree D μ)) := by
      rw [dissectionTree_of_two_le hncr hc2, spanSum_iterate_node_singleton,
        spanSum_node_of_ne_nil _ _ _ (by simpa using consecutivePairs_regionVertices_ne_nil hc),
        hleaf, hcadd, add_assoc]
      simp
      -- the sum over these trees is a sum over the chords below `c` other than `c`
    _ = μ c • φ c.1 c.2 1 + φ c.1 c.2 (#(regionVertices D c) - 1) +
          ∑ e, if e ≠ c ∧ c.1 ≤ e.1 ∧ e.2 ≤ c.2 then weight φ D μ e (e ∈ D) else 0 := by
      rw [spanSum_dissectionTree_forest φ hD hμ hc2 hpair]
    _ = _ := by simp [ite_weight_eq_add φ hs, sum_add_distrib]

end Key

/-! ### The tree of the whole dissection -/

section Root

variable {m : ℕ} {D D' : Finset (Fin (m + 1) × Fin (m + 1))}
  {μ μ' : Fin (m + 1) × Fin (m + 1) →₀ ℕ}

/-- A sum over the internal vertices of the tree of a dissection is the sum over the regions, one
below the root side, one below each diagonal, and one for each further copy of a chord. -/
private theorem spanSum_dissectionTree_root {A : Type*} [AddCommMonoid A] (φ : ℕ → ℕ → ℕ → A)
    (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    (dissectionTree D μ (0, Fin.last m)).spanSum φ 0 =
      ∑ e, weight φ D μ e (e ∈ D ∨ IsRootSide (m + 1) e) := by
  have h := spanSum_dissectionTree (c := (0, Fin.last m)) φ hD
    hμ (Fin.lt_def.2 (by simp; omega))
  rw [Fin.val_zero] at h
  rw [h]
  have hs : ¬IsSide (m + 1) (0, Fin.last m) := by simp [isSide_iff]; omega
  exact sum_congr rfl fun e _ ↦ by simp [weight, hs, Fin.le_last]

/-- **The internal vertices of the tree of a dissection are its regions.** For `m ≥ 2`, assume only
diagonals of the dissection and sides have further copies. The number of internal vertices spanning
`e` is the number `μ e` of further copies of `e`, plus one if `e` is a diagonal of the dissection
or the root side. -/
theorem count_spans_dissectionTree (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e)
    (e : Fin (m + 1) × Fin (m + 1)) :
    ((dissectionTree D μ (0, Fin.last m)).spans 0).count (e.1.val, e.2.val) =
      μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0 := by
  rw [spans_def, spanSum_dissectionTree_root _ hm hD hμ, Multiset.count_sum', sum_eq_single e]
  · rw [weight, Multiset.count_add, Multiset.count_nsmul]
    split_ifs <;> simp
  · intro x _ hx
    have : (e.1.val, e.2.val) ≠ (x.1.val, x.2.val) := fun h ↦ hx <| by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
    rw [weight, Multiset.count_add, Multiset.count_nsmul]
    split_ifs <;> simp [this]
  · simp

/-- For `m ≥ 2`, the tree of a dissection of the `(m + 1)`-gon has `m` leaves. -/
private theorem leafCount_dissectionTree_root (hm : 2 ≤ m) (hD : IsDissection (m + 1) D) :
    (dissectionTree D μ (0, Fin.last m)).leafCount = m :=
  (leafCount_dissectionTree (isDissection_iff.1 hD).2 (Fin.lt_def.2 (by simp; omega))).trans
    (by simp)

/-- For `m ≥ 2`, the tree of a dissection of the `(m + 1)`-gon has `m` leaves and one internal
vertex per region, provided only diagonals of the dissection and sides have further copies. -/
theorem size_dissectionTree (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    (dissectionTree D μ (0, Fin.last m)).size = m + regionCount D μ := by
  rw [← countP_ne_zero_degrees_add_leafCount, ← spanSum_one _ 0,
    spanSum_dissectionTree_root _ hm hD hμ, leafCount_dissectionTree_root hm hD]
  rw [regionCount_def, ← card_filter_mem_or_isRootSide hD, Finsupp.degree_eq_sum μ]
  simp only [weight, sum_add_distrib, smul_eq_mul, mul_one, card_filter]
  omega

/-- For `m ≥ 2`, the tree of a dissection of the `(m + 1)`-gon is an `S`-tree exactly when the
dissection is an `S`-dissection, provided only diagonals of the dissection and sides have further
copies. -/
theorem isSTree_dissectionTree_iff (hm : 2 ≤ m) (hD : IsDissection (m + 1) D)
    (hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) :
    (dissectionTree D μ (0, Fin.last m)).IsSTree S ↔ IsSDissection S (m + 1) D μ := by
  classical
  rw [← spanSum_ite_mem_eq_zero_iff S _ 0, spanSum_dissectionTree_root _ hm hD hμ, sum_eq_zero_iff]
  have hcard : ∀ c, c ∈ D ∨ IsRootSide (m + 1) c →
      ((∃ k ∈ S, #(regionVertices D c) = k + 1) ↔ #(regionVertices D c) - 1 ∈ S) := by
    intro c hc
    have := hD.three_le_card_regionVertices (by omega) hc
    refine ⟨fun ⟨k, hk, h⟩ ↦ by simpa [h] using hk, fun h ↦ ⟨_, h, by omega⟩⟩
  simp only [mem_univ, true_imp_iff, weight, Nat.add_eq_zero_iff, smul_eq_mul, mul_eq_zero,
    ite_eq_left_iff, one_ne_zero, imp_false, not_not, ite_eq_right_iff]
  rw [forall_and]
  refine ⟨fun h ↦
      isSDissection_iff.2 ⟨hD, hμ, fun c hc ↦ (hcard c hc).2 (h.2 c hc), fun h0 ↦ ?_⟩,
    fun h ↦ ⟨fun e ↦ ?_, fun c hc ↦ (hcard c hc).1 (h.exists_card_regionVertices hc)⟩⟩
  · obtain ⟨e, he⟩ := Finsupp.ne_iff.1 h0
    exact (h.1 e).resolve_left he
  · refine or_iff_not_imp_left.2 fun he ↦ h.one_mem ?_
    rintro rfl
    exact he rfl

/-- The diagonals of a dissection are determined by the numbers of internal vertices that span each
chord. -/
private theorem subset_of_count_eq (hD : IsDissection (m + 1) D)
    (hμ' : ∀ e ∈ μ'.support, e ∈ D' ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e)
    (h : ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
      μ' e + if e ∈ D' ∨ IsRootSide (m + 1) e then 1 else 0) : D ⊆ D' := by
  intro e he
  have hdiag := hD.isDiagonal he
  have hroot : ¬IsRootSide (m + 1) e := fun h ↦ h.not_isDiagonal hdiag
  by_contra he'
  have h0 : μ' e ≠ 0 := by
    have := h e
    simp only [he, he', hroot, or_false, ite_true, ite_false] at this
    omega
  exact ((hμ' e (Finsupp.mem_support_iff.2 h0)).resolve_left he').elim
    (fun h ↦ h.not_isDiagonal hdiag) hroot

/-- The chords spanned by the internal vertices of a plane tree with `m ≥ 2` leaves are those of a
dissection of the `(m + 1)`-gon. -/
private theorem exists_add_ite_eq_count_spans (hm : 2 ≤ m) {t : PlaneTree Unit}
    (ht : t.leafCount = m) :
    ∃ (D : Finset (Fin (m + 1) × Fin (m + 1))) (μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ),
      IsDissection (m + 1) D ∧
        (∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) ∧
          ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
            (t.spans 0).count (e.1.val, e.2.val) := by
  classical
  set D : Finset (Fin (m + 1) × Fin (m + 1)) :=
    univ.filter fun e ↦ IsDiagonal (m + 1) e ∧ (e.1.val, e.2.val) ∈ t.spans 0 with hDdef
  set μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun e ↦
    (t.spans 0).count (e.1.val, e.2.val) - if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0 with hμdef
  have hD : IsDissection (m + 1) D := by
    refine isDissection_iff.2 ⟨fun d hd ↦ (mem_filter.1 hd).2.1, fun d hd e he h ↦ ?_⟩
    have h₁ := not_lt_and_lt_and_lt_of_mem_spans (mem_filter.1 hd).2.2 (mem_filter.1 he).2.2
    have h₂ := not_lt_and_lt_and_lt_of_mem_spans (mem_filter.1 he).2.2 (mem_filter.1 hd).2.2
    exact ((crosses_iff _ _).1 h).elim h₁ h₂
  have hμ : ∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e := by
    intro e he
    have hmem : (e.1.val, e.2.val) ∈ t.spans 0 := by
      by_contra h
      exact Finsupp.mem_support_iff.1 he (by simp [hμdef, Multiset.count_eq_zero_of_notMem h])
    rcases isSide_or_isRootSide_or_isDiagonal
        (Fin.lt_def.2 (le_and_lt_and_le_of_mem_spans hmem).2.1) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (mem_filter.2 ⟨mem_univ e, h, hmem⟩)
  have hroot : (0, m) ∈ t.spans 0 := by
    obtain ⟨u, ts⟩ := t
    have hts : ts ≠ [] := by
      rintro rfl
      rw [← leaf_def, leafCount_leaf] at ht
      omega
    simp [spans_node_of_ne_nil _ _ hts, ht]
  refine ⟨D, μ, hD, hμ, fun e ↦ ?_⟩
  simp only [hμdef, Finsupp.equivFunOnFinite_symm_apply_apply]
  refine Nat.sub_add_cancel ?_
  split_ifs with h
  · refine Multiset.one_le_count_iff_mem.2 (h.elim (fun h ↦ (mem_filter.1 h).2.2) fun h ↦ ?_)
    rw [isRootSide_iff_eq] at h
    simpa [h] using hroot
  · exact Nat.zero_le _

/-- Every plane tree with `m ≥ 2` leaves is the tree of a dissection of the `(m + 1)`-gon. -/
private theorem exists_dissectionTree_eq (hm : 2 ≤ m) {t : PlaneTree Unit}
    (ht : t.leafCount = m) :
    ∃ (D : Finset (Fin (m + 1) × Fin (m + 1))) (μ : Fin (m + 1) × Fin (m + 1) →₀ ℕ),
      IsDissection (m + 1) D ∧
        (∀ e ∈ μ.support, e ∈ D ∨ IsSide (m + 1) e ∨ IsRootSide (m + 1) e) ∧
          dissectionTree D μ (0, Fin.last m) = t := by
  obtain ⟨D, μ, hD, hμ, hcount⟩ := exists_add_ite_eq_count_spans hm ht
  refine ⟨D, μ, hD, hμ, ?_⟩
  have hleaf := leafCount_dissectionTree_root (μ := μ) hm hD
  refine spans_injective 0 (Multiset.ext.2 fun x ↦ ?_)
  by_cases hx : x.1 < m + 1 ∧ x.2 < m + 1
  · exact (count_spans_dissectionTree hm hD hμ (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩)).trans (hcount _)
  · rw [Multiset.count_eq_zero_of_notMem fun h ↦ hx ?_,
      Multiset.count_eq_zero_of_notMem fun h ↦ hx ?_]
    · have := le_and_lt_and_le_of_mem_spans h
      omega
    · have := le_and_lt_and_le_of_mem_spans h
      omega

/-- **The tree of a dissection** (Stanley, *Enumerative Combinatorics* 2, Proposition 6.2.1 (vi)).
For `m ≥ 2`, sending a dissection to its tree is a bijection from the `S`-dissections of the convex
`(m + 1)`-gon with `r` regions onto the plane `S`-trees with `m + r` vertices, of which `m` are
leaves. The other `r` vertices correspond to the regions. -/
theorem bijOn_dissectionTree (S : Set ℕ) (hm : 2 ≤ m) (r : ℕ) :
    Set.BijOn
      (fun p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) ↦
        dissectionTree p.1 p.2 (0, Fin.last m))
      {p | IsSDissection S (m + 1) p.1 p.2 ∧ regionCount p.1 p.2 = r} (sTrees S (m + r) m) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq h ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hS, hr⟩ := hp
    have hD := hS.isDissection
    have hμ := fun e ↦ hS.mem_or_isSide_or_isRootSide (c := e)
    exact mem_sTrees_iff.2 ⟨(isSTree_dissectionTree_iff hm hD hμ).2 hS,
      by rw [size_dissectionTree hm hD hμ, hr], leafCount_dissectionTree_root hm hD⟩
  · obtain ⟨hp, -⟩ := hp
    obtain ⟨hq, -⟩ := hq
    obtain ⟨D, μ⟩ := p
    obtain ⟨D', μ'⟩ := q
    have h₁ := fun e ↦ hp.mem_or_isSide_or_isRootSide (c := e)
    have h₂ := fun e ↦ hq.mem_or_isSide_or_isRootSide (c := e)
    have hcount : ∀ e, (μ e + if e ∈ D ∨ IsRootSide (m + 1) e then 1 else 0) =
        μ' e + if e ∈ D' ∨ IsRootSide (m + 1) e then 1 else 0 := fun e ↦ by
      rw [← count_spans_dissectionTree hm hp.isDissection h₁,
        ← count_spans_dissectionTree hm hq.isDissection h₂]
      exact congrArg (fun t : PlaneTree Unit ↦ (t.spans 0).count (e.1.val, e.2.val)) h
    obtain rfl : D = D' := Finset.Subset.antisymm
      (subset_of_count_eq hp.isDissection h₂ hcount)
      (subset_of_count_eq hq.isDissection h₁ fun e ↦ (hcount e).symm)
    exact Prod.ext rfl (Finsupp.ext fun e ↦ add_right_cancel (hcount e))
  · obtain ⟨hS, hn, hl⟩ := mem_sTrees_iff.1 ht
    obtain ⟨D, μ, hD, hμ, rfl⟩ := exists_dissectionTree_eq hm hl
    refine ⟨(D, μ), ⟨(isSTree_dissectionTree_iff hm hD hμ).1 hS, ?_⟩, rfl⟩
    rw [size_dissectionTree hm hD hμ] at hn
    exact Nat.add_left_cancel hn

/-- For `m ≥ 2`, the convex `(m + 1)`-gon has as many `S`-dissections with `r` regions as there are
plane `S`-trees with `m` leaves and `r` internal vertices. -/
theorem card_sDissections (S : Set ℕ) (hm : 2 ≤ m) (r : ℕ) :
    Nat.card {p : Finset (Fin (m + 1) × Fin (m + 1)) × (Fin (m + 1) × Fin (m + 1) →₀ ℕ) //
        IsSDissection S (m + 1) p.1 p.2 ∧ regionCount p.1 p.2 = r} =
      Nat.card (sTrees S (m + r) m) :=
  Nat.card_congr (bijOn_dissectionTree S hm r).equiv

end Root

end Polygon

end TauCeti
