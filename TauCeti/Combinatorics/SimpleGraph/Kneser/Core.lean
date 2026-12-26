/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Core.Basic
public import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Core.Coloring
import TauCeti.Data.Finset.Fiber

/-!
# Endomorphisms of Kneser graphs and cores

An endomorphism `f` of the Kneser graph `KG(α, k)` pulls each star `S_b`, the `k`-subsets
containing the point `b`, back to a coclique `f⁻¹(S_b)`. Every vertex `x` lies in exactly `k` of
these preimages, one for each point of `f x`, so for `1 ≤ k` and `2k ≤ |α|` they have total size
`k binom(|α|, k) = |α| binom(|α| - 1, k - 1)`; by the Erdős–Ko–Rado bound each has size at most
`binom(|α| - 1, k - 1)`, so every preimage of a star is a maximum coclique.

If each of these preimages is itself a star, `f⁻¹(S_b) = S_{π b}`, then `f` sends a `k`-set `x`
to `π⁻¹(x)`. The preimage of every `k`-set under `π` then has `k` elements, which for
`0 < k < |α|` forces `π` to be a permutation; so `f` is the automorphism induced by the
permutation `π⁻¹`. This is the argument of Godsil and Royle that Kneser graphs are cores, reduced
to the statement that the maximum cocliques of `KG(α, k)` are stars. For `k = 2` and `|α| ≥ 5`
that statement holds, since four pairwise intersecting pairs share a point, so `KG(α, 2)` is a
core, the Petersen graph among them.

Kneser graphs with `|α| = 2k` show that `2k < |α|` is needed: there the vertex `x` is adjacent
only to its complement, so `KG(α, k)` is a perfect matching, which for `k ≥ 2` has at least two
edges and folds onto one of them.

## Main results

* `SimpleGraph.Hom.isNIndepSet_filter_apply_mem_kneserStar`: for `1 ≤ k` and `2k ≤ |α|`, the
  preimage of a star under an endomorphism of `KG(α, k)` is a coclique of size
  `binom(|α| - 1, k - 1)`.
* `SimpleGraph.Hom.exists_kneserGraphIso_toHom_eq`: an endomorphism of `KG(α, k)` under which
  the preimage of every star is a star is induced by a permutation of `α`.
* `SimpleGraph.Hom.exists_kneserGraphIso_toHom_eq_of_five_le_card`: for `|α| ≥ 5`, every
  endomorphism of `KG(α, 2)` is induced by a permutation of `α`.
* `TauCeti.isCore_kneserGraph_two`, `TauCeti.isCore_petersenGraph`: for `|α| ≥ 5` the Kneser
  graph `KG(α, 2)` is a core; in particular the Petersen graph is a core.
* `TauCeti.not_isCore_kneserGraph_of_card_eq_two_mul`: for `k ≥ 2` and `|α| = 2k`, the Kneser
  graph `KG(α, k)` is not a core.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 7.9.1, p. 148.
-/

public section

open Finset TauCeti

namespace SimpleGraph.Hom

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- **Preimages of stars are maximum cocliques.** For `1 ≤ k` and `2k ≤ |α|`, an endomorphism
`f` of the Kneser graph `KG(α, k)` pulls the star of every point `b` back to a coclique with
`binom(|α| - 1, k - 1)` members, the independence number of `KG(α, k)`. -/
theorem isNIndepSet_filter_apply_mem_kneserStar (f : kneserGraph α k →g kneserGraph α k)
    (hk : 1 ≤ k) (hv : 2 * k ≤ Fintype.card α) (b : α) :
    (kneserGraph α k).IsNIndepSet ((Fintype.card α - 1).choose (k - 1))
      {x | f x ∈ kneserStar k b} := by
  have hind (c : α) :
      (kneserGraph α k).IsIndepSet (({x | f x ∈ kneserStar k c} : Finset _) : Set _) := by
    simpa [Set.preimage] using f.isIndepSet_preimage (isIndepSet_kneserStar (k := k) c)
  have hle (c : α) : #{x | f x ∈ kneserStar k c} ≤ (Fintype.card α - 1).choose (k - 1) :=
    card_le_of_isIndepSet_kneserGraph hv (hind c)
  -- Each vertex `x` lies in the preimages of the stars of the `k` points of `f x`.
  have hsum : ∑ c, #{x | f x ∈ kneserStar k c} =
      Fintype.card α * (Fintype.card α - 1).choose (k - 1) := by
    have hdouble := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset α)) (t := (univ : Finset {s : Finset α | s.card = k}))
      (r := fun c x ↦ c ∈ (f x : Finset α))
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter] at hdouble
    have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
      Fintype.card_finset_len k
    simp only [mem_kneserStar, hdouble]
    rw [sum_const_nat fun x _ ↦ (f x).property, card_univ, hcard]
    -- `binom(n, k) k = n binom(n - 1, k - 1)` for `n = |α| ≥ 1` and `k ≥ 1`.
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card α ≠ 0)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hn]
    simpa using (Nat.add_one_mul_choose_eq n j).symm
  refine ⟨hind b, le_antisymm (hle b) (not_lt.mp fun hlt ↦ ?_)⟩
  have hlt' := sum_lt_sum (fun c _ ↦ hle c) ⟨b, mem_univ b, hlt⟩
  rw [hsum, sum_const, card_univ, smul_eq_mul] at hlt'
  exact lt_irrefl _ hlt'

/-- **Endomorphisms that pull stars back to stars are automorphisms.** If an endomorphism `f` of
the Kneser graph `KG(α, k)` pulls the star of every point back to a star, then `f` is induced by
a permutation of `α`: there is `σ` with `f x = x.map σ` for every vertex `x`. -/
theorem exists_kneserGraphIso_toHom_eq (f : kneserGraph α k →g kneserGraph α k)
    (hf : ∀ b, ∃ a, ({x | f x ∈ kneserStar k b} : Finset _) = kneserStar k a) :
    ∃ σ : Equiv.Perm α, (σ.kneserGraphIso k).toHom = f := by
  -- With at most one vertex there is nothing to prove.
  by_cases hsub : Subsingleton {s : Finset α | s.card = k}
  · exact ⟨1, RelHom.ext fun _ ↦ hsub.elim _ _⟩
  have hk : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk ↦ hsub ⟨fun s t ↦ Subtype.ext ?_⟩
    -- Every `0`-subset is empty.
    have hs : #(s : Finset α) = k := s.property
    have ht : #(t : Finset α) = k := t.property
    rw [card_eq_zero.mp (hs.trans hk), card_eq_zero.mp (ht.trans hk)]
  have hkv : k < Fintype.card α := by
    refine not_le.mp fun hle ↦ hsub ⟨fun s t ↦ Subtype.ext ?_⟩
    -- A `k`-subset with `k ≥ |α|` is all of `α`.
    have huniv (x : {s : Finset α | s.card = k}) : (x : Finset α) = univ := by
      have hx : #(x : Finset α) = k := x.property
      exact eq_univ_of_card _ (le_antisymm (card_le_univ _) (by omega))
    rw [huniv s, huniv t]
  choose π hπ using hf
  -- `f x` is the preimage of `x` under `π`.
  have hmem (x : {s : Finset α | s.card = k}) (b : α) :
      b ∈ (f x : Finset α) ↔ π b ∈ (x : Finset α) := by
    simpa using congrArg (x ∈ ·) (hπ b)
  have hbij : Function.Bijective π :=
    Function.bijective_of_forall_card_filter_apply_mem_eq hk hkv fun s hs ↦ by
      rw [← (f ⟨s, hs⟩).property]
      exact congrArg card (Finset.ext fun b ↦ by simp [hmem ⟨s, hs⟩ b])
  refine ⟨(Equiv.ofBijective π hbij).symm, RelHom.ext fun x ↦ Subtype.ext ?_⟩
  ext b
  simp [mem_map_equiv, hmem x b]

omit [DecidableEq α] in
/-- **Endomorphisms of `KG(α, 2)`.** For `|α| ≥ 5`, every endomorphism of the Kneser graph
`KG(α, 2)` is induced by a permutation of `α`. -/
theorem exists_kneserGraphIso_toHom_eq_of_five_le_card (f : kneserGraph α 2 →g kneserGraph α 2)
    (hv : 5 ≤ Fintype.card α) : ∃ σ : Equiv.Perm α, (σ.kneserGraphIso 2).toHom = f := by
  classical
  refine exists_kneserGraphIso_toHom_eq f fun b ↦ ?_
  have hS := isNIndepSet_filter_apply_mem_kneserStar f one_le_two (by omega) b
  exact exists_eq_kneserStar_of_isIndepSet_kneserGraph_two hS.isIndepSet hv
    (by rw [hS.card_eq, Nat.choose_one_right])

end SimpleGraph.Hom

namespace TauCeti

variable {α : Type*} [Fintype α] {k : ℕ}

/-- **`KG(α, 2)` is a core** for `|α| ≥ 5`: each of its endomorphisms is bijective. -/
theorem isCore_kneserGraph_two (hv : 5 ≤ Fintype.card α) : (kneserGraph α 2).IsCore := by
  refine SimpleGraph.isCore_iff.mpr fun f ↦ ?_
  obtain ⟨σ, rfl⟩ := f.exists_kneserGraphIso_toHom_eq_of_five_le_card hv
  exact (σ.kneserGraphIso 2).bijective

/-- **The Petersen graph is a core.** -/
theorem isCore_petersenGraph : petersenGraph.IsCore :=
  isCore_kneserGraph_two (by simp)

/-- **`KG(2k, k)` is not a core** for `k ≥ 2`: it is a perfect matching with more than one
edge, properly `2`-coloured by whether a `k`-set contains a fixed point, and a bipartite core
has only the two ends of an edge as vertices. -/
theorem not_isCore_kneserGraph_of_card_eq_two_mul (hk : 2 ≤ k)
    (hv : Fintype.card α = 2 * k) : ¬ (kneserGraph α k).IsCore := by
  classical
  intro hcore
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨X, -, hXk⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k)
    (by rw [card_univ]; omega)
  have hXc : #Xᶜ = k := by rw [card_compl, hXk]; omega
  have hadj : (kneserGraph α k).Adj ⟨X, hXk⟩ ⟨Xᶜ, hXc⟩ :=
    (kneserGraph_adj_iff_disjoint (by omega)).mpr disjoint_compl_right
  -- Two disjoint `k`-sets cover `α`, so exactly one of them contains `a`.
  have hcover {x y : {s : Finset α | s.card = k}} (hxy : (kneserGraph α k).Adj x y) :
      (a ∈ (x : Finset α) ↔ a ∉ (y : Finset α)) := by
    have hd := (kneserGraph_adj.mp hxy).2
    have hu : (x : Finset α) ∪ y = univ := eq_univ_of_card _ (by
      rw [card_union_of_disjoint hd, x.property, y.property, hv, two_mul])
    have ha : a ∈ (x : Finset α) ∪ y := hu ▸ mem_univ a
    exact ⟨fun hx hy ↦ disjoint_left.mp hd hx hy, fun hy ↦ (mem_union.mp ha).resolve_right hy⟩
  -- Colouring a `k`-set by whether it contains `a` is a proper `2`-colouring.
  let C : (kneserGraph α k).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x ↦ decide (a ∈ (x : Finset α))) fun hxy ↦ by simp [hcover hxy]
  -- A bipartite core has only the two ends of an edge, while `KG(α, k)` has
  -- `binom(2k, k) ≥ 2k ≥ 4` vertices.
  have hle : #(univ : Finset {s : Finset α | s.card = k}) ≤
      #({⟨X, hXk⟩, ⟨Xᶜ, hXc⟩} : Finset {s : Finset α | s.card = k}) :=
    card_le_card fun x _ ↦ by
      rcases hcore.eq_or_eq_of_colorable_two (by simpa using C.colorable) hadj x with rfl | rfl <;>
        simp
  have hmid : (2 * k).choose 1 ≤ (2 * k).choose k := by
    simpa using Nat.choose_le_middle 1 (2 * k)
  have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
    Fintype.card_finset_len k
  rw [card_univ, hcard, hv] at hle
  have := hle.trans card_le_two
  rw [Nat.choose_one_right] at hmid
  omega

end TauCeti
