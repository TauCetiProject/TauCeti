/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.SetSeparator
public import TauCeti.Probability.GraphicalModel.Intersection

/-!
# The Markov properties of an undirected graph

Let `p` be a law on finitely many variables with finite state spaces, indexed by the vertices of
a simple graph `G`. The graph is read as a list of conditional independences in three ways.

* `p` is *pairwise Markov* for `G` when any two distinct non-adjacent variables are conditionally
  independent given all the others: `{u} ⊥ {v} | V \ {u, v}`.
* `p` is *locally Markov* for `G` when each variable is conditionally independent of the
  variables other than itself and its neighbours, given its neighbours `N(v)`:
  `{v} ⊥ V \ ({v} ∪ N(v)) | N(v)`.
* `p` is *globally Markov* for `G` when `A ⊥ B | S` whenever `S` separates `A` from `B` in `G`.
  Requiring this only for pairwise disjoint `A`, `B`, `S` gives the same property
  (`SimpleGraph.isGlobalMarkov_iff_forall_disjoint`).

For every law the global property implies the local one, since the neighbours of `v` separate `v`
from the remaining vertices, and the local property implies the pairwise one, by weak union and
decomposition. For a positive law the pairwise property implies the global one (Pearl and Paz),
so the three properties agree. Without positivity neither implication reverses: the file ends
with a pairwise Markov law that is not locally Markov and a locally Markov law that is not
globally Markov.

## Main definitions

* `SimpleGraph.IsPairwiseMarkov G p`: the pairwise Markov property.
* `SimpleGraph.IsLocalMarkov G p`: the local Markov property.
* `SimpleGraph.IsGlobalMarkov G p`: the global Markov property.

## Main statements

* `SimpleGraph.IsGlobalMarkov.isLocalMarkov`: the global property implies the local one.
* `SimpleGraph.IsLocalMarkov.isPairwiseMarkov`: the local property implies the pairwise one.
* `SimpleGraph.IsPairwiseMarkov.isGlobalMarkov_of_pos`: for a positive law the pairwise property
  implies the global one.
* `TauCeti.GraphicalModel.exists_isPairwiseMarkov_and_not_isLocalMarkov`,
  `TauCeti.GraphicalModel.exists_isLocalMarkov_and_not_isGlobalMarkov`: without positivity, the
  pairwise property does not imply the local one, nor the local property the global one.

## Implementation notes

The proof that a positive pairwise Markov law is globally Markov follows Lauritzen's proof of
Theorem 3.7, by induction on the number of vertices outside the separating set `S`. If a vertex
`c` lies outside `A ∪ B ∪ S`, then `S ∪ {c}` still separates `A` from `B`, and `S ∪ A` separates
`c` from `B` or `S ∪ B` separates `c` from `A`; the intersection property combines the two
smaller instances. Otherwise `A`, `B`, `S` cover the vertices: if `A` (or `B`) has two disjoint
nonempty parts, each part is separated from `B` by `S` together with the other part, and the
intersection property combines them; if `A` and `B` are single vertices, the separation is the
pairwise property.

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Definitions 4.4 and 4.6, Proposition 4.7 and Example 4.12.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.1, Proposition 3.4
  and Theorem 3.7.
* J. Pearl and A. Paz, *Graphoids: graph-based logic for reasoning about relevance relations*,
  in *Advances in Artificial Intelligence II*, North-Holland, 1987, 357–363.
-/

public section

noncomputable section

open Finset TauCeti.GraphicalModel
open scoped NNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

/-- The law `p` is *pairwise Markov* for `G` when any two distinct non-adjacent variables are
conditionally independent given all the other variables. -/
def IsPairwiseMarkov (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬G.Adj u v → CondIndep p {u} {v} {u, v}ᶜ

/-- The law `p` is *locally Markov* for `G` when each variable is conditionally independent of
the variables other than itself and its neighbours, given its neighbours. -/
def IsLocalMarkov (G : SimpleGraph V) [DecidableRel G.Adj] (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v, CondIndep p {v} (insert v (G.neighborFinset v))ᶜ (G.neighborFinset v)

/-- The law `p` is *globally Markov* for `G` when `A ⊥ B | S` whenever `S` separates `A` from `B`
in `G`. The sets need not be disjoint; see `SimpleGraph.isGlobalMarkov_iff_forall_disjoint`. -/
def IsGlobalMarkov (G : SimpleGraph V) (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ ⦃A B S : Finset V⦄, G.IsVertexSetSeparator S A B → CondIndep p A B S

variable {G : SimpleGraph V} {p : (∀ v, X v) → ℝ≥0} {A B S : Finset V}

theorem isPairwiseMarkov_def : G.IsPairwiseMarkov p ↔
    ∀ ⦃u v : V⦄, u ≠ v → ¬G.Adj u v → CondIndep p {u} {v} {u, v}ᶜ :=
  Iff.rfl

theorem isLocalMarkov_def [DecidableRel G.Adj] : G.IsLocalMarkov p ↔
    ∀ v, CondIndep p {v} (insert v (G.neighborFinset v))ᶜ (G.neighborFinset v) :=
  Iff.rfl

/-- The finite local Markov property as the margin identity
`p(x_∂i) p(x) = p(x_{i ∪ ∂i}) p(x_{-i})`, including at zero margins. -/
theorem isLocalMarkov_iff_margin [DecidableRel G.Adj] : G.IsLocalMarkov p ↔ ∀ i x,
    margin p (G.neighborFinset i) x * p x =
      margin p (insert i (G.neighborFinset i)) x * margin p (univ.erase i) x := by
  have hsets (i : V) :
      insert i (insert i (G.neighborFinset i))ᶜ ∪ G.neighborFinset i = univ ∧
      (insert i (G.neighborFinset i))ᶜ ∪ G.neighborFinset i = univ.erase i := by
    constructor <;> ext j <;> simp only [mem_union, mem_compl, mem_insert,
      mem_univ, mem_erase, SimpleGraph.mem_neighborFinset]
    · tauto
    · by_cases hji : j = i
      · subst j; simp
      · tauto
  simp only [isLocalMarkov_def, condIndep_iff, singleton_union, (hsets _).1, (hsets _).2,
    margin_univ]

theorem isGlobalMarkov_def : G.IsGlobalMarkov p ↔
    ∀ ⦃A B S : Finset V⦄, G.IsVertexSetSeparator S A B → CondIndep p A B S :=
  Iff.rfl

/-- The global Markov property holds as soon as `A ⊥ B | S` for pairwise disjoint `A`, `B`, `S`
with `S` separating `A` from `B`. -/
theorem isGlobalMarkov_iff_forall_disjoint : G.IsGlobalMarkov p ↔
    ∀ ⦃A B S : Finset V⦄, Disjoint A B → Disjoint A S → Disjoint B S →
      G.IsVertexSetSeparator S A B → CondIndep p A B S := by
  refine ⟨fun h A B S _ _ _ hsep => h hsep, fun h A B S hsep => ?_⟩
  have hsep' : G.IsVertexSetSeparator ↑S ↑(A \ S) ↑(B \ S) := by
    simpa only [coe_sdiff] using hsep.sdiff
  exact condIndep_sdiff_iff.1 <| h (disjoint_coe.1 (hsep'.disjoint_of_disjoint_left
    (disjoint_coe.2 sdiff_disjoint))) sdiff_disjoint sdiff_disjoint hsep'

/-! ### From the global to the local to the pairwise property -/

/-- A globally Markov law is locally Markov. -/
theorem IsGlobalMarkov.isLocalMarkov [DecidableRel G.Adj] (h : G.IsGlobalMarkov p) :
    G.IsLocalMarkov p := fun v =>
  h <| by
    simpa only [coe_compl, coe_insert, coe_singleton, coe_neighborFinset] using
      G.isVertexSetSeparator_neighborSet v

/-- A locally Markov law is pairwise Markov. -/
theorem IsLocalMarkov.isPairwiseMarkov [DecidableRel G.Adj] (h : G.IsLocalMarkov p) :
    G.IsPairwiseMarkov p := by
  intro u v huv hadj
  -- Weak union moves the vertices other than `u`, `v` and the neighbours of `u` from the right
  -- of the local property at `u` to the conditioning set.
  set R := (insert u (G.neighborFinset u))ᶜ
  have hv : v ∈ R := by simp [R, huv.symm, hadj]
  have hR : R.erase v ∪ {v} = R := by rw [union_comm, ← insert_eq, insert_erase hv]
  have h' : CondIndep p {u} (R.erase v ∪ {v}) (G.neighborFinset u) := by rw [hR]; exact h u
  replace h' := (condIndep_union_iff.1 h').2
  convert h' using 1
  ext w
  simp only [R, mem_compl, mem_insert, mem_singleton, mem_union, mem_erase, mem_neighborFinset]
  by_cases hw : G.Adj u w
  · simp only [hw, true_or, iff_true]
    rintro (rfl | rfl)
    exacts [G.ne_of_adj hw rfl, hadj hw]
  · tauto

/-! ### From the pairwise to the global property for positive laws -/

section Positive

variable (hp : ∀ x, 0 < p x)
  (ih : ∀ ⦃A' B' T : Finset V⦄, S ⊂ T → Disjoint A' T → Disjoint B' T →
    G.IsVertexSetSeparator T A' B' → CondIndep p A' B' T)
include hp ih

/-- The induction step when `A` is the union of two disjoint nonempty parts: each part is
separated from `B` by `S` together with the other part. -/
private theorem condIndep_of_union {A₁ A₂ : Finset V} (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty)
    (h₁₂ : Disjoint A₁ A₂) (hAS : Disjoint (A₁ ∪ A₂) S) (hBS : Disjoint B S)
    (hsep : G.IsVertexSetSeparator S ↑(A₁ ∪ A₂) B) : CondIndep p (A₁ ∪ A₂) B S := by
  have hAB := disjoint_coe.1 (hsep.disjoint_of_disjoint_left (disjoint_coe.2 hAS))
  have hsep' := hsep.symm
  rw [coe_union] at hsep'
  have hA₁S := disjoint_of_subset_left subset_union_left hAS
  have hA₂S := disjoint_of_subset_left subset_union_right hAS
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  have k₁ : CondIndep p B A₁ (S ∪ A₂) :=
    ih ((ssubset_iff_of_subset subset_union_left).2
        ⟨a₂, mem_union_right S ha₂, Finset.disjoint_left.1 hA₂S ha₂⟩)
      (disjoint_union_right.2 ⟨hBS, (disjoint_of_subset_left subset_union_right hAB).symm⟩)
      (disjoint_union_right.2 ⟨hA₁S, h₁₂⟩)
      (by rw [coe_union]; exact (hsep'.anti subset_rfl Set.subset_union_left).mono
            Set.subset_union_left)
  have k₂ : CondIndep p B A₂ (S ∪ A₁) :=
    ih ((ssubset_iff_of_subset subset_union_left).2
        ⟨a₁, mem_union_right S ha₁, Finset.disjoint_left.1 hA₁S ha₁⟩)
      (disjoint_union_right.2 ⟨hBS, (disjoint_of_subset_left subset_union_left hAB).symm⟩)
      (disjoint_union_right.2 ⟨hA₂S, h₁₂.symm⟩)
      (by rw [coe_union]; exact (hsep'.anti subset_rfl Set.subset_union_right).mono
            Set.subset_union_left)
  exact (condIndep_union_of_pos hp h₁₂ k₁ k₂).symm

/-- The induction step when a vertex `c` outside `A ∪ B ∪ S` is separated from `A` by `S ∪ B`:
`A ⊥ B | S ∪ {c}` and `A ⊥ {c} | S ∪ B` give `A ⊥ (B ∪ {c}) | S`. -/
private theorem condIndep_of_notMem {c : V} (hB : B.Nonempty) (hcA : c ∉ A) (hcB : c ∉ B)
    (hcS : c ∉ S) (hAS : Disjoint A S) (hBS : Disjoint B S) (hsep : G.IsVertexSetSeparator S A B)
    (hc : G.IsVertexSetSeparator ↑(S ∪ B) {c} A) : CondIndep p A B S := by
  have hAB := disjoint_coe.1 (hsep.disjoint_of_disjoint_left (disjoint_coe.2 hAS))
  obtain ⟨b, hb⟩ := hB
  have k₁ : CondIndep p A B (S ∪ {c}) :=
    ih ((ssubset_iff_of_subset subset_union_left).2 ⟨c, by simp, hcS⟩)
    (disjoint_union_right.2 ⟨hAS, disjoint_singleton_right.2 hcA⟩)
    (disjoint_union_right.2 ⟨hBS, disjoint_singleton_right.2 hcB⟩)
    (hsep.mono (by simp))
  have k₂ : CondIndep p A {c} (S ∪ B) :=
    ih ((ssubset_iff_of_subset subset_union_left).2
        ⟨b, mem_union_right S hb, Finset.disjoint_left.1 hBS hb⟩)
    (disjoint_union_right.2 ⟨hAS, hAB⟩)
    (disjoint_singleton_left.2 (by simp [hcS, hcB])) (by simpa using hc.symm)
  exact (condIndep_union_of_pos hp (disjoint_singleton_right.2 hcB) k₁ k₂).mono_right
    subset_union_left

end Positive

/-- The induction step of the pairwise-to-global implication for positive laws, assuming the
conclusion for every strictly larger separating set. -/
private theorem IsPairwiseMarkov.condIndep_of_pos (h : G.IsPairwiseMarkov p) (hp : ∀ x, 0 < p x)
    (ih : ∀ ⦃A' B' T : Finset V⦄, S ⊂ T → Disjoint A' T → Disjoint B' T →
      G.IsVertexSetSeparator T A' B' → CondIndep p A' B' T)
    (hAS : Disjoint A S) (hBS : Disjoint B S) (hsep : G.IsVertexSetSeparator S A B) :
    CondIndep p A B S := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact condIndep_empty_left
  obtain rfl | hB := B.eq_empty_or_nonempty
  · exact condIndep_empty_right
  -- A vertex outside `A ∪ B ∪ S` enlarges the separating set.
  by_cases hcov : ∃ c, c ∉ A ∧ c ∉ B ∧ c ∉ S
  · obtain ⟨c, hcA, hcB, hcS⟩ := hcov
    rcases hsep.union_left_or_union_right c with hc | hc
    · exact (condIndep_of_notMem hp ih hA hcB hcA hcS hBS hAS hsep.symm
        (by rwa [coe_union])).symm
    · exact condIndep_of_notMem hp ih hB hcA hcB hcS hAS hBS hsep (by rwa [coe_union])
  push Not at hcov
  -- Otherwise split `A` or `B` into two nonempty parts, if one has two vertices.
  obtain ⟨a, rfl⟩ | ⟨a, ha, a', ha', haa'⟩ := hA.exists_eq_singleton_or_nontrivial
  · obtain ⟨b, rfl⟩ | ⟨b, hb, b', hb', hbb'⟩ := hB.exists_eq_singleton_or_nontrivial
    · -- `A = {a}` and `B = {b}`: this is the pairwise property.
      have hab : a ≠ b := by
        simpa using hsep.disjoint_of_disjoint_left (disjoint_coe.2 hAS)
      have hadj : ¬G.Adj a b := fun hadj => by
        obtain ⟨v, hv, hvS⟩ := hsep.exists_mem_support
          (mem_coe.2 (mem_singleton_self a)) (mem_coe.2 (mem_singleton_self b)) hadj.toWalk
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl
        exacts [disjoint_singleton_left.1 hAS hvS, disjoint_singleton_left.1 hBS hvS]
      have hS : S = {a, b}ᶜ := by
        ext v
        by_cases hva : v = a
        · simpa [hva] using disjoint_singleton_left.1 hAS
        by_cases hvb : v = b
        · simpa [hvb] using disjoint_singleton_left.1 hBS
        simpa [hva, hvb] using hcov v (by simpa using hva) (by simpa using hvb)
      exact hS ▸ h hab hadj
    · rw [mem_coe] at hb hb'
      rw [← insert_erase hb, insert_eq] at hsep hBS ⊢
      exact (condIndep_of_union hp ih (singleton_nonempty b) ⟨b', by simp [hb', hbb'.symm]⟩
        (disjoint_singleton_left.2 (notMem_erase b B)) hBS hAS hsep.symm).symm
  · rw [mem_coe] at ha ha'
    rw [← insert_erase ha, insert_eq] at hsep hAS ⊢
    exact condIndep_of_union hp ih (singleton_nonempty a) ⟨a', by simp [ha', haa'.symm]⟩
      (disjoint_singleton_left.2 (notMem_erase a A)) hAS hBS hsep

/-- **Pearl–Paz.** A positive law that is pairwise Markov for `G` is globally Markov for `G`. -/
theorem IsPairwiseMarkov.isGlobalMarkov_of_pos (h : G.IsPairwiseMarkov p) (hp : ∀ x, 0 < p x) :
    G.IsGlobalMarkov p := by
  refine isGlobalMarkov_iff_forall_disjoint.2 fun A B S _ hAS hBS hsep => ?_
  clear ‹Disjoint A B›
  induction hn : #Sᶜ using Nat.strong_induction_on generalizing A B S with
  | _ n ih =>
    refine h.condIndep_of_pos hp (fun A' B' T hST hA'T hB'T hsep' => ?_) hAS hBS hsep
    exact ih _ (hn ▸ card_lt_card (compl_lt_compl_iff_lt.2 hST)) A' B' T hA'T hB'T hsep' rfl

end SimpleGraph

namespace TauCeti.GraphicalModel

/-! ### Without positivity neither implication reverses -/

/-- A pairwise Markov law need not be locally Markov (Evans, Example 4.12). On the graph with
edges `0 – 1`, `0 – 2`, `1 – 2`, `2 – 3`, let `X 2` and `X 3` be independent fair bits and
`X 0 = X 1 = X 3`. The two missing edges ask `{0} ⊥ {3} | {1, 2}` and `{1} ⊥ {3} | {0, 2}`, which
hold because each of `X 0`, `X 1`, `X 3` determines the others; the local property at `3` asks
`{3} ⊥ {0, 1} | {2}`, which fails. -/
theorem exists_isPairwiseMarkov_and_not_isLocalMarkov :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (p : (Fin 4 → Bool) → ℝ≥0),
      G.IsPairwiseMarkov p ∧ ¬G.IsLocalMarkov p := by
  set G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3)}
  have hG : ∀ i j, G.Adj i j ↔ (s(i, j) = s(0, 1) ∨ s(i, j) = s(0, 2) ∨ s(i, j) = s(1, 2) ∨
      s(i, j) = s(2, 3)) ∧ i ≠ j := fun i j => by
    simp [G]
  have : DecidableRel G.Adj := fun i j => decidable_of_iff _ (hG i j).symm
  -- Two distinct non-adjacent vertices avoid `2` and leave a third vertex other than `2`.
  have hw : ∀ u v, u ≠ v → ¬G.Adj u v → u ≠ 2 ∧ ∃ w, w ≠ u ∧ w ≠ v ∧ w ≠ 2 := by
    simp only [hG]
    decide
  have hN : G.neighborFinset 3 = {2} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, hG, mem_singleton]
    revert v
    decide
  set p : (Fin 4 → Bool) → ℝ≥0 := fun y => if ∀ i ≠ 2, y i = y 3 then 1 else 0
  refine ⟨G, this, p, fun u v huv hadj => condIndep_of_determined fun y z hy hz h => ?_,
    fun h => ?_⟩
  · simp only [p, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hy hz
    obtain ⟨hu, w, hwu, hwv, hw2⟩ := hw u v huv hadj
    simp only [mem_singleton, forall_eq]
    rw [hy u hu, hz u hu, ← hy w hw2, ← hz w hw2, h w (by simp [hwu, hwv])]
  · -- At the configuration `0000`: `p(x_2) p(x) = 2 · 1`, but `p(x_{2,3}) p(x_{0,1,2}) = 1 · 1`.
    have := condIndep_iff.1 (h 3) fun _ => false
    rw [hN] at this
    simp only [margin_def, p, sum_boole, filter_filter] at this
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at this
    exact absurd this (by decide)

/-- A locally Markov law need not be globally Markov. On the graph with the two edges `0 – 1` and
`2 – 3`, let all four variables be copies of one fair bit. Each variable is determined by its
only neighbour, so the law is locally Markov; but `∅` separates `{0}` from `{2}`, and `X 0 = X 2`
is not independent of itself. -/
theorem exists_isLocalMarkov_and_not_isGlobalMarkov :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (p : (Fin 4 → Bool) → ℝ≥0),
      G.IsLocalMarkov p ∧ ¬G.IsGlobalMarkov p := by
  set G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
  have hG : ∀ i j, G.Adj i j ↔ (s(i, j) = s(0, 1) ∨ s(i, j) = s(2, 3)) ∧ i ≠ j := fun i j => by
    simp [G]
  have : DecidableRel G.Adj := fun i j => decidable_of_iff _ (hG i j).symm
  have hnbr : ∀ v, ∃ w, G.Adj v w := by
    simp only [hG]
    decide
  -- No edge joins `{0, 1}` to `{2, 3}`, so `∅` separates `{0}` from `{2}`.
  have hsep : G.IsVertexSetSeparator ∅ {0} {2} := by
    have hadj : ∀ u w, G.Adj u w → u.val / 2 = w.val / 2 := by
      simp only [hG]
      decide
    have hwalk : ∀ {u w : Fin 4}, G.Walk u w → u.val / 2 = w.val / 2 := by
      intro u w q
      induction q with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    refine SimpleGraph.isVertexSetSeparator_empty_iff.2 fun a ha b hb ⟨q⟩ => ?_
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    exact absurd (hwalk q) (by decide)
  set p : (Fin 4 → Bool) → ℝ≥0 := fun y => if ∀ i, y i = y 0 then 1 else 0
  refine ⟨G, this, p, fun v => condIndep_of_determined fun y z hy hz h => ?_, fun h => ?_⟩
  · simp only [p, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hy hz
    obtain ⟨w, hw⟩ := hnbr v
    intro u _
    rw [hy u, hz u, ← hy w, ← hz w, h w ((SimpleGraph.mem_neighborFinset _ _ _).2 hw)]
  · -- At the configuration `0000`: `p(x_∅) p(x_{0,2}) = 2 · 1`, but `p(x_0) p(x_2) = 1 · 1`.
    have := condIndep_iff.1 (h (A := {0}) (B := {2}) (S := ∅) (by simpa using hsep))
      fun _ => false
    simp only [margin_def, p, sum_boole, filter_filter] at this
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at this
    exact absurd this (by decide)

end TauCeti.GraphicalModel
