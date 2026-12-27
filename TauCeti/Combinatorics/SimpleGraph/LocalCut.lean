/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.SimpleGraph.MinSpanningForest.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic

/-!
# Locally optimal cuts of simple graphs

For a simple graph `G` on `V`, edge weights `c : Sym2 V → M`, and a vertex set `S : Set V`, the
*cut weight* `G.cutWeight c S` is `SimpleGraph.totalWeight c (G.between S Sᶜ)`, the sum of `c` over
the edges of `G` with exactly one endpoint in `S`. A cut `S` is *locally optimal*
(`G.IsLocalMaxCut c S`) if moving any single vertex to the opposite side does not increase the cut
weight: `G.cutWeight c (S ∆ {v}) ≤ G.cutWeight c S` for every `v : V`.

The main theorem (`SimpleGraph.sum_le_two_mul_cutWeight`, and its finite-support generalization
`SimpleGraph.IsLocalMaxCut.sum_le_two_mul_cutWeight_of_finite`) states that for any graph whose
nonzero-weight edges form a finite set, every locally optimal cut captures at least half the total
edge weight: `∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S`. No nonnegativity assumption on `c` is
required; the weights may have either sign. When the weights are nonnegative on `G.edgeSet`, every
competing cut `T` satisfies `G.cutWeight c T ≤ 2 * G.cutWeight c S`
(`SimpleGraph.IsLocalMaxCut.cutWeight_le_two_mul`), giving the classical factor-`2` guarantee of
local search for Max-Cut.

For unit weights, a cut of a finite-edge locally finite graph is locally optimal if and only if at
least half of the edges incident to every vertex cross the cut
(`SimpleGraph.isLocalMaxCut_one_iff_forall_degree`), and therefore contains at least half of the
edges of `G` (`SimpleGraph.ncard_edgeSet_le_two_mul_ncard_between`,
`SimpleGraph.card_edgeFinset_le_two_mul_card_between`). Maximizing `cutWeight` over subsets of the
endpoints of nonzero-weight edges yields a finite globally optimal—and hence locally optimal—cut
(`SimpleGraph.exists_finset_forall_cutWeight_le`, `SimpleGraph.exists_finset_isLocalMaxCut`),
implying that every graph admits a cut with at least half the total edge weight
(`SimpleGraph.exists_sum_le_two_mul_cutWeight`) and a bipartite spanning subgraph with at least half
the edges (`SimpleGraph.exists_isBipartite_edgeSet_ncard`).

## Main definitions

* `SimpleGraph.cutWeight G c S`: `totalWeight c (G.between S Sᶜ)`, the sum of `c` over the edges of
  `G` crossing the cut `(S, Sᶜ)`.
* `SimpleGraph.IsLocalMaxCut G c S`: toggling any single vertex `v` (`S ∆ {v}`) does not increase
  `G.cutWeight c`.

## Main statements

* `SimpleGraph.edgeSet_between_symmDiff_singleton`: toggling `v` toggles the cut membership of
  exactly the edges incident to `v`.
* `SimpleGraph.isLocalMaxCut_iff_forall_incidenceSet`: local optimality holds if and only if at
  every vertex `v`, the uncut incident edges weigh at most as much as the cut incident edges.
* `SimpleGraph.IsLocalMaxCut.sum_sdiff_le_cutWeight`: in a locally optimal cut, the uncut edges
  weigh at most as much as the cut edges.
* `SimpleGraph.sum_le_two_mul_cutWeight`: for a graph with finitely many edges, arbitrary signed
  weights, and a locally optimal cut `S`, `∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S`.
* `SimpleGraph.IsLocalMaxCut.cutWeight_le_two_nsmul`,
  `SimpleGraph.IsLocalMaxCut.cutWeight_le_two_mul`: for nonnegative weights (without requiring a
  linear order), every cut weighs at most twice any locally optimal cut.
* `SimpleGraph.exists_finset_forall_cutWeight_le`, `SimpleGraph.exists_finset_isLocalMaxCut`,
  `SimpleGraph.exists_sum_le_two_mul_cutWeight`: existence of globally and locally optimal cuts and
  half-weight cuts.
* `SimpleGraph.exists_isBipartite_edgeSet_ncard`: every graph has a bipartite spanning subgraph with
  at least half the edges (in `Set.ncard`).

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 2.5 (Local Search for Max-Cut).
-/

public section

open scoped symmDiff Finset

namespace SimpleGraph

variable {V W M R : Type*}

/-! ### Cut edges and cut weight -/

section CutWeight

/-- The edge set of `G.between S Sᶜ` consists of the edges of `G` with one endpoint in `S` and
the other outside `S`. -/
theorem edgeSet_between_compl (G : SimpleGraph V) (S : Set V) :
    (G.between S Sᶜ).edgeSet = {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)} := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ ⟨x, hx, y, hy, rfl⟩)
      (fun ⟨hx, hy⟩ ↦ ⟨y, hy, x, hx, Sym2.eq_swap⟩), ?_⟩
    rintro ⟨u, hu, v, hv, heq⟩
    exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h1 ▸ hu, h2 ▸ hv⟩)
      (fun ⟨h1, h2⟩ ↦ .inr ⟨h1 ▸ hv, h2 ▸ hu⟩)

private theorem edgeSet_between_singleton_compl (G : SimpleGraph V) (v : V) :
    (G.between {v} {v}ᶜ).edgeSet = G.incidenceSet v := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_singleton_iff, Set.mem_compl_iff,
      mk'_mem_incidenceSet_iff]
    refine and_congr_right fun hadj ↦ ?_
    have hne : x ≠ y := G.ne_of_adj hadj
    exact ⟨fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp,
      fun h ↦ h.elim (fun hx ↦ .inl ⟨hx.symm, hx ▸ hne.symm⟩)
        (fun hy ↦ .inr ⟨hy ▸ hne, hy.symm⟩)⟩

/-- Moving a single vertex `v` across the cut `S` toggles the cut membership of precisely the
edges of `G` incident to `v`. -/
theorem edgeSet_between_symmDiff_singleton (G : SimpleGraph V) (S : Set V) (v : V) :
    (G.between (S ∆ {v}) (S ∆ {v})ᶜ).edgeSet = (G.between S Sᶜ).edgeSet ∆ G.incidenceSet v := by
  rw [between_eq_inf_top_between, top_between_symmDiff, inf_symmDiff_distrib_left,
    ← between_eq_inf_top_between, ← between_eq_inf_top_between, edgeSet_symmDiff,
    edgeSet_between_singleton_compl]

section Monoid

variable [AddCommMonoid M]

/-- The weight of the cut of `S` in `G` with respect to edge weights `c : Sym2 V → M`: the total
weight of the cut graph `G.between S Sᶜ`. -/
noncomputable def cutWeight (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) : M :=
  totalWeight c (G.between S Sᶜ)

theorem cutWeight_def (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c S = totalWeight c (G.between S Sᶜ) :=
  (rfl)

/-- Explicit endpoint characterization of `cutWeight`. -/
theorem cutWeight_eq_finsum (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c S = ∑ᶠ e ∈ {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}, c e := by
  rw [cutWeight_def, totalWeight_def, edgeSet_between_compl]

/-- The empty cut has weight `0`. -/
@[simp]
theorem cutWeight_empty (G : SimpleGraph V) (c : Sym2 V → M) : G.cutWeight c ∅ = 0 := by
  have h : G.between ∅ (∅ : Set V)ᶜ = ⊥ := by ext u v; simp [between_adj]
  rw [cutWeight_def, h, totalWeight_bot]

/-- Taking the complement of a vertex set preserves its cut weight. -/
@[simp]
theorem cutWeight_compl (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c Sᶜ = G.cutWeight c S := by
  rw [cutWeight_def, cutWeight_def, compl_compl, between_comm]

/-- The full vertex set has cut weight `0`. -/
@[simp]
theorem cutWeight_univ (G : SimpleGraph V) (c : Sym2 V → M) : G.cutWeight c Set.univ = 0 := by
  rw [← Set.compl_empty, cutWeight_compl, cutWeight_empty]

/-- Every cut in the empty graph has weight `0`. -/
@[simp]
theorem cutWeight_bot (c : Sym2 V → M) (S : Set V) : (⊥ : SimpleGraph V).cutWeight c S = 0 := by
  have h : (⊥ : SimpleGraph V).between S Sᶜ = ⊥ := by ext u v; simp [between_adj]
  rw [cutWeight_def, h, totalWeight_bot]

/-- When the cut graph has finitely many edges, `cutWeight` is a `Finset` sum over the cut edges. -/
theorem cutWeight_eq_sum_edgeFinset (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V)
    [Fintype (G.between S Sᶜ).edgeSet] :
    G.cutWeight c S = ∑ e ∈ (G.between S Sᶜ).edgeFinset, c e :=
  totalWeight_eq_sum_edgeFinset c (G.between S Sᶜ)

/-- Pulling a cut and edge weights back along a graph isomorphism preserves `cutWeight`. -/
theorem Iso.cutWeight_preimage {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : Sym2 W → M) (T : Set W) :
    G.cutWeight (c ∘ Sym2.map f) (f ⁻¹' T) = H.cutWeight c T := by
  rw [cutWeight_def, cutWeight_def, totalWeight_def, totalWeight_def]
  refine finsum_mem_eq_of_bijOn (Sym2.map f) ⟨?_, (Sym2.map.injective f.injective).injOn, ?_⟩
    (fun _ _ ↦ rfl)
  · intro e he; induction e using Sym2.ind with | _ x y =>
      simpa only [Sym2.map_mk, mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_preimage,
        f.map_adj_iff] using he
  · intro e he; induction e using Sym2.ind with | _ u v =>
      refine ⟨s(f.symm u, f.symm v), ?_, by simp⟩
      simpa only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_preimage,
        f.apply_symm_apply, f.symm.map_adj_iff] using he

/-- For nonnegative weights on a graph with finitely many nonzero-weight edges, every cut has
weight at most the total edge weight. -/
theorem cutWeight_le_sum [Preorder M] [IsOrderedAddMonoid M] {G : SimpleGraph V}
    {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (hpos : ∀ e ∈ G.edgeSet, 0 ≤ c e) (S : Set V) :
    G.cutWeight c S ≤ ∑ᶠ e ∈ G.edgeSet, c e := by
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  rw [cutWeight_def, totalWeight_def, ← finsum_mem_add_sdiff' hsub hc]
  exact le_add_of_nonneg_right (finsum_nonneg fun e ↦ finsum_nonneg fun he ↦ hpos e he.left)

private theorem cutWeight_split_incidence {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (S : Set V) (v : V) :
    G.cutWeight c S =
      (∑ᶠ e ∈ (G.between S Sᶜ).edgeSet \ G.incidenceSet v, c e) +
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e := by
  have hcut : ((G.between S Sᶜ).edgeSet ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ (edgeSet_mono between_le))
  rw [cutWeight_def, totalWeight_def, add_comm, finsum_mem_inter_add_sdiff' (G.incidenceSet v) hcut]

private theorem cutWeight_symmDiff_singleton_split {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (S : Set V) (v : V) :
    G.cutWeight c (S ∆ {v}) =
      (∑ᶠ e ∈ (G.between S Sᶜ).edgeSet \ G.incidenceSet v, c e) +
        ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e := by
  have h1 : (((G.between S Sᶜ).edgeSet \ G.incidenceSet v) ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _
      (Set.sdiff_subset.trans (edgeSet_mono between_le)))
  have h2 : ((G.incidenceSet v \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ (Set.sdiff_subset.trans (incidenceSet_subset G v)))
  rw [cutWeight_def, totalWeight_def, edgeSet_between_symmDiff_singleton, symmDiff_def,
    finsum_mem_union' disjoint_sdiff_sdiff h1 h2]

/-- Additive balance identity for moving a single vertex `v` across `S`: the new cut weight plus
the old cut edges at `v` equals the old cut weight plus the newly cut edges at `v`. -/
theorem cutWeight_symmDiff_singleton_add {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (S : Set V) (v : V) :
    G.cutWeight c (S ∆ {v}) + ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e =
      G.cutWeight c S + ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e := by
  rw [cutWeight_symmDiff_singleton_split hc S v, cutWeight_split_incidence hc S v]
  ac_rfl

end Monoid

/-- Unit-weight `cutWeight` in `ℕ` equals the cardinality `Set.ncard` of the cut edge set. -/
theorem cutWeight_one_eq_ncard (G : SimpleGraph V) (S : Set V) :
    G.cutWeight (fun _ ↦ (1 : ℕ)) S = (G.between S Sᶜ).edgeSet.ncard := by
  simp [cutWeight_def, totalWeight_def]

/-- When the cut graph has finitely many edges, unit-weight `cutWeight` in `ℕ` counts the cut
edges. -/
theorem cutWeight_one_eq_card_edgeFinset (G : SimpleGraph V) (S : Set V)
    [Fintype (G.between S Sᶜ).edgeSet] :
    G.cutWeight (fun _ ↦ (1 : ℕ)) S = #(G.between S Sᶜ).edgeFinset := by
  rw [cutWeight_eq_sum_edgeFinset, Finset.sum_const, smul_eq_mul, mul_one]

end CutWeight

/-! ### Locally optimal cuts -/

section LocalMaxCut

section Monoid

variable [AddCommMonoid M]

/-- A vertex set `S` is a *locally optimal cut* of `G` for edge weights `c` if moving any single
vertex `v` to the opposite side does not increase the cut weight. -/
def IsLocalMaxCut [LE M] (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) : Prop :=
  ∀ v : V, G.cutWeight c (S ∆ {v}) ≤ G.cutWeight c S

theorem isLocalMaxCut_def [LE M] {G : SimpleGraph V} {c : Sym2 V → M} {S : Set V} :
    G.IsLocalMaxCut c S ↔ ∀ v : V, G.cutWeight c (S ∆ {v}) ≤ G.cutWeight c S :=
  (Iff.rfl)

/-- Every globally maximum cut is locally optimal. -/
theorem isLocalMaxCut_of_forall_cutWeight_le [LE M] {G : SimpleGraph V} {c : Sym2 V → M}
    {S : Set V} (hS : ∀ T : Set V, G.cutWeight c T ≤ G.cutWeight c S) :
    G.IsLocalMaxCut c S :=
  fun v ↦ hS (S ∆ {v})

/-- A vertex set is a locally optimal cut if and only if its complement is. -/
@[simp]
theorem isLocalMaxCut_compl_iff [LE M] {G : SimpleGraph V} {c : Sym2 V → M} {S : Set V} :
    G.IsLocalMaxCut c Sᶜ ↔ G.IsLocalMaxCut c S := by
  have hcomp (v : V) : Sᶜ ∆ {v} = (S ∆ {v})ᶜ := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto
  simp only [isLocalMaxCut_def, hcomp, cutWeight_compl]

/-- Graph isomorphisms preserve local optimality of cuts. -/
theorem Iso.isLocalMaxCut_preimage_iff [LE M] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (c : Sym2 W → M) (T : Set W) :
    G.IsLocalMaxCut (c ∘ Sym2.map f) (f ⁻¹' T) ↔ H.IsLocalMaxCut c T := by
  have hpre (v : V) : (f ⁻¹' T) ∆ {v} = f ⁻¹' (T ∆ {f v}) := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_singleton_iff, f.injective.eq_iff]
  simp only [isLocalMaxCut_def, hpre, f.cutWeight_preimage]
  exact ⟨fun h w ↦ by obtain ⟨v, rfl⟩ := f.surjective w; exact h v, fun h v ↦ h (f v)⟩

/-- Moving `v` across `S` does not increase the cut weight if and only if the uncut edges incident
to `v` weigh at most as much as the cut edges incident to `v`. -/
theorem cutWeight_symmDiff_singleton_le_iff [LE M] [AddLeftMono M] [AddLeftReflectLE M]
    {G : SimpleGraph V} {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (S : Set V) (v : V) :
    G.cutWeight c (S ∆ {v}) ≤ G.cutWeight c S ↔
      ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e ≤
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e := by
  rw [cutWeight_symmDiff_singleton_split hc S v, cutWeight_split_incidence hc S v,
    add_le_add_iff_left]

/-- Local optimality characterization at each vertex: `S` is locally optimal if and only if at every
vertex `v`, the uncut incident edges weigh at most as much as the cut incident edges. -/
theorem isLocalMaxCut_iff_forall_incidenceSet [LE M] [AddLeftMono M] [AddLeftReflectLE M]
    {G : SimpleGraph V} {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (S : Set V) :
    G.IsLocalMaxCut c S ↔
      ∀ v : V, ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e ≤
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e :=
  forall_congr' fun v ↦ cutWeight_symmDiff_singleton_le_iff hc S v

end Monoid

/-- On a locally finite graph with finitely many edges and unit weights, `S` is locally optimal if
and only if at least half of the edges incident to every vertex cross the cut. -/
theorem isLocalMaxCut_one_iff_forall_degree (G : SimpleGraph V) (S : Set V)
    [Finite G.edgeSet] [G.LocallyFinite] [(G.between S Sᶜ).LocallyFinite] :
    G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S ↔ ∀ v : V, G.degree v ≤ 2 * (G.between S Sᶜ).degree v := by
  rw [isLocalMaxCut_iff_forall_incidenceSet ((Set.toFinite _).inter_of_left _) S]
  refine forall_congr' fun v ↦ ?_
  have hinter : (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v = (G.between S Sᶜ).incidenceSet v :=
    edgeSet_inter_incidenceSet_of_le between_le v
  have hsdiff : G.incidenceSet v \ (G.between S Sᶜ).edgeSet =
      G.incidenceSet v \ (G.between S Sᶜ).incidenceSet v := by
    rw [← hinter, Set.sdiff_inter_self_eq_sdiff]
  have hsub : (G.between S Sᶜ).incidenceSet v ⊆ G.incidenceSet v :=
    hinter ▸ Set.inter_subset_right
  have hfin : ((G.between S Sᶜ).incidenceSet v).Finite :=
    (Set.toFinite _).subset (hsub.trans (incidenceSet_subset G v))
  rw [hinter, hsdiff, finsum_one, finsum_one, Set.ncard_sdiff hsub hfin, ncard_incidenceSet,
    ncard_incidenceSet]
  have hdeg : (G.between S Sᶜ).degree v ≤ G.degree v := degree_le_of_le between_le
  omega

end LocalMaxCut

/-! ### The half-weight guarantee -/

section HalfBound

private theorem card_filter_mem_pair_eq_two [DecidableEq V] {U : Finset V} {e : Sym2 V}
    (hne : ¬e.IsDiag) (hU : ∀ v ∈ e, v ∈ U) : #{v ∈ U | v ∈ e} = 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := hne
    have hpair : ({v ∈ U | v ∈ s(x, y)} : Finset V) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.right, fun h ↦ ⟨hU v (Sym2.mem_iff.mpr h), h⟩⟩
    rw [hpair, Finset.card_pair hxy]

private theorem card_filter_mem_pair_between [DecidableEq V] {G : SimpleGraph V} {T : Set V}
    [DecidablePred (· ∈ T)] {U : Finset V} {e : Sym2 V} (he : e ∈ (G.between T Tᶜ).edgeSet)
    (hU : ∀ v ∈ e, v ∈ U) : #{v ∈ U.filter (· ∈ T) | v ∈ e} = 1 := by
  have key {a b : V} (ha : a ∈ T) (hb : b ∉ T) (haU : a ∈ U) :
      #{v ∈ U.filter (· ∈ T) | v ∈ s(a, b)} = 1 := by
    have hsing : ({v ∈ U.filter (· ∈ T) | v ∈ s(a, b)} : Finset V) = {a} := by
      ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hvT⟩, h⟩ ↦ h.resolve_right fun hvb ↦ hb (hvb ▸ hvT),
        by rintro rfl; exact ⟨⟨haU, ha⟩, Or.inl rfl⟩⟩
    rw [hsing, Finset.card_singleton]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff] at he
    rcases he.right with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact key hx hy (hU x (Sym2.mem_mk_left x y))
    · rw [Sym2.eq_swap]; exact key hy hx (hU y (Sym2.mem_mk_right x y))

private theorem sum_incidence_subset_eq [DecidableEq V] [AddCommMonoid M]
    (c : Sym2 V → M) (F : Finset (Sym2 V)) (U : Finset V) :
    ∑ v ∈ U, ∑ e ∈ F with v ∈ e, c e = ∑ e ∈ F, #{v ∈ U | v ∈ e} • c e := by
  calc
    ∑ v ∈ U, ∑ e ∈ F with v ∈ e, c e
        = ∑ v ∈ U, ∑ e ∈ F, if v ∈ e then c e else 0 := by simp only [Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ v ∈ U, if v ∈ e then c e else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, #{v ∈ U | v ∈ e} • c e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]

/-- Double-counting edge weights over a finite vertex set `U` containing both endpoints of every
non-diagonal pair in `F`. -/
private theorem sum_incidence_eq_two_nsmul [DecidableEq V] [AddCommMonoid M]
    (c : Sym2 V → M) {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬e.IsDiag) {U : Finset V}
    (hU : ∀ e ∈ F, ∀ v ∈ e, v ∈ U) :
    ∑ v ∈ U, ∑ e ∈ F with v ∈ e, c e = 2 • ∑ e ∈ F, c e := by
  rw [sum_incidence_subset_eq, two_nsmul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he ↦ by
    rw [card_filter_mem_pair_eq_two (hF e he) (hU e he), two_nsmul]

/-- Express a `finsum` over `A ∩ G.incidenceSet v` (for `A ⊆ G.edgeSet`) as a filtered `Finset`
sum over the finite support of `c` on `A`. -/
private theorem finsum_inter_incidenceSet_eq_sum_filter [DecidableEq V] [AddCommMonoid M]
    {G : SimpleGraph V} (c : Sym2 V → M) {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet)
    (hfin : (A ∩ Function.support c).Finite) (v : V) :
    ∑ᶠ e ∈ A ∩ G.incidenceSet v, c e = ∑ e ∈ hfin.toFinset with v ∈ e, c e := by
  refine finsum_mem_eq_sum_of_inter_support_eq c ?_
  have hinc (e : Sym2 V) : e ∈ G.incidenceSet v ↔ e ∈ G.edgeSet ∧ v ∈ e := Iff.rfl
  ext e
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, hinc,
    Set.Finite.mem_toFinset]
  exact ⟨fun ⟨⟨he, _, hv⟩, hs⟩ ↦ ⟨⟨⟨he, hs⟩, hv⟩, hs⟩,
    fun ⟨⟨⟨he, hs⟩, hv⟩, _⟩ ↦ ⟨⟨he, hA he, hv⟩, hs⟩⟩

private theorem IsLocalMaxCut.sum_filter_sdiff_le [DecidableEq V] [AddCommMonoid M]
    [LE M] [AddLeftMono M] [AddLeftReflectLE M] {G : SimpleGraph V} {c : Sym2 V → M}
    {S : Set V} (hS : G.IsLocalMaxCut c S)
    (hin_fin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite)
    (hcut_fin : ((G.between S Sᶜ).edgeSet ∩ Function.support c).Finite) (v : V) :
    ∑ e ∈ hin_fin.toFinset with v ∈ e, c e ≤ ∑ e ∈ hcut_fin.toFinset with v ∈ e, c e := by
  have hc : (G.edgeSet ∩ Function.support c).Finite :=
    (hcut_fin.union hin_fin).subset fun e ⟨he, hs⟩ ↦
      (Classical.em (e ∈ (G.between S Sᶜ).edgeSet)).imp (⟨·, hs⟩) (⟨⟨he, ·⟩, hs⟩)
  have hv := (cutWeight_symmDiff_singleton_le_iff hc S v).mp (hS v)
  have hset : G.incidenceSet v \ (G.between S Sᶜ).edgeSet =
      (G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ G.incidenceSet v := by
    rw [← Set.inter_sdiff_right_comm, Set.inter_eq_right.mpr (incidenceSet_subset G v)]
  rwa [hset, finsum_inter_incidenceSet_eq_sum_filter c Set.sdiff_subset hin_fin v,
    finsum_inter_incidenceSet_eq_sum_filter c (edgeSet_mono between_le) hcut_fin v] at hv

private theorem mem_biUnion_toFinset_of_subset [DecidableEq V] [Zero M] {c : Sym2 V → M}
    {A B : Set (Sym2 V)} (hAB : A ⊆ B) (hB : (B ∩ Function.support c).Finite)
    (hA : (A ∩ Function.support c).Finite) :
    ∀ e ∈ hA.toFinset, ∀ v ∈ e, v ∈ hB.toFinset.biUnion Sym2.toFinset := fun e he _ hv ↦
  Finset.mem_biUnion.mpr ⟨e, hB.mem_toFinset.mpr
    ⟨hAB (hA.mem_toFinset.mp he).left, (hA.mem_toFinset.mp he).right⟩, Sym2.mem_toFinset.mpr hv⟩

/-- In a locally optimal cut of a graph with finitely many nonzero-weight edges, the total weight
of the uncut edges is at most the weight of the cut. -/
theorem IsLocalMaxCut.sum_sdiff_le_cutWeight [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet \ (G.between S Sᶜ).edgeSet, c e ≤ G.cutWeight c S := by
  classical
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  have hcut_fin := hc.subset (Set.inter_subset_inter_left _ hsub)
  have hin_fin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ hc.toFinset.biUnion Sym2.toFinset) ↦
    hS.sum_filter_sdiff_le hin_fin hcut_fin v
  rw [sum_incidence_eq_two_nsmul c
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (hin_fin.mem_toFinset.mp he).left.left)
        (mem_biUnion_toFinset_of_subset Set.sdiff_subset hc hin_fin),
      sum_incidence_eq_two_nsmul c
        (fun e he ↦ G.not_isDiag_of_mem_edgeSet (hsub (hcut_fin.mem_toFinset.mp he).left))
        (mem_biUnion_toFinset_of_subset hsub hc hcut_fin)] at hsum
  rw [finsum_mem_eq_sum c hin_fin, cutWeight_def, totalWeight_def, finsum_mem_eq_sum c hcut_fin]
  exact le_of_nsmul_le_nsmul_right two_ne_zero hsum

/-- Additive-monoid form of the local max-cut bound: `∑ᶠ e ∈ G.edgeSet, c e ≤ 2 • G.cutWeight c S`
under finite support of `c` on `G.edgeSet`. -/
theorem IsLocalMaxCut.sum_le_two_nsmul_cutWeight [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 • G.cutWeight c S := by
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  rw [← finsum_mem_add_sdiff' hsub hc, ← totalWeight_def, ← cutWeight_def, two_nsmul]
  exact add_le_add le_rfl (hS.sum_sdiff_le_cutWeight hc)

/-- Finite-support form of the local max-cut bound over an ordered non-associative semiring `R`:
`∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S`. The weights may have either sign. -/
theorem IsLocalMaxCut.sum_le_two_mul_cutWeight_of_finite [NonAssocSemiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {G : SimpleGraph V} {c : Sym2 V → R}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S := by
  rw [two_mul, ← two_nsmul]
  exact hS.sum_le_two_nsmul_cutWeight hc

/-- If moving any single vertex to the other side does not increase the weight of the cut of `S`
in a graph with finitely many edges, the cut has at least half the total weight of the edges. The
weights may have either sign. -/
theorem sum_le_two_mul_cutWeight [NonAssocSemiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) [Finite G.edgeSet] (c : Sym2 V → R)
    {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S :=
  hS.sum_le_two_mul_cutWeight_of_finite ((Set.toFinite _).inter_of_left _)

/-- `Finset`-sum form of `SimpleGraph.sum_le_two_mul_cutWeight`. -/
theorem sum_edgeFinset_le_two_mul_cutWeight [NonAssocSemiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) [Fintype G.edgeSet] (c : Sym2 V → R)
    {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ e ∈ G.edgeFinset, c e ≤ 2 * G.cutWeight c S := by
  rw [← totalWeight_eq_sum_edgeFinset, totalWeight_def]
  exact hS.sum_le_two_mul_cutWeight_of_finite ((Set.toFinite _).inter_of_left _)

private theorem cutWeight_split_other [AddCommMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (S T : Set V) [DecidablePred (· ∈ (G.between T Tᶜ).edgeSet)]
    (hin_fin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite)
    (hcut_fin : ((G.between S Sᶜ).edgeSet ∩ Function.support c).Finite) :
    G.cutWeight c T =
      (∑ e ∈ hin_fin.toFinset, if e ∈ (G.between T Tᶜ).edgeSet then c e else 0) +
        ∑ e ∈ hcut_fin.toFinset, if e ∈ (G.between T Tᶜ).edgeSet then c e else 0 := by
  have hc : (G.edgeSet ∩ Function.support c).Finite :=
    (hcut_fin.union hin_fin).subset fun e ⟨he, hs⟩ ↦
      (Classical.em (e ∈ (G.between S Sᶜ).edgeSet)).imp (⟨·, hs⟩) (⟨⟨he, ·⟩, hs⟩)
  have hT_sub : (G.between T Tᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  have hT_fin : ((G.between T Tᶜ).edgeSet ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ hT_sub)
  rw [cutWeight_def, totalWeight_def, ← finsum_mem_inter_add_sdiff' (G.between S Sᶜ).edgeSet hT_fin,
    add_comm, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1 <;> refine finsum_mem_eq_sum_of_inter_support_eq c (Set.ext fun e ↦ ?_)
  · simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨heT, heS⟩, hs⟩ ↦ ⟨⟨⟨⟨hT_sub heT, heS⟩, hs⟩, heT⟩, hs⟩,
      fun ⟨⟨⟨⟨_, heS⟩, hs⟩, heT⟩, _⟩ ↦ ⟨⟨heT, heS⟩, hs⟩⟩
  · simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨⟨heT, heS⟩, hs⟩ ↦ ⟨⟨⟨heS, hs⟩, heT⟩, hs⟩,
      fun ⟨⟨⟨heS, hs⟩, heT⟩, _⟩ ↦ ⟨⟨heT, heS⟩, hs⟩⟩

/-- Additive-monoid form of the factor-`2` approximation guarantee: for nonnegative edge weights on
a graph with finitely many nonzero-weight edges, every cut weighs at most `2 •` any locally optimal
cut. No linearity of the order is required. -/
theorem IsLocalMaxCut.cutWeight_le_two_nsmul [AddCommMonoid M] [Preorder M]
    [IsOrderedCancelAddMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (hpos : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S : Set V}
    (hS : G.IsLocalMaxCut c S) (T : Set V) :
    G.cutWeight c T ≤ 2 • G.cutWeight c S := by
  classical
  set H := (G.between T Tᶜ).edgeSet
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  have hcut_fin := hc.subset (Set.inter_subset_inter_left _ hsub)
  have hin_fin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  set U : Finset V := hc.toFinset.biUnion Sym2.toFinset
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ U.filter (· ∈ T)) ↦
    hS.sum_filter_sdiff_le hin_fin hcut_fin v
  rw [sum_incidence_subset_eq, sum_incidence_subset_eq] at hsum
  have hL : ∑ e ∈ hin_fin.toFinset, (if e ∈ H then c e else 0) ≤
      ∑ e ∈ hin_fin.toFinset, #{v ∈ U.filter (· ∈ T) | v ∈ e} • c e :=
    Finset.sum_le_sum fun e he ↦ by
      split_ifs with heH
      · rw [card_filter_mem_pair_between heH
          (mem_biUnion_toFinset_of_subset Set.sdiff_subset hc hin_fin e he), one_nsmul]
      · exact nsmul_nonneg (hpos e (hin_fin.mem_toFinset.mp he).left.left) _
  have hR : ∑ e ∈ hcut_fin.toFinset, #{v ∈ U.filter (· ∈ T) | v ∈ e} • c e ≤
      ∑ e ∈ hcut_fin.toFinset, if e ∈ H then c e else 2 • c e :=
    Finset.sum_le_sum fun e he ↦ by
      have heG := hsub (hcut_fin.mem_toFinset.mp he).left
      have heU := mem_biUnion_toFinset_of_subset hsub hc hcut_fin e he
      split_ifs with heH
      · rw [card_filter_mem_pair_between heH heU, one_nsmul]
      · refine nsmul_le_nsmul_left (hpos e heG) ?_
        calc #{v ∈ U.filter (· ∈ T) | v ∈ e} ≤ #{v ∈ U | v ∈ e} :=
              Finset.card_le_card fun v hv ↦ by simp_all
          _ = 2 := card_filter_mem_pair_eq_two (G.not_isDiag_of_mem_edgeSet heG) heU
  have hchain := add_le_add ((hL.trans hsum).trans hR)
    (le_refl (∑ e ∈ hcut_fin.toFinset, if e ∈ H then c e else 0))
  have hS_eq : (∑ e ∈ hcut_fin.toFinset, if e ∈ H then c e else 2 • c e) +
      (∑ e ∈ hcut_fin.toFinset, if e ∈ H then c e else 0) = 2 • G.cutWeight c S := by
    rw [← Finset.sum_add_distrib, cutWeight_def, totalWeight_def, finsum_mem_eq_sum c hcut_fin,
      two_nsmul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [two_nsmul]
  rwa [← cutWeight_split_other S T hin_fin hcut_fin, hS_eq] at hchain

/-- Factor-`2` approximation guarantee for local max-cut: for nonnegative edge weights on a graph
with finitely many nonzero-weight edges, every cut weighs at most twice any locally optimal cut.
No linearity of the order is required. -/
theorem IsLocalMaxCut.cutWeight_le_two_mul [NonAssocSemiring R] [Preorder R]
    [IsOrderedCancelAddMonoid R] {G : SimpleGraph V} {c : Sym2 V → R}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (hpos : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S : Set V}
    (hS : G.IsLocalMaxCut c S) (T : Set V) :
    G.cutWeight c T ≤ 2 * G.cutWeight c S := by
  rw [two_mul, ← two_nsmul]
  exact hS.cutWeight_le_two_nsmul hc hpos T

/-- Unit-weight corollary (`Set.ncard`): a locally optimal cut contains at least half of the edges
of `G`. When `G.edgeSet` is infinite, `G.edgeSet.ncard = 0` so the inequality holds trivially. -/
theorem ncard_edgeSet_le_two_mul_ncard_between {G : SimpleGraph V} {S : Set V}
    (hS : G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S) :
    G.edgeSet.ncard ≤ 2 * (G.between S Sᶜ).edgeSet.ncard := by
  rcases G.edgeSet.finite_or_infinite with hG | hG
  · rw [← finsum_one, ← cutWeight_one_eq_ncard]
    exact hS.sum_le_two_mul_cutWeight_of_finite (hG.inter_of_left _)
  · simp [hG.ncard]

/-- Unit-weight corollary (`edgeFinset`): when `G` and its cut graph have finitely many edges, a
locally optimal cut contains at least half of the edges. -/
theorem card_edgeFinset_le_two_mul_card_between (G : SimpleGraph V) [Fintype G.edgeSet]
    {S : Set V} [Fintype (G.between S Sᶜ).edgeSet]
    (hS : G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S) :
    #G.edgeFinset ≤ 2 * #(G.between S Sᶜ).edgeFinset := by
  have h := G.sum_edgeFinset_le_two_mul_cutWeight (fun _ ↦ (1 : ℕ)) hS
  rwa [Finset.sum_const, smul_eq_mul, mul_one, cutWeight_one_eq_card_edgeFinset] at h

end HalfBound

/-! ### Existence of globally and locally optimal cuts -/

section Existence

/-- A cut's weight depends only on its intersection with a set containing both endpoints of every
nonzero-weight edge. -/
private theorem cutWeight_inter_eq [AddCommMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    {U : Set V} (hU : ∀ e ∈ G.edgeSet, c e ≠ 0 → ∀ v ∈ e, v ∈ U) (S : Set V) :
    G.cutWeight c (S ∩ U) = G.cutWeight c S := by
  rw [cutWeight_def, cutWeight_def, totalWeight_def, totalWeight_def]
  refine finsum_mem_inter_support_eq' c _ _ fun e hne ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_inter_iff]
    refine and_congr_right fun hadj ↦ ?_
    have hne' : c s(x, y) ≠ 0 := hne
    have hx : x ∈ U := hU s(x, y) hadj hne' x (Sym2.mem_mk_left x y)
    have hy : y ∈ U := hU s(x, y) hadj hne' y (Sym2.mem_mk_right x y)
    tauto

/-- Every graph with finitely many nonzero-weight edges admits a finite globally maximum cut. -/
theorem exists_finset_forall_cutWeight_le [AddCommMonoid M] [LinearOrder M] (G : SimpleGraph V)
    (c : Sym2 V → M) (hc : (G.edgeSet ∩ Function.support c).Finite) :
    ∃ S : Finset V, ∀ T : Set V, G.cutWeight c T ≤ G.cutWeight c (S : Set V) := by
  classical
  set U : Finset V := hc.toFinset.biUnion Sym2.toFinset
  have hU : ∀ e ∈ G.edgeSet, c e ≠ 0 → ∀ v ∈ e, v ∈ (U : Set V) := fun e he hne v hv ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨e, hc.mem_toFinset.mpr ⟨he, hne⟩, Sym2.mem_toFinset.mpr hv⟩)
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image U.powerset (fun A : Finset V ↦ G.cutWeight c A)
    (Finset.powerset_nonempty U)
  refine ⟨S, fun T ↦ ?_⟩
  have hTU : (T ∩ (U : Set V)).Finite := (U.finite_toSet).subset Set.inter_subset_right
  have hmem : hTU.toFinset ∈ U.powerset := by
    rw [Finset.mem_powerset]
    intro v hv
    exact (hTU.mem_toFinset.mp hv).right
  have hle := hSmax hTU.toFinset hmem
  rwa [Set.Finite.coe_toFinset, cutWeight_inter_eq hU T] at hle

/-- Every graph with finitely many nonzero-weight edges admits a finite locally optimal cut. -/
theorem exists_finset_isLocalMaxCut [AddCommMonoid M] [LinearOrder M] (G : SimpleGraph V)
    (c : Sym2 V → M) (hc : (G.edgeSet ∩ Function.support c).Finite) :
    ∃ S : Finset V, G.IsLocalMaxCut c (S : Set V) := by
  obtain ⟨S, hS⟩ := G.exists_finset_forall_cutWeight_le c hc
  exact ⟨S, isLocalMaxCut_of_forall_cutWeight_le hS⟩

/-- Every graph admits a cut capturing at least half the total edge weight. When `c` has infinite
support on `G.edgeSet`, the `finsum` vanishes and `S = ∅` suffices. -/
theorem exists_sum_le_two_mul_cutWeight [NonAssocSemiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) (c : Sym2 V → R) :
    ∃ S : Set V, ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S := by
  rcases (G.edgeSet ∩ Function.support c).finite_or_infinite with hc | hinf
  · obtain ⟨S, hS⟩ := G.exists_finset_isLocalMaxCut c hc
    exact ⟨S, hS.sum_le_two_mul_cutWeight_of_finite hc⟩
  · exact ⟨∅, by simp [finsum_mem_eq_zero_of_infinite hinf]⟩

/-- Every graph has a bipartite spanning subgraph containing at least half of its edges (in
`Set.ncard`). When `G.edgeSet` is infinite, `G.edgeSet.ncard = 0` so `⊥` suffices. -/
theorem exists_isBipartite_edgeSet_ncard (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  rcases G.edgeSet.finite_or_infinite with hG | hG
  · obtain ⟨S, hS⟩ := G.exists_finset_isLocalMaxCut (fun _ ↦ (1 : ℕ)) (hG.inter_of_left _)
    exact ⟨G.between S Sᶜ, between_le, between_isBipartite disjoint_compl_right,
      ncard_edgeSet_le_two_mul_ncard_between hS⟩
  · exact ⟨G.between ∅ (∅ : Set V)ᶜ, between_le, between_isBipartite disjoint_compl_right,
      by simp [hG.ncard]⟩

end Existence

/-! ### Tightness family and worked examples -/

section Examples

private def halfCut (m : ℕ) : Set (Fin (2 * m) ⊕ Fin (2 * m)) :=
  {v | match v with | Sum.inl i => i.val < m | Sum.inr j => j.val < m}

private theorem ncard_lt_and_ge_half (m : ℕ) :
    ({k : Fin (2 * m) | k.val < m}).ncard = m ∧ ({k : Fin (2 * m) | m ≤ k.val}).ncard = m := by
  have hlt : ({k : Fin (2 * m) | k.val < m}).ncard = m := by
    have h1 : ({k : Fin (2 * m) | k.val < m} : Set (Fin (2 * m))) =
        ↑(Finset.univ.filter fun k : Fin (2 * m) ↦ k.val < m) := by ext; simp
    rw [h1, Set.ncard_coe_finset, Fin.card_filter_val_lt]
    omega
  have hcompl : ({k : Fin (2 * m) | m ≤ k.val} : Set (Fin (2 * m))) =
      ({k : Fin (2 * m) | k.val < m})ᶜ := by ext k; simp
  have htot := Set.ncard_add_ncard_compl ({k : Fin (2 * m) | k.val < m} : Set (Fin (2 * m)))
  rw [hlt, ← hcompl, Nat.card_fin] at htot
  exact ⟨hlt, by omega⟩

private theorem ncard_neighborSet_completeBipartiteGraph_half (m : ℕ)
    (v : Fin (2 * m) ⊕ Fin (2 * m)) :
    let G := completeBipartiteGraph (Fin (2 * m)) (Fin (2 * m))
    ((G.between (halfCut m) (halfCut m)ᶜ).neighborSet v).ncard = m := by
  intro G
  obtain ⟨hlt, hge⟩ := ncard_lt_and_ge_half m
  cases v with
  | inl i =>
    by_cases hi : i.val < m <;>
      rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inl i) =
            Sum.inr '' (if i.val < m then {k : Fin (2 * m) | m ≤ k.val}
              else {k : Fin (2 * m) | k.val < m}) by
            ext (_ | _) <;> simp [G, halfCut, between_adj, hi],
          Set.ncard_image_of_injective _ Sum.inr_injective] <;> simp [hi, hlt, hge]
  | inr j =>
    by_cases hj : j.val < m <;>
      rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inr j) =
            Sum.inl '' (if j.val < m then {k : Fin (2 * m) | m ≤ k.val}
              else {k : Fin (2 * m) | k.val < m}) by
            ext (_ | _) <;> simp [G, halfCut, between_adj, hj],
          Set.ncard_image_of_injective _ Sum.inl_injective] <;> simp [hj, hlt, hge]

/-- Tightness family on `K_{2m, 2m}`: choosing `m` vertices from each side yields a locally
optimal cut containing exactly half of the `4 * m ^ 2` edges. -/
theorem isLocalMaxCut_completeBipartiteGraph_half (m : ℕ) :
    let G := completeBipartiteGraph (Fin (2 * m)) (Fin (2 * m))
    let S : Set (Fin (2 * m) ⊕ Fin (2 * m)) :=
      {v | match v with | Sum.inl i => i.val < m | Sum.inr j => j.val < m}
    G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S ∧
      2 * (G.between S Sᶜ).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  intro G S
  have hS : S = halfCut m := rfl
  have hdegG (v) : G.degree v = 2 * m := by cases v <;> simp [G]
  have hdegB (v) : (G.between S Sᶜ).degree v = m := by
    rw [← ncard_neighborSet, hS]
    exact ncard_neighborSet_completeBipartiteGraph_half m v
  refine ⟨(G.isLocalMaxCut_one_iff_forall_degree S).mpr fun v ↦ by rw [hdegG, hdegB], ?_⟩
  rw [← coe_edgeFinset, ← coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hG2 := G.sum_degrees_eq_twice_card_edges
  have hB2 := (G.between S Sᶜ).sum_degrees_eq_twice_card_edges
  simp only [hdegG, hdegB, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, smul_eq_mul] at hG2 hB2
  linarith

/-- Worked tightness example on `C₄`: `S = {0, 1}` is locally optimal with cut weight `2` (half
of the `4` edges), while `T = {0, 2}` cuts all `4` edges, attaining both the bound and the
factor-`2` comparison against a maximum cut. -/
example :
    let G := cycleGraph 4
    let S : Set (Fin 4) := {0, 1}
    let T : Set (Fin 4) := {0, 2}
    G.IsLocalMaxCut (fun _ ↦ (1 : ℝ)) S ∧ G.cutWeight (fun _ ↦ (1 : ℝ)) S = 2 ∧
      (∑ᶠ e ∈ G.edgeSet, (1 : ℝ)) = 4 ∧ G.cutWeight (fun _ ↦ (1 : ℝ)) T = 4 := by
  intro G S T
  have hcw (A : Set (Fin 4)) [DecidablePred (· ∈ A)] :
      G.cutWeight (fun _ ↦ (1 : ℝ)) A = (#(G.between A Aᶜ).edgeFinset : ℝ) := by
    rw [cutWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_one]
  let _ (v : Fin 4) : DecidablePred (· ∈ S ∆ {v}) :=
    fun x ↦ decidable_of_iff ((x ∈ S ∧ x ≠ v) ∨ (x = v ∧ x ∉ S)) (by simp [Set.mem_symmDiff])
  refine ⟨fun v ↦ ?_, by rw [hcw]; exact_mod_cast (by decide : #(G.between S Sᶜ).edgeFinset = 2),
    ?_, by rw [hcw]; exact_mod_cast (by decide : #(G.between T Tᶜ).edgeFinset = 4)⟩
  · rw [hcw, hcw]
    exact_mod_cast (by decide :
      ∀ v : Fin 4, #(G.between (S ∆ {v}) (S ∆ {v})ᶜ).edgeFinset ≤ #(G.between S Sᶜ).edgeFinset) v
  · rw [← totalWeight_def, totalWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (by decide : #G.edgeFinset = 4)

/-- Worked and sharpness example on `K₃`: `S = ∅` is not locally optimal and violates the half
bound (`3 > 2 * 0`), demonstrating necessity of `IsLocalMaxCut`; a singleton `{0}` is locally
optimal with cut weight `2`. -/
example :
    let G : SimpleGraph (Fin 3) := ⊤
    ¬ G.IsLocalMaxCut (fun _ ↦ (1 : ℝ)) ∅ ∧
      ¬ (∑ᶠ e ∈ G.edgeSet, (1 : ℝ) ≤ 2 * G.cutWeight (fun _ ↦ (1 : ℝ)) ∅) ∧
      G.IsLocalMaxCut (fun _ ↦ (1 : ℝ)) {0} ∧ G.cutWeight (fun _ ↦ (1 : ℝ)) {0} = 2 := by
  intro G
  have hcw (A : Set (Fin 3)) [DecidablePred (· ∈ A)] :
      G.cutWeight (fun _ ↦ (1 : ℝ)) A = (#(G.between A Aᶜ).edgeFinset : ℝ) := by
    rw [cutWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h0 : G.cutWeight (fun _ ↦ (1 : ℝ)) {0} = 2 := by
    rw [hcw]
    exact_mod_cast (by decide :
      #(G.between ({0} : Set (Fin 3)) ({0} : Set (Fin 3))ᶜ).edgeFinset = 2)
  let _ (v : Fin 3) : DecidablePred (· ∈ ({0} : Set (Fin 3)) ∆ {v}) := fun x ↦
    decidable_of_iff ((x = 0 ∧ x ≠ v) ∨ (x = v ∧ x ≠ 0)) (by simp [Set.mem_symmDiff])
  refine ⟨fun h ↦ ?_, ?_, fun v ↦ ?_, h0⟩
  · have hv := h 0
    rw [← Set.bot_eq_empty, bot_symmDiff, Set.bot_eq_empty, cutWeight_empty, h0] at hv
    norm_num at hv
  · rw [← totalWeight_def, totalWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_one,
      cutWeight_empty, mul_zero]
    have hcard : #G.edgeFinset = 3 := by decide
    rw [hcard]; norm_num
  · rw [hcw, hcw]
    exact_mod_cast (by decide :
      ∀ v : Fin 3, #(G.between (({0} : Set (Fin 3)) ∆ {v}) (({0} : Set (Fin 3)) ∆ {v})ᶜ).edgeFinset
        ≤ #(G.between ({0} : Set (Fin 3)) ({0} : Set (Fin 3))ᶜ).edgeFinset) v

/-- Signed-weight example on `K₂` with weight `-1`: `S = ∅` is locally optimal with cut weight
`0`, and `-1 ≤ 2 * 0`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : Sym2 (Fin 2) → ℝ := fun _ ↦ -1
    G.IsLocalMaxCut c ∅ ∧ G.cutWeight c ∅ = 0 ∧ (∑ᶠ e ∈ G.edgeSet, c e) = -1 := by
  intro G c
  have hcw (A : Set (Fin 2)) [DecidablePred (· ∈ A)] :
      G.cutWeight c A = -(#(G.between A Aᶜ).edgeFinset : ℝ) := by
    rw [cutWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  refine ⟨fun v ↦ ?_, G.cutWeight_empty c, ?_⟩
  · rw [← Set.bot_eq_empty, bot_symmDiff, Set.bot_eq_empty, cutWeight_empty, hcw]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · rw [← totalWeight_def, totalWeight_eq_sum_edgeFinset, Finset.sum_const, nsmul_eq_mul]
    have hcard : #G.edgeFinset = 1 := by decide
    rw [hcard]; norm_num

/-- Sharpness of nonnegativity in `SimpleGraph.IsLocalMaxCut.cutWeight_le_two_mul`: on `C₄` with
weights `-1` on `s(0, 1), s(2, 3)` and `+1` on `s(1, 2), s(3, 0)`, `S = ∅` is locally optimal
with cut weight `0`, while `T = {0, 1}` has cut weight `2 > 2 * 0`. -/
example :
    let G := cycleGraph 4
    let c : Sym2 (Fin 4) → ℤ := fun e ↦ if e = s(0, 1) ∨ e = s(2, 3) then -1 else 1
    let T : Set (Fin 4) := {0, 1}
    G.IsLocalMaxCut c ∅ ∧ G.cutWeight c ∅ = 0 ∧ G.cutWeight c T = 2 := by
  intro G c T
  refine ⟨fun v ↦ ?_, G.cutWeight_empty c, by rw [cutWeight_eq_sum_edgeFinset]; decide⟩
  rw [← Set.bot_eq_empty, bot_symmDiff, Set.bot_eq_empty, cutWeight_empty,
    cutWeight_eq_sum_edgeFinset]
  revert v; decide

/-- Infinite graph used to verify sharpness of the finite-support hypothesis: edges `s(0, 1)`,
`s(0, 2)`, `s(1, 3)` together with the infinite matching `s(2 * k + 4, 2 * k + 5)`. -/
private def infCounterGraph : SimpleGraph ℕ where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 3) ∨
      (4 ≤ min u v ∧ min u v % 2 = 0 ∧ max u v = min u v + 1)
  symm := ⟨fun _ _ h ↦ by simpa only [Sym2.eq_swap, min_comm, max_comm] using h⟩
  loopless := ⟨fun _ h ↦ by simp only [Sym2.eq_iff, min_self, max_self] at h; omega⟩

private theorem infCounterGraph_cut_base :
    (infCounterGraph.between {0, 2} ({0, 2} : Set ℕ)ᶜ).edgeSet = {s(0, 1)} := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sym2.eq_iff, infCounterGraph]
    exact ⟨fun ⟨h, hc⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

private theorem symmDiff_singleton_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    ({a} : Set α) ∆ {b} = {a, b} :=
  (Set.disjoint_singleton.mpr h).symmDiff_eq_sup

private theorem symmDiff_singleton_pair {α : Type*} {a b : α} (h : a ≠ b) :
    ({a} : Set α) ∆ {a, b} = {b} := by
  rw [← symmDiff_singleton_of_ne h, symmDiff_symmDiff_cancel_left]

private theorem infCounterGraph_incidence_ge {v : ℕ} (hv : 4 ≤ v) :
    infCounterGraph.incidenceSet v = {s(v, if v % 2 = 0 then v + 1 else v - 1)} := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mk'_mem_incidenceSet_iff, Set.mem_singleton_iff, Sym2.eq_iff, infCounterGraph]
    split_ifs with hev <;>
      exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), by simp⟩⟩

private theorem infCounterGraph_incidence_lt {v : ℕ} (hv : v < 4) :
    infCounterGraph.incidenceSet v =
      if v = 0 then {s(0, 1), s(0, 2)}
      else if v = 1 then {s(0, 1), s(1, 3)}
      else if v = 2 then {s(0, 2)}
      else {s(1, 3)} := by
  ext e; induction e using Sym2.ind with | _ x y =>
    simp only [mk'_mem_incidenceSet_iff, infCounterGraph]
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;>
      simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] <;>
      exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by aesop⟩

/-- Sharpness of the finite-support hypothesis `(G.edgeSet ∩ Function.support c).Finite`: on
`infCounterGraph` with negative integer weights, `S = {0, 2}` is locally optimal with cut weight
`-1`, yet `∑ᶠ e ∈ G.edgeSet, c e = 0 > -2 = 2 * G.cutWeight c S`. -/
example :
    let G := infCounterGraph
    let c : Sym2 ℕ → ℤ := fun e ↦ if e = s(0, 2) ∨ e = s(1, 3) then -2 else -1
    let S : Set ℕ := {0, 2}
    G.IsLocalMaxCut c S ∧ G.cutWeight c S = -1 ∧ (∑ᶠ e ∈ G.edgeSet, c e) = 0 := by
  intro G c S
  have hS_wt : G.cutWeight c S = -1 := by
    rw [cutWeight_def, totalWeight_def, infCounterGraph_cut_base, finsum_mem_singleton]; decide
  have hloc : G.IsLocalMaxCut c S := by
    intro v
    rw [hS_wt, cutWeight_def, totalWeight_def, edgeSet_between_symmDiff_singleton,
      infCounterGraph_cut_base]
    rcases lt_or_ge v 4 with hv | hv
    · rw [infCounterGraph_incidence_lt hv]
      have hne1 : s(0, 1) ≠ s(0, 2) := by decide
      have hne2 : s(0, 1) ≠ s(1, 3) := by decide
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
      · simp only [↓reduceIte, symmDiff_singleton_pair hne1, finsum_mem_singleton]; decide
      · simp only [Nat.one_ne_zero, ↓reduceIte, symmDiff_singleton_pair hne2,
          finsum_mem_singleton]; decide
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
          symmDiff_singleton_of_ne hne1, finsum_mem_pair hne1]; decide
      · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte,
          symmDiff_singleton_of_ne hne2, finsum_mem_pair hne2]; decide
    · rw [infCounterGraph_incidence_ge hv]
      set w := if v % 2 = 0 then v + 1 else v - 1
      have hw : 4 ≤ w := by dsimp [w]; split_ifs <;> omega
      have hne : s(0, 1) ≠ s(v, w) := by simp only [ne_eq, Sym2.eq_iff]; omega
      have h1' : s(v, w) ≠ s(0, 2) ∧ s(v, w) ≠ s(1, 3) := by simp only [ne_eq, Sym2.eq_iff]; omega
      rw [symmDiff_singleton_of_ne hne, finsum_mem_pair hne]; simp [c, h1'.left, h1'.right]
  have hinf : (G.edgeSet ∩ Function.support c).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ s(2 * k + 4, 2 * k + 5))
      (fun a b hab ↦ by simp only [Sym2.eq_iff] at hab; omega) fun k ↦
      ⟨Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
    simp only [Function.mem_support, ne_eq, c]; split_ifs <;> norm_num
  exact ⟨hloc, hS_wt, finsum_mem_eq_zero_of_infinite hinf⟩

end Examples

end SimpleGraph
