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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Locally optimal cuts of simple graphs

For a simple graph `G` on `V`, edge weights `c : Sym2 V → M`, and a vertex set `S : Set V`, the
*cut weight* `G.cutWeight c S` is the sum of `c` over the edges of `G` with exactly one endpoint
in `S`, i.e., over the edge set of `G.between S Sᶜ`. A cut `S` is *locally optimal*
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

For unit weights, a cut is locally optimal if and only if at least half of the edges incident to
every vertex cross the cut (`SimpleGraph.isLocalMaxCut_one_iff_forall_degree`), and therefore
contains at least half of the edges of `G` (`SimpleGraph.ncard_edgeSet_le_two_mul_ncard_between`,
`SimpleGraph.card_edgeFinset_le_two_mul_card_between`). Maximizing `cutWeight` over subsets of the
endpoints of nonzero-weight edges yields a globally optimal—and hence locally optimal—cut
(`SimpleGraph.exists_finset_forall_cutWeight_le`, `SimpleGraph.exists_isLocalMaxCut`), implying
that every graph with finitely many edges admits a bipartite spanning subgraph with at least half
the edges (`SimpleGraph.exists_isBipartite_edgeSet_ncard`).

## Main definitions

* `SimpleGraph.cutWeight G c S`: the sum of `c` over the edges of `G` crossing the cut `(S, Sᶜ)`.
* `SimpleGraph.IsLocalMaxCut G c S`: toggling any single vertex `v` (`S ∆ {v}`) does not increase
  `G.cutWeight c`.

## Main statements

* `SimpleGraph.edgeSet_between_symmDiff_singleton`: toggling `v` toggles the cut membership of
  exactly the edges incident to `v`.
* `SimpleGraph.isLocalMaxCut_iff_forall_incidenceSet`: local optimality holds if and only if at
  every vertex `v`, the uncut incident edges weigh at most as much as the cut incident edges.
* `SimpleGraph.IsLocalMaxCut.sum_sdiff_le_cutWeight`: in a locally optimal cut, the uncut edges
  weigh at most as much as the cut edges.
* `SimpleGraph.sum_le_two_mul_cutWeight`: for a finite graph with arbitrary signed weights and a
  locally optimal cut `S`, `∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S`.
* `SimpleGraph.IsLocalMaxCut.cutWeight_le_two_mul`: for nonnegative weights, every cut weighs at
  most twice any locally optimal cut.
* `SimpleGraph.exists_finset_forall_cutWeight_le`, `SimpleGraph.exists_isLocalMaxCut`,
  `SimpleGraph.exists_sum_le_two_mul_cutWeight`: existence of globally and locally optimal cuts.
* `SimpleGraph.exists_isBipartite_edgeSet_ncard`: every graph with finitely many edges has a
  bipartite spanning subgraph with at least half the edges.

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
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨x, hx, y, hy, rfl⟩
      · exact ⟨y, hy, x, hx, Sym2.eq_swap⟩
    · rintro ⟨u, hu, v, hv, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hv, hu⟩

/-- Moving a single vertex `v` across the cut `S` toggles the cut membership of precisely the
edges of `G` incident to `v`. -/
theorem edgeSet_between_symmDiff_singleton (G : SimpleGraph V) (S : Set V) (v : V) :
    (G.between (S ∆ {v}) (S ∆ {v})ᶜ).edgeSet = (G.between S Sᶜ).edgeSet ∆ G.incidenceSet v := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_symmDiff,
      Set.mem_singleton_iff, mk'_mem_incidenceSet_iff]
    by_cases hadj : G.Adj x y
    · have hne : x ≠ y := G.ne_of_adj hadj
      by_cases hx : x = v
      · subst hx
        have hvy : y ≠ x := hne.symm
        simp only [hadj, hvy, true_and, not_true_eq_false, not_false_eq_true, and_true, and_false,
          false_or, true_or]; tauto
      · by_cases hy : y = v
        · subst hy
          simp only [hadj, hx, true_and, not_true_eq_false, not_false_eq_true, and_true,
            and_false, false_or, or_true]; tauto
        · simp only [hadj, hx, hy, Ne.symm hx, Ne.symm hy, true_and, not_false_eq_true, and_true,
            false_or]
          tauto
    · simp [hadj]

variable [AddCommMonoid M]

/-- The weight of the cut of `S` in `G` with respect to edge weights `c : Sym2 V → M`: the sum of
`c` over the edges of `G` with exactly one endpoint in `S`. -/
noncomputable def cutWeight (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) : M :=
  ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet, c e

theorem cutWeight_def (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c S = ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet, c e :=
  (rfl)

/-- Explicit endpoint characterization of `cutWeight`. -/
theorem cutWeight_eq_finsum (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c S = ∑ᶠ e ∈ {e ∈ G.edgeSet | ∃ u ∈ S, ∃ v ∉ S, e = s(u, v)}, c e := by
  rw [cutWeight_def, edgeSet_between_compl]

@[simp]
theorem cutWeight_empty (G : SimpleGraph V) (c : Sym2 V → M) : G.cutWeight c ∅ = 0 := by
  have h : (G.between ∅ (∅ : Set V)ᶜ).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind; simp [between_adj]
  rw [cutWeight_def, h, finsum_mem_empty]

@[simp]
theorem cutWeight_compl (G : SimpleGraph V) (c : Sym2 V → M) (S : Set V) :
    G.cutWeight c Sᶜ = G.cutWeight c S := by
  rw [cutWeight_def, cutWeight_def, compl_compl, between_comm]

@[simp]
theorem cutWeight_univ (G : SimpleGraph V) (c : Sym2 V → M) : G.cutWeight c Set.univ = 0 := by
  rw [← Set.compl_empty, cutWeight_compl, cutWeight_empty]

@[simp]
theorem cutWeight_bot (c : Sym2 V → M) (S : Set V) : (⊥ : SimpleGraph V).cutWeight c S = 0 := by
  have h : ((⊥ : SimpleGraph V).between S Sᶜ).edgeSet = ∅ := by
    ext e; induction e using Sym2.ind; simp [between_adj]
  rw [cutWeight_def, h, finsum_mem_empty]

/-- On a finite graph with decidable cut membership, `cutWeight` is a `Finset` sum over the cut
edges. -/
theorem cutWeight_eq_sum_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → M) (S : Set V) [DecidablePred (· ∈ S)] :
    G.cutWeight c S = ∑ e ∈ (G.between S Sᶜ).edgeFinset, c e := by
  rw [cutWeight_def, ← coe_edgeFinset, finsum_mem_coe_finset]

/-- Unit-weight `cutWeight` in `ℕ` equals the cardinality `Set.ncard` of the cut edge set. -/
theorem cutWeight_one_eq_ncard (G : SimpleGraph V) (S : Set V) :
    G.cutWeight (fun _ ↦ (1 : ℕ)) S = (G.between S Sᶜ).edgeSet.ncard := by
  rw [cutWeight_def]
  rcases (G.between S Sᶜ).edgeSet.finite_or_infinite with hfin | hinf
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const, smul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ hfin]
  · rw [finsum_mem_eq_zero_of_infinite, hinf.ncard]
    simpa [Function.support_const one_ne_zero] using hinf

/-- On a finite graph with decidable cut membership, unit-weight `cutWeight` in `ℕ` counts the
cut edges. -/
theorem cutWeight_one_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] :
    G.cutWeight (fun _ ↦ (1 : ℕ)) S = #(G.between S Sᶜ).edgeFinset := by
  rw [cutWeight_eq_sum_edgeFinset, Finset.sum_const, smul_eq_mul, mul_one]

/-- Pulling a cut and edge weights back along a graph isomorphism preserves `cutWeight`. -/
theorem Iso.cutWeight_preimage {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (c : Sym2 W → M) (T : Set W) :
    G.cutWeight (c ∘ Sym2.map f) (f ⁻¹' T) = H.cutWeight c T := by
  rw [cutWeight_def, cutWeight_def]
  refine finsum_mem_eq_of_bijOn (Sym2.map f) ?_ (fun _ _ ↦ rfl)
  refine ⟨?_, (Sym2.map.injective f.injective).injOn, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_preimage] at he
      simpa only [Sym2.map_mk, mem_edgeSet, between_adj, Set.mem_compl_iff,
        f.map_adj_iff] using he
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨s(f.symm u, f.symm v), ?_, by simp⟩
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff] at he ⊢
      simpa only [Set.mem_preimage, f.apply_symm_apply, f.symm.map_adj_iff] using he

/-- For nonnegative weights on a graph with finitely many nonzero-weight edges, every cut has
weight at most the total edge weight. -/
theorem cutWeight_le_sum [PartialOrder M] [IsOrderedAddMonoid M] {G : SimpleGraph V}
    {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (hpos : ∀ e ∈ G.edgeSet, 0 ≤ c e) (S : Set V) :
    G.cutWeight c S ≤ ∑ᶠ e ∈ G.edgeSet, c e := by
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  rw [cutWeight_def, ← finsum_mem_add_sdiff' hsub hc]
  have hnn : 0 ≤ ∑ᶠ e ∈ G.edgeSet \ (G.between S Sᶜ).edgeSet, c e := by
    have hfin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite :=
      hc.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    rw [finsum_mem_eq_sum _ hfin]
    exact Finset.sum_nonneg fun e he ↦ hpos e ((hfin.mem_toFinset.mp he).left.left)
  exact le_add_of_nonneg_right hnn

private theorem cutWeight_split_incidence {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (S : Set V) (v : V) :
    G.cutWeight c S =
      (∑ᶠ e ∈ (G.between S Sᶜ).edgeSet \ G.incidenceSet v, c e) +
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e := by
  have hcut : ((G.between S Sᶜ).edgeSet ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ (edgeSet_mono between_le))
  rw [cutWeight_def, add_comm, finsum_mem_inter_add_sdiff' (G.incidenceSet v) hcut]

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
  rw [cutWeight_def, edgeSet_between_symmDiff_singleton, symmDiff_def,
    finsum_mem_union' disjoint_sdiff_sdiff h1 h2]

/-- Additive balance identity for moving a single vertex `v` across `S`: the new cut weight plus
the old cut edges at `v` equals the old cut weight plus the newly cut edges at `v`. -/
theorem cutWeight_symmDiff_singleton_add {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (S : Set V) (v : V) :
    G.cutWeight c (S ∆ {v}) + ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e =
      G.cutWeight c S + ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e := by
  rw [cutWeight_symmDiff_singleton_split hc S v, cutWeight_split_incidence hc S v]
  ac_rfl

end CutWeight

/-! ### Locally optimal cuts -/

section LocalMaxCut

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
theorem cutWeight_symmDiff_singleton_le_iff [PartialOrder M] [IsOrderedCancelAddMonoid M]
    {G : SimpleGraph V} {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (S : Set V) (v : V) :
    G.cutWeight c (S ∆ {v}) ≤ G.cutWeight c S ↔
      ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e ≤
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e := by
  rw [cutWeight_symmDiff_singleton_split hc S v, cutWeight_split_incidence hc S v,
    add_le_add_iff_left]

/-- Local optimality characterization at each vertex: `S` is locally optimal if and only if at every
vertex `v`, the uncut incident edges weigh at most as much as the cut incident edges. -/
theorem isLocalMaxCut_iff_forall_incidenceSet [PartialOrder M] [IsOrderedCancelAddMonoid M]
    {G : SimpleGraph V} {c : Sym2 V → M} (hc : (G.edgeSet ∩ Function.support c).Finite)
    (S : Set V) :
    G.IsLocalMaxCut c S ↔
      ∀ v : V, ∑ᶠ e ∈ G.incidenceSet v \ (G.between S Sᶜ).edgeSet, c e ≤
        ∑ᶠ e ∈ (G.between S Sᶜ).edgeSet ∩ G.incidenceSet v, c e :=
  forall_congr' fun v ↦ cutWeight_symmDiff_singleton_le_iff hc S v

/-- On a finite graph with unit weights, `S` is locally optimal if and only if at least half of
the edges incident to every vertex cross the cut. -/
theorem isLocalMaxCut_one_iff_forall_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] :
    G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S ↔ ∀ v : V, G.degree v ≤ 2 * (G.between S Sᶜ).degree v := by
  classical
  rw [isLocalMaxCut_iff_forall_incidenceSet (Set.toFinite _) S]
  refine forall_congr' fun v ↦ ?_
  have hmem (H : SimpleGraph V) (e : Sym2 V) : e ∈ H.incidenceSet v ↔ e ∈ H.edgeSet ∧ v ∈ e :=
    Iff.rfl
  have hsub : (G.between S Sᶜ).incidenceFinset v ⊆ G.incidenceFinset v := fun e he ↦ by
    rw [mem_incidenceFinset, hmem] at he ⊢
    exact ⟨edgeSet_mono between_le he.left, he.right⟩
  have hinter : ((G.between S Sᶜ).edgeSet ∩ G.incidenceSet v) =
      ((G.between S Sᶜ).incidenceFinset v : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_incidenceFinset, hmem]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, edgeSet_mono between_le h1, h2⟩⟩
  have hsdiff : (G.incidenceSet v \ (G.between S Sᶜ).edgeSet) =
      ((G.incidenceFinset v \ (G.between S Sᶜ).incidenceFinset v : Finset (Sym2 V)) : Set _) := by
    ext e
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_sdiff, mem_incidenceFinset, hmem]
    tauto
  rw [hinter, hsdiff, finsum_mem_coe_finset, finsum_mem_coe_finset, Finset.sum_const,
    Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Finset.card_sdiff_of_subset hsub, card_incidenceFinset_eq_degree,
    card_incidenceFinset_eq_degree]
  have hdeg : (G.between S Sᶜ).degree v ≤ G.degree v := degree_le_of_le between_le
  omega

end LocalMaxCut

/-! ### The half-weight guarantee -/

section HalfBound

/-- Double-counting edge weights over a finite vertex set `U` containing both endpoints of every
edge in `F ⊆ G.edgeSet`. -/
private theorem sum_incidence_eq_two_nsmul [DecidableEq V] [AddCommMonoid M] {G : SimpleGraph V}
    (c : Sym2 V → M) {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) {U : Finset V}
    (hU : ∀ e ∈ F, ∀ v ∈ e, v ∈ U) :
    ∑ v ∈ U, ∑ e ∈ F with v ∈ e, c e = 2 • ∑ e ∈ F, c e := by
  calc
    ∑ v ∈ U, ∑ e ∈ F with v ∈ e, c e
        = ∑ v ∈ U, ∑ e ∈ F, if v ∈ e then c e else 0 := by
          simp only [Finset.sum_filter]
    _ = ∑ e ∈ F, ∑ v ∈ U, if v ∈ e then c e else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, (c e + c e) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const]
          have heG : e ∈ G.edgeSet := hF he
          induction e using Sym2.ind with
          | _ x y =>
            have hne : x ≠ y := G.ne_of_adj (by simpa [mem_edgeSet] using heG)
            have hpair : ({v ∈ U | v ∈ s(x, y)} : Finset V) = {x, y} := by
              ext v
              simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton]
              exact ⟨fun h ↦ h.right, fun h ↦ ⟨hU s(x, y) he v (Sym2.mem_iff.mpr h), h⟩⟩
            rw [hpair, Finset.card_pair hne, two_nsmul]
    _ = 2 • ∑ e ∈ F, c e := by
          rw [Finset.sum_add_distrib, two_nsmul]

/-- Cancellation of `2 •` in a linearly ordered cancellative additive monoid. -/
private theorem le_of_two_nsmul_le [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
    {a b : M} (h : 2 • a ≤ 2 • b) : a ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  rw [two_nsmul, two_nsmul] at h
  exact (add_lt_add hlt hlt).not_ge h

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

/-- In a locally optimal cut of a graph with finitely many nonzero-weight edges, the total weight
of the uncut edges is at most the weight of the cut. -/
theorem IsLocalMaxCut.sum_sdiff_le_cutWeight [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet \ (G.between S Sᶜ).edgeSet, c e ≤ G.cutWeight c S := by
  classical
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  have hcut_fin : ((G.between S Sᶜ).edgeSet ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ hsub)
  have hin_fin : ((G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ Function.support c).Finite :=
    hc.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  set U : Finset V := hc.toFinset.biUnion Sym2.toFinset
  have hU_mem {A : Set (Sym2 V)} (hA : A ⊆ G.edgeSet) (hfin : (A ∩ Function.support c).Finite) :
      ∀ e ∈ hfin.toFinset, ∀ v ∈ e, v ∈ U := fun e he v hv ↦
    Finset.mem_biUnion.mpr ⟨e, hc.mem_toFinset.mpr
      ⟨hA (hfin.mem_toFinset.mp he).left, (hfin.mem_toFinset.mp he).right⟩,
      Sym2.mem_toFinset.mpr hv⟩
  have hloc (v : V) :
      ∑ e ∈ hin_fin.toFinset with v ∈ e, c e ≤ ∑ e ∈ hcut_fin.toFinset with v ∈ e, c e := by
    have hv := (cutWeight_symmDiff_singleton_le_iff hc S v).mp (hS v)
    have hset : G.incidenceSet v \ (G.between S Sᶜ).edgeSet =
        (G.edgeSet \ (G.between S Sᶜ).edgeSet) ∩ G.incidenceSet v := by
      ext e
      have hinc : e ∈ G.incidenceSet v ↔ e ∈ G.edgeSet ∧ v ∈ e := Iff.rfl
      simp only [Set.mem_sdiff, Set.mem_inter_iff, hinc]
      tauto
    rwa [hset, finsum_inter_incidenceSet_eq_sum_filter c Set.sdiff_subset hin_fin v,
      finsum_inter_incidenceSet_eq_sum_filter c hsub hcut_fin v] at hv
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ U) ↦ hloc v
  rw [sum_incidence_eq_two_nsmul c (fun e he ↦ (hin_fin.mem_toFinset.mp he).left.left)
        (hU_mem Set.sdiff_subset hin_fin),
      sum_incidence_eq_two_nsmul c (fun e he ↦ hsub (hcut_fin.mem_toFinset.mp he).left)
        (hU_mem hsub hcut_fin)] at hsum
  rw [finsum_mem_eq_sum c hin_fin, cutWeight_def, finsum_mem_eq_sum c hcut_fin]
  exact le_of_two_nsmul_le hsum

/-- Additive-monoid form of the local max-cut bound: `∑ᶠ e ∈ G.edgeSet, c e ≤ 2 • G.cutWeight c S`
under finite support of `c` on `G.edgeSet`. -/
theorem IsLocalMaxCut.sum_le_two_nsmul_cutWeight [AddCommMonoid M] [LinearOrder M]
    [IsOrderedCancelAddMonoid M] {G : SimpleGraph V} {c : Sym2 V → M}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 • G.cutWeight c S := by
  have hsub : (G.between S Sᶜ).edgeSet ⊆ G.edgeSet := edgeSet_mono between_le
  rw [← finsum_mem_add_sdiff' hsub hc, ← cutWeight_def, two_nsmul]
  exact add_le_add le_rfl (hS.sum_sdiff_le_cutWeight hc)

/-- Finite-support form of the local max-cut bound over an ordered semiring `R`:
`∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S`. The weights may have either sign. -/
theorem IsLocalMaxCut.sum_le_two_mul_cutWeight_of_finite [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {G : SimpleGraph V} {c : Sym2 V → R}
    (hc : (G.edgeSet ∩ Function.support c).Finite) {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S := by
  rw [two_mul, ← two_nsmul]
  exact hS.sum_le_two_nsmul_cutWeight hc

/-- If moving any single vertex to the other side does not increase the weight of the cut of `S`,
the cut has at least half the total weight of the edges. The weights may have either sign. -/
theorem sum_le_two_mul_cutWeight [Finite V] [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) (c : Sym2 V → R) {S : Set V}
    (hS : G.IsLocalMaxCut c S) :
    ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S :=
  hS.sum_le_two_mul_cutWeight_of_finite (Set.toFinite _)

/-- `Finset`-sum form of `SimpleGraph.sum_le_two_mul_cutWeight`. -/
theorem sum_edgeFinset_le_two_mul_cutWeight [Fintype V] [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → R)
    {S : Set V} (hS : G.IsLocalMaxCut c S) :
    ∑ e ∈ G.edgeFinset, c e ≤ 2 * G.cutWeight c S := by
  rw [← finsum_mem_coe_finset, coe_edgeFinset]
  exact G.sum_le_two_mul_cutWeight c hS

/-- Factor-`2` approximation guarantee for local max-cut: for nonnegative edge weights on a graph
with finitely many nonzero-weight edges, every cut weighs at most twice any locally optimal cut. -/
theorem IsLocalMaxCut.cutWeight_le_two_mul [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] {G : SimpleGraph V} {c : Sym2 V → R}
    (hc : (G.edgeSet ∩ Function.support c).Finite) (hpos : ∀ e ∈ G.edgeSet, 0 ≤ c e) {S : Set V}
    (hS : G.IsLocalMaxCut c S) (T : Set V) :
    G.cutWeight c T ≤ 2 * G.cutWeight c S :=
  (cutWeight_le_sum hc hpos T).trans (hS.sum_le_two_mul_cutWeight_of_finite hc)

/-- Unit-weight corollary (`Set.ncard`): a locally optimal cut of a graph with finitely many edges
contains at least half of its edges. -/
theorem ncard_edgeSet_le_two_mul_ncard_between {G : SimpleGraph V} (hG : G.edgeSet.Finite)
    {S : Set V} (hS : G.IsLocalMaxCut (fun _ ↦ (1 : ℕ)) S) :
    G.edgeSet.ncard ≤ 2 * (G.between S Sᶜ).edgeSet.ncard := by
  have h1 : ∑ᶠ e ∈ G.edgeSet, (1 : ℕ) = G.edgeSet.ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hG, Finset.sum_const, smul_eq_mul, mul_one,
      Set.ncard_eq_toFinset_card _ hG]
  rw [← h1, ← cutWeight_one_eq_ncard]
  exact hS.sum_le_two_mul_cutWeight_of_finite (hG.inter_of_left _)

/-- Unit-weight corollary (`edgeFinset`): on a finite graph, a locally optimal cut contains at
least half of the edges. -/
theorem card_edgeFinset_le_two_mul_card_between [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Set V} [DecidablePred (· ∈ S)]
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
  rw [cutWeight_def, cutWeight_def]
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

/-- Every graph with finitely many nonzero-weight edges admits a locally optimal cut. -/
theorem exists_isLocalMaxCut [AddCommMonoid M] [LinearOrder M] (G : SimpleGraph V) (c : Sym2 V → M)
    (hc : (G.edgeSet ∩ Function.support c).Finite) :
    ∃ S : Set V, G.IsLocalMaxCut c S := by
  obtain ⟨S, hS⟩ := G.exists_finset_forall_cutWeight_le c hc
  exact ⟨S, isLocalMaxCut_of_forall_cutWeight_le hS⟩

/-- Every graph with finitely many nonzero-weight edges admits a cut capturing at least half the
total edge weight. -/
theorem exists_sum_le_two_mul_cutWeight_of_finite [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) (c : Sym2 V → R)
    (hc : (G.edgeSet ∩ Function.support c).Finite) :
    ∃ S : Set V, ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S := by
  obtain ⟨S, hS⟩ := G.exists_isLocalMaxCut c hc
  exact ⟨S, hS.sum_le_two_mul_cutWeight_of_finite hc⟩

/-- Every finite graph admits a cut capturing at least half the total edge weight. -/
theorem exists_sum_le_two_mul_cutWeight [Finite V] [Semiring R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R] (G : SimpleGraph V) (c : Sym2 V → R) :
    ∃ S : Set V, ∑ᶠ e ∈ G.edgeSet, c e ≤ 2 * G.cutWeight c S :=
  G.exists_sum_le_two_mul_cutWeight_of_finite c (Set.toFinite _)

/-- Every graph with finitely many edges has a bipartite spanning subgraph containing at least
half of its edges. -/
theorem exists_isBipartite_edgeSet_ncard {G : SimpleGraph V} (hG : G.edgeSet.Finite) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  obtain ⟨S, hS⟩ := G.exists_isLocalMaxCut (fun _ ↦ (1 : ℕ)) (hG.inter_of_left _)
  exact ⟨G.between S Sᶜ, between_le, between_isBipartite disjoint_compl_right,
    ncard_edgeSet_le_two_mul_ncard_between hG hS⟩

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
    rw [h1, Set.ncard_coe_finset]
    have hbij : #{k : Fin (2 * m) | k.val < m} = #(Finset.univ : Finset (Fin m)) :=
      Finset.card_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).right⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, by simp [j.isLt], rfl⟩)
    simpa using hbij
  have hcompl : ({k : Fin (2 * m) | m ≤ k.val} : Set (Fin (2 * m))) =
      ({k : Fin (2 * m) | k.val < m})ᶜ := by ext k; simp
  have htot := Set.ncard_add_ncard_compl ({k : Fin (2 * m) | k.val < m} : Set (Fin (2 * m)))
  rw [hlt, ← hcompl, Nat.card_fin] at htot
  exact ⟨hlt, by omega⟩

private theorem ncard_neighborSet_completeBipartiteGraph_half (m : ℕ)
    (v : Fin (2 * m) ⊕ Fin (2 * m)) :
    let G := completeBipartiteGraph (Fin (2 * m)) (Fin (2 * m))
    (G.neighborSet v).ncard = 2 * m ∧
      ((G.between (halfCut m) (halfCut m)ᶜ).neighborSet v).ncard = m := by
  intro G
  obtain ⟨hlt, hge⟩ := ncard_lt_and_ge_half m
  cases v with
  | inl i =>
    have hG : G.neighborSet (.inl i) = Sum.inr '' Set.univ := by ext (_ | _) <;> simp [G]
    refine ⟨by rw [hG, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_fin], ?_⟩
    by_cases hi : i.val < m
    · rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inl i) =
            Sum.inr '' {k : Fin (2 * m) | m ≤ k.val} by
          ext (_ | _) <;> simp [G, halfCut, between_adj, hi],
        Set.ncard_image_of_injective _ Sum.inr_injective, hge]
    · rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inl i) =
            Sum.inr '' {k : Fin (2 * m) | k.val < m} by
          ext (_ | _) <;> simp [G, halfCut, between_adj, hi],
        Set.ncard_image_of_injective _ Sum.inr_injective, hlt]
  | inr j =>
    have hG : G.neighborSet (.inr j) = Sum.inl '' Set.univ := by ext (_ | _) <;> simp [G]
    refine ⟨by rw [hG, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
      Nat.card_fin], ?_⟩
    by_cases hj : j.val < m
    · rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inr j) =
            Sum.inl '' {k : Fin (2 * m) | m ≤ k.val} by
          ext (_ | _) <;> simp [G, halfCut, between_adj, hj],
        Set.ncard_image_of_injective _ Sum.inl_injective, hge]
    · rw [show (G.between (halfCut m) (halfCut m)ᶜ).neighborSet (.inr j) =
            Sum.inl '' {k : Fin (2 * m) | k.val < m} by
          ext (_ | _) <;> simp [G, halfCut, between_adj, hj],
        Set.ncard_image_of_injective _ Sum.inl_injective, hlt]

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
  have hdegG (v) : G.degree v = 2 * m := by
    rw [← ncard_neighborSet]
    exact (ncard_neighborSet_completeBipartiteGraph_half m v).left
  have hdegB (v) : (G.between S Sᶜ).degree v = m := by
    rw [← ncard_neighborSet, hS]
    exact (ncard_neighborSet_completeBipartiteGraph_half m v).right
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
  have hG : G.edgeSet = ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  have hS : (G.between S Sᶜ).edgeSet = ({s(1, 2), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, S]
      fin_cases a <;> fin_cases b <;> decide
  have hT : (G.between T Tᶜ).edgeSet =
      ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, T]
      fin_cases a <;> fin_cases b <;> decide
  have hSt (v : Fin 4) : (G.between (S ∆ {v}) (S ∆ {v})ᶜ).edgeSet =
      if v = 0 then ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4)))
      else if v = 1 then ({s(0, 1), s(3, 0)} : Finset (Sym2 (Fin 4)))
      else if v = 2 then ({s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4)))
      else ({s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4))) := by
    fin_cases v <;> (ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_symmDiff,
        Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe, S]
      fin_cases a <;> fin_cases b <;> decide)
  have hS2 : G.cutWeight (fun _ ↦ (1 : ℝ)) S = 2 := by
    rw [cutWeight_def, hS, finsum_mem_coe_finset]; norm_num
  refine ⟨fun v ↦ ?_, hS2, by rw [hG, finsum_mem_coe_finset]; norm_num,
    by rw [cutWeight_def, hT, finsum_mem_coe_finset]; norm_num⟩
  rw [hS2, cutWeight_def, hSt v]
  fin_cases v <;> simp only [finsum_mem_coe_finset] <;> norm_num

/-- Worked and sharpness example on `K₃`: `S = ∅` is not locally optimal and violates the half
bound (`3 > 2 * 0`), demonstrating necessity of `IsLocalMaxCut`; a singleton `{0}` is locally
optimal with cut weight `2`. -/
example :
    let G : SimpleGraph (Fin 3) := ⊤
    ¬ G.IsLocalMaxCut (fun _ ↦ (1 : ℝ)) ∅ ∧
      ¬ (∑ᶠ e ∈ G.edgeSet, (1 : ℝ) ≤ 2 * G.cutWeight (fun _ ↦ (1 : ℝ)) ∅) ∧
      G.IsLocalMaxCut (fun _ ↦ (1 : ℝ)) {0} ∧ G.cutWeight (fun _ ↦ (1 : ℝ)) {0} = 2 := by
  intro G
  have hG : G.edgeSet = ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  have h0 : (G.between ({0} : Set (Fin 3)) ({0} : Set (Fin 3))ᶜ).edgeSet =
      ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  have h0t (v : Fin 3) :
      (G.between (({0} : Set (Fin 3)) ∆ {v}) (({0} : Set (Fin 3)) ∆ {v})ᶜ).edgeSet =
        if v = 0 then (∅ : Finset (Sym2 (Fin 3)))
        else if v = 1 then ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3)))
        else ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
    fin_cases v <;> (ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_symmDiff,
        Set.mem_singleton_iff, Finset.mem_coe]
      fin_cases a <;> fin_cases b <;> decide)
  have h0_eq : G.cutWeight (fun _ ↦ (1 : ℝ)) {0} = 2 := by
    rw [cutWeight_def, h0, finsum_mem_coe_finset]; norm_num
  refine ⟨fun h ↦ ?_, by rw [hG, finsum_mem_coe_finset, cutWeight_empty]; norm_num,
    fun v ↦ ?_, h0_eq⟩
  · have hv := h 0
    have heq : (∅ : Set (Fin 3)) ∆ {0} = {0} := by ext x; simp [Set.mem_symmDiff]
    rw [heq, cutWeight_empty, h0_eq] at hv; norm_num at hv
  · rw [h0_eq, cutWeight_def, h0t v]
    fin_cases v <;> simp only [finsum_mem_coe_finset] <;> norm_num

/-- Signed-weight example on `K₂` with weight `-1`: `S = ∅` is locally optimal with cut weight
`0`, and `-1 ≤ 2 * 0`. -/
example :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : Sym2 (Fin 2) → ℝ := fun _ ↦ -1
    G.IsLocalMaxCut c ∅ ∧ G.cutWeight c ∅ = 0 ∧ (∑ᶠ e ∈ G.edgeSet, c e) = -1 := by
  intro G c
  have hG : G.edgeSet = ({s(0, 1)} : Finset (Sym2 (Fin 2))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  refine ⟨fun v ↦ ?_, G.cutWeight_empty c, by rw [hG, finsum_mem_coe_finset]; norm_num [c]⟩
  have ht : (G.between ((∅ : Set (Fin 2)) ∆ {v}) ((∅ : Set (Fin 2)) ∆ {v})ᶜ).edgeSet =
      ({s(0, 1)} : Finset (Sym2 (Fin 2))) := by
    fin_cases v <;> (ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_symmDiff,
        Set.mem_empty_iff_false, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide)
  rw [cutWeight_empty, cutWeight_def, ht, finsum_mem_coe_finset]; norm_num [c]

/-- Sharpness of nonnegativity in `SimpleGraph.IsLocalMaxCut.cutWeight_le_two_mul`: on `C₄` with
weights `-1` on `s(0, 1), s(2, 3)` and `+1` on `s(1, 2), s(3, 0)`, `S = ∅` is locally optimal
with cut weight `0`, while `T = {0, 1}` has cut weight `2 > 2 * 0`. -/
example :
    let G := cycleGraph 4
    let c : Sym2 (Fin 4) → ℤ := fun e ↦ if e = s(0, 1) ∨ e = s(2, 3) then -1 else 1
    let T : Set (Fin 4) := {0, 1}
    G.IsLocalMaxCut c ∅ ∧ G.cutWeight c ∅ = 0 ∧ G.cutWeight c T = 2 := by
  intro G c T
  have hT : (G.between T Tᶜ).edgeSet = ({s(1, 2), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
    ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, T]
      fin_cases a <;> fin_cases b <;> decide
  refine ⟨fun v ↦ ?_, G.cutWeight_empty c, by rw [cutWeight_def, hT, finsum_mem_coe_finset]; decide⟩
  have ht : (G.between ((∅ : Set (Fin 4)) ∆ {v}) ((∅ : Set (Fin 4)) ∆ {v})ᶜ).edgeSet =
      if v = 0 then ({s(0, 1), s(3, 0)} : Finset (Sym2 (Fin 4)))
      else if v = 1 then ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 4)))
      else if v = 2 then ({s(1, 2), s(2, 3)} : Finset (Sym2 (Fin 4)))
      else ({s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
    fin_cases v <;> (ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet, between_adj, Set.mem_compl_iff, Set.mem_symmDiff,
        Set.mem_empty_iff_false, Set.mem_singleton_iff, Finset.mem_coe]
      fin_cases a <;> fin_cases b <;> decide)
  rw [cutWeight_empty, cutWeight_def, ht]
  fin_cases v <;> simp only [finsum_mem_coe_finset] <;> decide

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

private theorem symmDiff_singleton_pair {α : Type*} {a b : α} (h : a ≠ b) :
    ({a} : Set α) ∆ {a, b} = {b} := by
  ext x; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  refine ⟨?_, fun hx ↦ Or.inr ⟨Or.inr hx, hx ▸ h.symm⟩⟩
  rintro (⟨rfl, h'⟩ | ⟨rfl | rfl, h'⟩)
  · exact absurd (Or.inl rfl) h'
  · exact absurd rfl h'
  · rfl

private theorem symmDiff_singleton_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    ({a} : Set α) ∆ {b} = {a, b} := by
  ext x; simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  refine ⟨by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp, ?_⟩
  rintro (rfl | rfl)
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h.symm⟩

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
        Nat.reduceEqDiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    · exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    · exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    · exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
    · exact ⟨fun ⟨h, _⟩ ↦ by rcases h with h | h | h | ⟨_, _, _⟩ <;> omega,
        fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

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
    rw [cutWeight_def, infCounterGraph_cut_base, finsum_mem_singleton]; decide
  have hloc : G.IsLocalMaxCut c S := by
    intro v
    rw [hS_wt, cutWeight_def, edgeSet_between_symmDiff_singleton, infCounterGraph_cut_base]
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
