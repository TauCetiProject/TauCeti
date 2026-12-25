/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Logic.Relation
public import TauCeti.Probability.GraphicalModel.ChainRule
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Extension.Linear

/-!
# Acyclic digraphs, recursive factorization, and the directed local Markov property

A digraph `G : Digraph V` is *acyclic* (`IsAcyclicDigraph G`) when no vertex reaches itself by a
nonempty directed walk (`∀ v, ¬Relation.TransGen G.Adj v v`), excluding loops. On any type `V`,
acyclicity makes `Relation.ReflTransGen G.Adj` a partial order, yields sinks and sources in every
nonempty finite vertex set, and is equivalent to a strict total order placing parents before
children; on finite `V`, it is equivalent to a topological enumeration `Fin (Fintype.card V) ≃ V`.

On finite `V`, we define `parents G v`, `descendants G v` (including `v`), `nonDescendants G v`,
`ancestors G A` (including `A`), and ancestral sets `IsAncestral G A` (`ancestors G A = A`); for an
acyclic digraph, `insert v (nonDescendants G v)` is ancestral. A law `p : (∀ v, X v) → ℝ≥0`
*factorizes recursively* according to `G` (`DagFactorizes G p`) when `p x = ∏ v, k v x` for kernels
`k v` depending only on `{v} ∪ parents G v` with `∑ a, k v (Function.update x v a) = 1`, and
satisfies `IsDirectedLocalMarkov G p` when `{v} ⊥ (nonDescendants G v \ parents G v) | parents G v`
for all `v`. On acyclic digraphs, recursive factorization evaluates ancestral margins as
`∏ v ∈ A, k v x`, implies `∑ x, p x = 1` on nonempty configuration spaces, restricts to induced
subgraphs on ancestral sets, and is equivalent to `IsDirectedLocalMarkov G p` whenever
`∑ x, p x = 1` (without positivity). On `⊥`, both characterize mutual independence.

## Main definitions

* `TauCeti.GraphicalModel.IsAcyclicDigraph`, `TauCeti.GraphicalModel.induceDigraph`,
  `TauCeti.GraphicalModel.parents`, `TauCeti.GraphicalModel.descendants`,
  `TauCeti.GraphicalModel.nonDescendants`, `TauCeti.GraphicalModel.ancestors`,
  `TauCeti.GraphicalModel.IsAncestral`, `TauCeti.GraphicalModel.DagFactorizes`,
  `TauCeti.GraphicalModel.IsDirectedLocalMarkov`

## Main statements

* `TauCeti.GraphicalModel.isAcyclicDigraph_iff_exists_strictTotalOrder`,
  `TauCeti.GraphicalModel.isAcyclicDigraph_iff_exists_topologicalEquiv`,
  `TauCeti.GraphicalModel.IsAcyclicDigraph.isAncestral_insert_nonDescendants`,
  `TauCeti.GraphicalModel.margin_eq_prod_of_isAncestral`,
  `TauCeti.GraphicalModel.DagFactorizes.sum_eq_one`,
  `TauCeti.GraphicalModel.DagFactorizes.margin_induce_of_isAncestral`,
  `TauCeti.GraphicalModel.dagFactorizes_iff_isDirectedLocalMarkov`,
  `TauCeti.GraphicalModel.dagFactorizes_bot_iff_prod_margin`,
  `TauCeti.GraphicalModel.dagFactorizes_bot_iff_forall_disjoint`

## References

* R. Evans, *Graphical Models*, lecture notes, University of Oxford, Michaelmas 2018, version of
  January 17, 2019: Definitions 6.1–6.3, equation (5), Proposition 6.4, and Theorem 6.9.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, Section 3.2.2.
-/

public section
noncomputable section
open Finset Relation
open scoped NNReal
namespace TauCeti.GraphicalModel

/-! ### Acyclic digraphs, sinks, sources, and topological order -/

section Acyclic
variable {V : Type*} {G H : Digraph V} {u v : V}

/-- A digraph is *acyclic* when no vertex reaches itself by a nonempty directed walk. -/
def IsAcyclicDigraph (G : Digraph V) : Prop := ∀ v, ¬TransGen G.Adj v v

theorem isAcyclicDigraph_def : IsAcyclicDigraph G ↔ ∀ v, ¬TransGen G.Adj v v := Iff.rfl

/-- The digraph induced by `G` on a finite vertex subset `A`. -/
def induceDigraph (G : Digraph V) (A : Finset V) : Digraph A where Adj u v := G.Adj u.val v.val

instance instDecidableRelInduceDigraph [DecidableRel G.Adj] (A : Finset V) :
    DecidableRel (induceDigraph G A).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u.val v.val))

/-- Any digraph whose arrows strictly increase along a preorder-valued function is acyclic. -/
theorem isAcyclicDigraph_of_lt {α : Type*} [Preorder α] (f : V → α)
    (h : ∀ ⦃u v⦄, G.Adj u v → f u < f v) : IsAcyclicDigraph G := fun v hv => by
  have hlt : ∀ ⦃a b⦄, TransGen G.Adj a b → f a < f b := fun a b hab => by
    induction hab with | single h' => exact h h' | tail _ h' ih => exact lt_trans ih (h h')
  exact lt_irrefl (f v) (hlt hv)

@[simp] theorem isAcyclicDigraph_bot : IsAcyclicDigraph (⊥ : Digraph V) :=
  isAcyclicDigraph_of_lt (fun _ => (0 : ℕ)) fun _ _ h => False.elim h
theorem IsAcyclicDigraph.anti (hH : IsAcyclicDigraph H) (hGH : G ≤ H) : IsAcyclicDigraph G :=
  fun v hv => hH v (TransGen.mono (fun _ _ h => hGH h) v v hv)
theorem IsAcyclicDigraph.not_adj_self (hG : IsAcyclicDigraph G) (v : V) : ¬G.Adj v v :=
  fun h => hG v (TransGen.single h)
theorem IsAcyclicDigraph.ne_of_adj (hG : IsAcyclicDigraph G) (h : G.Adj u v) : u ≠ v :=
  fun huv => hG.not_adj_self u (huv ▸ h)
theorem IsAcyclicDigraph.ne_of_transGen (hG : IsAcyclicDigraph G)
    (h : TransGen G.Adj u v) : u ≠ v := fun huv => hG u (huv ▸ h)
theorem IsAcyclicDigraph.not_reflTransGen_of_adj (hG : IsAcyclicDigraph G) (h : G.Adj u v) :
    ¬ReflTransGen G.Adj v u := fun hvu => hG u (TransGen.head' h hvu)

theorem isAcyclicDigraph_iff_forall_adj_not_reflTransGen :
    IsAcyclicDigraph G ↔ ∀ ⦃u v⦄, G.Adj u v → ¬ReflTransGen G.Adj v u := by
  refine ⟨fun hG _ _ h => hG.not_reflTransGen_of_adj h, fun h v hv => ?_⟩
  rcases TransGen.head'_iff.1 hv with ⟨_, hvw, hwv⟩; exact h hvw hwv

theorem IsAcyclicDigraph.antisymm_reflTransGen (hG : IsAcyclicDigraph G)
    (huv : ReflTransGen G.Adj u v) (hvu : ReflTransGen G.Adj v u) : u = v := by
  by_contra hne
  rcases reflTransGen_iff_eq_or_transGen.1 huv with rfl | huv'
  · exact hne rfl
  · rcases reflTransGen_iff_eq_or_transGen.1 hvu with rfl | hvu'
    · exact hne rfl
    · exact hG u (huv'.trans hvu')

theorem IsAcyclicDigraph.isPartialOrder_reflTransGen (hG : IsAcyclicDigraph G) :
    IsPartialOrder V (ReflTransGen G.Adj) where
  refl _ := .refl
  trans _ _ _ := ReflTransGen.trans
  antisymm _ _ := hG.antisymm_reflTransGen

@[instance_reducible]
private def IsAcyclicDigraph.reachPartialOrder (hG : IsAcyclicDigraph G) : PartialOrder V where
  le := ReflTransGen G.Adj
  le_refl _ := .refl
  le_trans _ _ _ := ReflTransGen.trans
  le_antisymm _ _ := hG.antisymm_reflTransGen

/-- Every nonempty finite set of vertices in an acyclic digraph contains a sink. -/
theorem IsAcyclicDigraph.exists_sink (hG : IsAcyclicDigraph G) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬G.Adj v w := by
  let _ : PartialOrder V := hG.reachPartialOrder
  obtain ⟨v, hvS, hvmax⟩ := S.exists_maximal hS
  exact ⟨v, hvS, fun _ hwS hvw => hG.ne_of_adj hvw (hG.antisymm_reflTransGen
    (ReflTransGen.single hvw) (hvmax hwS (ReflTransGen.single hvw)))⟩

/-- Every nonempty finite set of vertices in an acyclic digraph contains a source. -/
theorem IsAcyclicDigraph.exists_source (hG : IsAcyclicDigraph G) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, ¬G.Adj u v := by
  let _ : PartialOrder V := hG.reachPartialOrder
  obtain ⟨v, hvS, hvmin⟩ := S.exists_minimal hS
  exact ⟨v, hvS, fun _ huS huv => hG.ne_of_adj huv (hG.antisymm_reflTransGen
    (ReflTransGen.single huv) (hvmin huS (ReflTransGen.single huv)))⟩

private theorem IsAcyclicDigraph.exists_linearOrder (hG : IsAcyclicDigraph G) :
    ∃ lo : LinearOrder V, ∀ ⦃u v⦄, G.Adj u v → @LT.lt V lo.toLT u v := by
  obtain ⟨le, hlin, hle⟩ := @extend_partialOrder V (ReflTransGen G.Adj)
    hG.isPartialOrder_reflTransGen
  let lo : LinearOrder V :=
    { le := le, le_refl := hlin.toIsPartialOrder.toIsPreorder.toRefl.refl
      le_trans := hlin.toIsPartialOrder.toIsPreorder.toIsTrans.trans
      le_antisymm := hlin.toIsPartialOrder.toAntisymm.antisymm
      le_total := hlin.toTotal.total, toDecidableLE := Classical.decRel le }
  exact ⟨lo, fun _ _ huv => @lt_of_le_of_ne V lo.toPartialOrder _ _
    (hle _ _ (ReflTransGen.single huv)) (hG.ne_of_adj huv)⟩

/-- **Topological order characterization (arbitrary vertex type).** A digraph is acyclic if and
only if its vertices admit a strict total order placing every parent before its child. -/
theorem isAcyclicDigraph_iff_exists_strictTotalOrder :
    IsAcyclicDigraph G ↔
      ∃ r : V → V → Prop, IsStrictTotalOrder V r ∧ ∀ ⦃u v⦄, G.Adj u v → r u v := by
  constructor
  · intro hG; obtain ⟨lo, hlo⟩ := hG.exists_linearOrder; let _ : LinearOrder V := lo
    exact ⟨(· < ·), inferInstance, hlo⟩
  · rintro ⟨r, hr, hsub⟩ v hv
    have htrans : ∀ ⦃a b⦄, TransGen G.Adj a b → r a b := fun a b hab => by
      induction hab with
      | single h => exact hsub h
      | tail _ h ih => exact hr.toIsStrictOrder.toIsTrans.trans _ _ _ ih (hsub h)
    exact hr.toIsStrictOrder.toIrrefl.irrefl v (htrans hv)

private theorem reflTransGen_bot_iff (a b : V) :
    ReflTransGen (⊥ : Digraph V).Adj a b ↔ a = b :=
  ⟨fun h => by cases h with | refl => rfl | tail _ h' => exact h'.elim, fun h => h ▸ .refl⟩

end Acyclic

/-! ### Parents, descendants, non-descendants, ancestors, and finite topological order -/

section Families
variable {V : Type*} [Fintype V] {G : Digraph V} {u v w : V} {A B : Finset V}

/-- The parents of `v`: the vertices `u` with an arrow `u → v`. -/
def parents (G : Digraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun u => G.Adj u v)

open Classical in
/-- The descendants of `v`, including `v` itself. -/
def descendants (G : Digraph V) (v : V) : Finset V :=
  univ.filter (fun w => ReflTransGen G.Adj v w)

/-- The non-descendants of `v`: all vertices not reachable from `v`. -/
def nonDescendants [DecidableEq V] (G : Digraph V) (v : V) : Finset V := univ \ descendants G v

open Classical in
/-- The ancestors of a set `A`, including `A` itself. -/
def ancestors (G : Digraph V) (A : Finset V) : Finset V :=
  univ.filter (fun u => ∃ a ∈ A, ReflTransGen G.Adj u a)

/-- A vertex set `A` is *ancestral* in `G` when it contains all of its own ancestors. -/
def IsAncestral (G : Digraph V) (A : Finset V) : Prop := ancestors G A = A

@[simp] theorem mem_parents [DecidableRel G.Adj] : u ∈ parents G v ↔ G.Adj u v := by simp [parents]
@[simp] theorem mem_descendants : w ∈ descendants G v ↔ ReflTransGen G.Adj v w := by
  classical simp [descendants]
@[simp] theorem mem_nonDescendants [DecidableEq V] :
    w ∈ nonDescendants G v ↔ ¬ReflTransGen G.Adj v w := by simp [nonDescendants]
@[simp] theorem mem_ancestors : u ∈ ancestors G A ↔ ∃ a ∈ A, ReflTransGen G.Adj u a := by
  classical simp [ancestors]
theorem self_mem_descendants : v ∈ descendants G v := mem_descendants.2 .refl
theorem self_notMem_nonDescendants [DecidableEq V] : v ∉ nonDescendants G v :=
  fun h => (mem_nonDescendants.1 h) .refl
theorem subset_ancestors : A ⊆ ancestors G A := fun a ha => mem_ancestors.2 ⟨a, ha, .refl⟩
@[simp] theorem ancestors_empty : ancestors G ∅ = ∅ := by ext u; simp
theorem mem_ancestors_singleton_iff_mem_descendants :
    u ∈ ancestors G {v} ↔ v ∈ descendants G u := by simp

theorem descendants_eq_singleton_of_forall_not_adj (h : ∀ w, ¬G.Adj v w) :
    descendants G v = {v} := by
  ext w; simp only [mem_descendants, mem_singleton]
  exact ⟨fun hvw => by cases hvw using ReflTransGen.head_induction_on with
    | refl => rfl | head hu _ => exact (h _ hu).elim, fun hvw => hvw ▸ .refl⟩

theorem notMem_descendants_of_forall_not_adj (hv : v ≠ w) (h : ∀ u, ¬G.Adj u w) :
    w ∉ descendants G v := fun hw => by
  cases mem_descendants.1 hw with | refl => exact hv rfl | tail _ huw => exact h _ huw

theorem ancestors_mono (hAB : A ⊆ B) : ancestors G A ⊆ ancestors G B := fun _ hu => by
  rcases mem_ancestors.1 hu with ⟨a, ha, hua⟩; exact mem_ancestors.2 ⟨a, hAB ha, hua⟩

theorem ancestors_union [DecidableEq V] :
    ancestors G (A ∪ B) = ancestors G A ∪ ancestors G B := by
  ext u; simp only [mem_ancestors, mem_union]
  exact ⟨fun ⟨a, ha, hua⟩ => ha.elim (fun h => Or.inl ⟨a, h, hua⟩) (fun h => Or.inr ⟨a, h, hua⟩),
    fun h => h.elim (fun ⟨a, ha, hua⟩ => ⟨a, Or.inl ha, hua⟩)
      (fun ⟨a, ha, hua⟩ => ⟨a, Or.inr ha, hua⟩)⟩

@[simp] theorem ancestors_idem : ancestors G (ancestors G A) = ancestors G A := by
  refine Subset.antisymm (fun u hu => ?_) subset_ancestors
  rcases mem_ancestors.1 hu with ⟨_, hw, huw⟩; rcases mem_ancestors.1 hw with ⟨a, ha, hwa⟩
  exact mem_ancestors.2 ⟨a, ha, huw.trans hwa⟩

@[simp] theorem parents_bot (v : V) : parents (⊥ : Digraph V) v = ∅ := by ext u; simp
@[simp] theorem descendants_bot (v : V) : descendants (⊥ : Digraph V) v = {v} :=
  descendants_eq_singleton_of_forall_not_adj fun _ => not_false
@[simp] theorem nonDescendants_bot [DecidableEq V] (v : V) :
    nonDescendants (⊥ : Digraph V) v = univ.erase v := by ext w; simp [nonDescendants]
@[simp] theorem ancestors_bot (A : Finset V) : ancestors (⊥ : Digraph V) A = A := by
  ext u; simp [reflTransGen_bot_iff]

/-- A set `A` is ancestral if and only if it is closed under passing to parents. -/
theorem isAncestral_iff_forall_adj :
    IsAncestral G A ↔ ∀ ⦃u v⦄, G.Adj u v → v ∈ A → u ∈ A := by
  constructor
  · intro hA u v huv hv; rw [← hA]; exact mem_ancestors.2 ⟨v, hv, .single huv⟩
  · intro h; refine Subset.antisymm (fun u hu => ?_) subset_ancestors
    rcases mem_ancestors.1 hu with ⟨a, ha, hua⟩; clear hu
    induction hua using ReflTransGen.head_induction_on with
    | refl => exact ha | head hxy _ ih => exact h hxy ih

theorem isAncestral_iff_parents_subset [DecidableRel G.Adj] :
    IsAncestral G A ↔ ∀ v ∈ A, parents G v ⊆ A := by
  rw [isAncestral_iff_forall_adj]
  exact ⟨fun h v hv u hu => h (mem_parents.1 hu) hv, fun h u v huv hv => h v hv (mem_parents.2 huv)⟩

theorem isAncestral_ancestors (A : Finset V) : IsAncestral G (ancestors G A) := ancestors_idem
theorem isAncestral_empty : IsAncestral G ∅ := ancestors_empty
theorem isAncestral_univ : IsAncestral G univ := Subset.antisymm (subset_univ _) subset_ancestors
theorem isAncestral_nonDescendants [DecidableEq V] (v : V) : IsAncestral G (nonDescendants G v) :=
  isAncestral_iff_forall_adj.2 fun _ _ huw hw =>
    mem_nonDescendants.2 fun hvu => (mem_nonDescendants.1 hw) (hvu.tail huw)
theorem IsAncestral.union [DecidableEq V] (hA : IsAncestral G A) (hB : IsAncestral G B) :
    IsAncestral G (A ∪ B) := by unfold IsAncestral at hA hB ⊢; rw [ancestors_union, hA, hB]
theorem IsAncestral.inter [DecidableEq V] (hA : IsAncestral G A) (hB : IsAncestral G B) :
    IsAncestral G (A ∩ B) :=
  isAncestral_iff_forall_adj.2 fun _ _ huv hv =>
    mem_inter.2 ⟨isAncestral_iff_forall_adj.1 hA huv (mem_inter.1 hv).1,
      isAncestral_iff_forall_adj.1 hB huv (mem_inter.1 hv).2⟩
theorem IsAcyclicDigraph.notMem_parents_self [DecidableRel G.Adj]
    (hG : IsAcyclicDigraph G) (v : V) : v ∉ parents G v := by simpa using hG.not_adj_self v
theorem IsAcyclicDigraph.parents_subset_nonDescendants [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsAcyclicDigraph G) (v : V) : parents G v ⊆ nonDescendants G v :=
  fun _ hu => mem_nonDescendants.2 (hG.not_reflTransGen_of_adj (mem_parents.1 hu))

/-- In an acyclic digraph, `v` together with its non-descendants forms an ancestral set. -/
theorem IsAcyclicDigraph.isAncestral_insert_nonDescendants [DecidableEq V]
    (hG : IsAcyclicDigraph G) (v : V) : IsAncestral G (insert v (nonDescendants G v)) := by
  refine isAncestral_iff_forall_adj.2 fun u w huw hw => ?_
  rcases mem_insert.1 hw with rfl | hw'
  · exact mem_insert_of_mem (mem_nonDescendants.2 (hG.not_reflTransGen_of_adj huw))
  · exact mem_insert_of_mem (isAncestral_iff_forall_adj.1 (isAncestral_nonDescendants v) huw hw')

/-- **Finite topological ordering.** A digraph on finite `V` is acyclic if and only if there is an
enumeration `e : Fin (Fintype.card V) ≃ V` placing every parent strictly before its child. -/
theorem isAcyclicDigraph_iff_exists_topologicalEquiv :
    IsAcyclicDigraph G ↔
      ∃ e : Fin (Fintype.card V) ≃ V, ∀ ⦃i j⦄, G.Adj (e i) (e j) → i < j := by
  constructor
  · intro hG; obtain ⟨lo, hlo⟩ := hG.exists_linearOrder; let _ : LinearOrder V := lo
    let iso : Fin (Fintype.card V) ≃o V := monoEquivOfFin V rfl
    exact ⟨iso.toEquiv, fun _ _ hij => iso.lt_iff_lt.1 (hlo hij)⟩
  · rintro ⟨e, he⟩; exact isAcyclicDigraph_of_lt e.symm fun _ _ h => he (by simpa using h)

end Families

/-! ### Recursive DAG factorization and the directed local Markov property -/

section FactorizationBasic
variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  {G H : Digraph V} {p : (∀ v, X v) → ℝ≥0}

/-- A law `p` *factorizes recursively* according to `G` when `p x = ∏ v, k v x` for kernels
`k v` depending on `{v} ∪ parents G v` with `∑ a, k v (Function.update x v a) = 1`. -/
def DagFactorizes (G : Digraph V) [DecidableRel G.Adj] (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∃ k : V → (∀ v, X v) → ℝ≥0, (∀ v, DependsOn (k v) (insert v (parents G v) : Set V)) ∧
    (∀ v x, ∑ a : X v, k v (Function.update x v a) = 1) ∧ ∀ x, p x = ∏ v, k v x
theorem dagFactorizes_def [DecidableRel G.Adj] : DagFactorizes G p ↔
    ∃ k : V → (∀ v, X v) → ℝ≥0, (∀ v, DependsOn (k v) (insert v (parents G v) : Set V)) ∧
      (∀ v x, ∑ a : X v, k v (Function.update x v a) = 1) ∧ ∀ x, p x = ∏ v, k v x := Iff.rfl
/-- Recursive factorization is monotone under adding arrows to the digraph. -/
theorem DagFactorizes.mono [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hp : DagFactorizes G p) (hGH : G ≤ H) : DagFactorizes H p := by
  rcases hp with ⟨k, hk_dep, hk_sum, hk_prod⟩
  refine ⟨k, fun v => (hk_dep v).mono fun u hu => ?_, hk_sum, hk_prod⟩
  rcases Set.mem_insert_iff.1 hu with rfl | hu'
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (mem_coe.2 (mem_parents.2 (hGH (mem_parents.1 (mem_coe.1 hu')))))

private theorem sum_filter_agree_compl_eq_sum_erase [∀ v, DecidableEq (X v)]
    {B : Finset V} {v₀ : V} (hv₀ : v₀ ∈ B) (f : (∀ v, X v) → ℝ≥0) (x : ∀ v, X v) :
    ∑ y ∈ univ.filter (fun y : ∀ v, X v => ∀ u ∉ B, y u = x u), f y =
      ∑ z ∈ univ.filter (fun z : ∀ v, X v => ∀ u ∉ B.erase v₀, z u = x u),
        ∑ a : X v₀, f (Function.update z v₀ a) := by
  rw [← sum_product']
  refine sum_nbij' (fun y => (Function.update y v₀ (x v₀), y v₀))
    (fun za => Function.update za.fst v₀ za.snd) ?_ ?_ (fun _ _ => by simp) ?_ (fun _ _ => by simp)
  · intro y hy; simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hy ⊢
    intro u hu; rcases eq_or_ne u v₀ with rfl | huv
    · exact Function.update_self u (x u) y
    · rw [Function.update_of_ne huv]; exact hy u fun huB => hu (mem_erase.2 ⟨huv, huB⟩)
  · rintro ⟨z, a⟩ hza; simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hza ⊢
    intro u huB; have huv : u ≠ v₀ := fun h => huB (h ▸ hv₀)
    rw [Function.update_of_ne huv]; exact hza u fun h => huB (mem_of_mem_erase h)
  · rintro ⟨z, a⟩ hza; simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hza
    refine Prod.ext ?_ (Function.update_self v₀ a z)
    rw [Function.update_idem, ← hza v₀ (notMem_erase v₀ B), Function.update_eq_self]

private theorem sum_update_prod_kernels_sink [DecidableRel G.Adj] {k : V → (∀ v, X v) → ℝ≥0}
    (hk_dep : ∀ v, DependsOn (k v) (insert v (parents G v) : Set V))
    (hk_sum : ∀ v x, ∑ a : X v, k v (Function.update x v a) = 1) {S : Finset V} {v₀ : V}
    (hv₀S : v₀ ∈ S) (hnochild : ∀ w ∈ S.erase v₀, v₀ ∉ insert w (parents G w)) (z : ∀ v, X v) :
    ∑ a : X v₀, ∏ v ∈ S, k v (Function.update z v₀ a) = ∏ w ∈ S.erase v₀, k w z := by
  have hprod : ∀ a : X v₀, ∏ v ∈ S, k v (Function.update z v₀ a) =
      k v₀ (Function.update z v₀ a) * ∏ w ∈ S.erase v₀, k w z := fun a => by
    rw [← mul_prod_erase S _ hv₀S]; congr 1
    refine prod_congr rfl fun w hw => hk_dep w fun u hu =>
      Function.update_of_ne (fun h => hnochild w hw (by simpa [h] using hu)) a z
  simp_rw [hprod, ← sum_mul, hk_sum v₀ z, one_mul]

private theorem sum_prod_kernels_of_isAncestral [∀ v, DecidableEq (X v)] [DecidableRel G.Adj]
    (hG : IsAcyclicDigraph G) {k : V → (∀ v, X v) → ℝ≥0}
    (hk_dep : ∀ v, DependsOn (k v) (insert v (parents G v) : Set V))
    (hk_sum : ∀ v x, ∑ a : X v, k v (Function.update x v a) = 1)
    {A : Finset V} (hA : IsAncestral G A) :
    ∀ n : ℕ, ∀ S : Finset V, A ⊆ S → #(S \ A) = n → ∀ x : ∀ v, X v,
      ∑ y ∈ univ.filter (fun y : ∀ v, X v => ∀ u ∉ S \ A, y u = x u), ∏ v ∈ S, k v y =
        ∏ v ∈ A, k v x := by
  intro n; induction n with
  | zero =>
    intro S hAS hcard x
    have hSA : S = A := Subset.antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hcard)) hAS
    subst hSA; simp [← funext_iff, filter_eq']
  | succ n ih =>
    intro S hAS hcard x
    obtain ⟨v₀, hv₀, hsink⟩ := hG.exists_sink (card_pos.1 (by omega : 0 < #(S \ A)))
    have hv₀S : v₀ ∈ S := (mem_sdiff.1 hv₀).1; have hv₀A : v₀ ∉ A := (mem_sdiff.1 hv₀).2
    have hnochild : ∀ w ∈ S.erase v₀, v₀ ∉ insert w (parents G w) := fun w hw hmem => by
      rcases mem_insert.1 hmem with rfl | hpar
      · exact (mem_erase.1 hw).1 rfl
      · by_cases hwA : w ∈ A
        · exact hv₀A (isAncestral_iff_forall_adj.1 hA (mem_parents.1 hpar) hwA)
        · exact hsink w (mem_sdiff.2 ⟨mem_of_mem_erase hw, hwA⟩) (mem_parents.1 hpar)
    have herase : (S \ A).erase v₀ = S.erase v₀ \ A := by
      ext u; simp only [mem_erase, mem_sdiff]; tauto
    rw [sum_filter_agree_compl_eq_sum_erase hv₀]
    simp_rw [sum_update_prod_kernels_sink hk_dep hk_sum hv₀S hnochild]
    rw [herase]
    exact ih (S.erase v₀) (subset_erase.2 ⟨hAS, hv₀A⟩)
      (by rw [← herase, card_erase_of_mem hv₀, hcard]; rfl) x

/-- A recursively factorizing law on an acyclic digraph over a nonempty space has mass `1`. -/
theorem DagFactorizes.sum_eq_one [DecidableRel G.Adj] [Nonempty (∀ v, X v)]
    (hG : IsAcyclicDigraph G) (hp : DagFactorizes G p) : ∑ x, p x = 1 := by
  classical
  rcases hp with ⟨k, hk_dep, hk_sum, hk_prod⟩; obtain ⟨x₀⟩ := ‹Nonempty (∀ v, X v)›
  have h := sum_prod_kernels_of_isAncestral hG hk_dep hk_sum isAncestral_empty
    #(univ \ ∅) univ (empty_subset univ) rfl x₀
  simp_rw [hk_prod]; simpa using h
end FactorizationBasic

section Factorization
variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {G : Digraph V} {p : (∀ v, X v) → ℝ≥0}

/-- The *directed local Markov property*: every vertex is conditionally independent of its
non-descendants other than its parents, given its parents. -/
def IsDirectedLocalMarkov (G : Digraph V) [DecidableRel G.Adj] (p : (∀ v, X v) → ℝ≥0) : Prop :=
  ∀ v, CondIndep p {v} (nonDescendants G v \ parents G v) (parents G v)
theorem isDirectedLocalMarkov_def [DecidableRel G.Adj] : IsDirectedLocalMarkov G p ↔
    ∀ v, CondIndep p {v} (nonDescendants G v \ parents G v) (parents G v) := Iff.rfl
theorem isDirectedLocalMarkov_smul_iff [DecidableRel G.Adj] {c : ℝ≥0} (hc : c ≠ 0) :
    IsDirectedLocalMarkov G (c • p) ↔ IsDirectedLocalMarkov G p :=
  forall_congr' fun _ => condIndep_smul_iff hc

/-- **Ancestral marginalization formula.** For a recursively factorizing law `p x = ∏ v, k v x`
on an acyclic digraph `G`, the margin of `p` on any ancestral set `A` is `∏ v ∈ A, k v x`. -/
theorem margin_eq_prod_of_isAncestral [DecidableRel G.Adj] (hG : IsAcyclicDigraph G)
    {k : V → (∀ v, X v) → ℝ≥0}
    (hk_dep : ∀ v, DependsOn (k v) (insert v (parents G v) : Set V))
    (hk_sum : ∀ v x, ∑ a : X v, k v (Function.update x v a) = 1)
    (hp : ∀ x, p x = ∏ v, k v x) {A : Finset V} (hA : IsAncestral G A) (x : ∀ v, X v) :
    margin p A x = ∏ v ∈ A, k v x := by
  have h := sum_prod_kernels_of_isAncestral hG hk_dep hk_sum hA #(univ \ A) univ (subset_univ A)
    rfl x
  rw [margin_def]; simp_rw [hp]; convert h using 2; ext y; simp

/-- **Evans, Proposition 6.4.** For an acyclic digraph `G` and an ancestral set `A`, the marginal
law on `∀ v : A, X v` of a recursively factorizing law recursively factorizes according to the
induced digraph `induceDigraph G A`. -/
theorem DagFactorizes.margin_induce_of_isAncestral [DecidableRel G.Adj] [Nonempty (∀ v, X v)]
    (hG : IsAcyclicDigraph G) (hp : DagFactorizes G p) {A : Finset V} (hA : IsAncestral G A) :
    DagFactorizes (induceDigraph G A) (X := fun v : A => X v.val)
      (fun xA => ∑ y ∈ univ.filter (fun y : ∀ v, X v => ∀ v : A, y v.val = xA v), p y) := by
  rcases hp with ⟨k, hk_dep, hk_sum, hk_prod⟩; obtain ⟨x₀⟩ := ‹Nonempty (∀ v, X v)›
  let extCfg : (∀ v : A, X v.val) → ∀ v, X v :=
    fun xA v => if hv : v ∈ A then xA ⟨v, hv⟩ else x₀ v
  have hext_upd : ∀ (xA : ∀ v : A, X v.val) (v : A) (a : X v.val),
      extCfg (Function.update xA v a) = Function.update (extCfg xA) v.val a := by
    intro xA v a; funext w; by_cases hw : w ∈ A
    · by_cases hwv : w = v.val
      · subst hwv; simp [extCfg, hw]
      · simp [extCfg, hw, hwv, show (⟨w, hw⟩ : A) ≠ v from fun h => hwv (congrArg Subtype.val h)]
    · simp [extCfg, hw, show w ≠ v.val from fun h => hw (h ▸ v.property)]
  refine ⟨fun v xA => k v.val (extCfg xA), fun v xA yA hxy => ?_,
    fun v xA => by simp_rw [hext_upd]; exact hk_sum v.val (extCfg xA), fun xA => ?_⟩
  · refine hk_dep v.val fun u hu => ?_
    rcases Set.mem_insert_iff.1 hu with rfl | hu'
    · simp only [extCfg, v.property, ↓reduceDIte]; exact hxy v (Set.mem_insert _ _)
    · have huv : G.Adj u v.val := mem_parents.1 (mem_coe.1 hu')
      have huA : u ∈ A := isAncestral_iff_forall_adj.1 hA huv v.property
      simp only [extCfg, huA, ↓reduceDIte]
      exact hxy ⟨u, huA⟩ (Set.mem_insert_of_mem _ (mem_coe.2 (mem_parents.2 huv)))
  · dsimp only
    rw [show (univ.filter fun y : ∀ v, X v => ∀ v : A, y v.val = xA v) =
        univ.filter (fun y : ∀ v, X v => ∀ v ∈ A, y v = extCfg xA v) by
        ext y; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h v hv => by simp [extCfg, hv, h ⟨v, hv⟩],
          fun h v => by simpa [extCfg, v.property] using h v.val v.property⟩,
      ← margin_def, margin_eq_prod_of_isAncestral hG hk_dep hk_sum hk_prod hA,
      ← prod_coe_sort A (fun v => k v (extCfg xA))]

/-- On an acyclic digraph, `margin p (insert v (nonDescendants G v)) x` splits as
`k v x * margin p (nonDescendants G v) x`. -/
theorem margin_insert_nonDescendants_eq_mul [DecidableRel G.Adj] (hG : IsAcyclicDigraph G)
    {k : V → (∀ v, X v) → ℝ≥0}
    (hk_dep : ∀ v, DependsOn (k v) (insert v (parents G v) : Set V))
    (hk_sum : ∀ v x, ∑ a : X v, k v (Function.update x v a) = 1)
    (hp : ∀ x, p x = ∏ v, k v x) (v : V) (x : ∀ w, X w) :
    margin p (insert v (nonDescendants G v)) x = k v x * margin p (nonDescendants G v) x := by
  rw [margin_eq_prod_of_isAncestral hG hk_dep hk_sum hp (hG.isAncestral_insert_nonDescendants v) x,
    margin_eq_prod_of_isAncestral hG hk_dep hk_sum hp (isAncestral_nonDescendants v) x,
    prod_insert self_notMem_nonDescendants]

/-- On an acyclic digraph, each kernel `k v` satisfies `p(x_{v, pa(v)}) = k v x * p(x_{pa(v)})`. -/
theorem margin_insert_parents_eq_mul [DecidableRel G.Adj] (hG : IsAcyclicDigraph G)
    {k : V → (∀ v, X v) → ℝ≥0}
    (hk_dep : ∀ v, DependsOn (k v) (insert v (parents G v) : Set V))
    (hk_sum : ∀ v x, ∑ a : X v, k v (Function.update x v a) = 1)
    (hp : ∀ x, p x = ∏ v, k v x) (v : V) (x : ∀ w, X w) :
    margin p (insert v (parents G v)) x = k v x * margin p (parents G v) x := by
  set D := nonDescendants G v \ parents G v
  have hP : parents G v ⊆ nonDescendants G v := hG.parents_subset_nonDescendants v
  have hI : insert v (nonDescendants G v) \ D = insert v (parents G v) := by
    ext u; simp only [D, mem_sdiff, mem_insert]
    have hvN := self_notMem_nonDescendants (G := G) (v := v)
    exact ⟨fun ⟨h, huD⟩ => h.elim Or.inl (fun huN => Or.inr (by tauto)),
      fun h => h.elim (fun h => ⟨Or.inl h, fun hd => hvN (h ▸ hd.1)⟩)
        (fun huP => ⟨Or.inr (hP huP), fun hd => hd.2 huP⟩)⟩
  rw [← hI, ← sum_margin_eq_margin_sdiff (sdiff_subset.trans (subset_insert _ _)) x,
    sum_congr rfl fun y hy => by
      rw [margin_insert_nonDescendants_eq_mul hG hk_dep hk_sum hp v y,
        hk_dep v fun u hu => (mem_filter.1 hy).2 u fun huD => by
          rcases Set.mem_insert_iff.1 hu with rfl | huP
          · exact self_notMem_nonDescendants (mem_sdiff.1 huD).1
          · exact (mem_sdiff.1 huD).2 (mem_coe.1 huP)],
    ← mul_sum, sum_margin_eq_margin_sdiff sdiff_subset x, Finset.sdiff_sdiff_eq_self hP]

/-- **Factorization implies directed local Markov.** Every law that recursively factorizes
according to an acyclic digraph `G` satisfies the directed local Markov property for `G`. -/
theorem DagFactorizes.isDirectedLocalMarkov [DecidableRel G.Adj] (hG : IsAcyclicDigraph G)
    (hp : DagFactorizes G p) : IsDirectedLocalMarkov G p := by
  rcases hp with ⟨k, hk_dep, hk_sum, hk_prod⟩; intro v; refine condIndep_iff.2 fun x => ?_
  have hS₁ : nonDescendants G v \ parents G v ∪ parents G v = nonDescendants G v :=
    sdiff_union_of_subset (hG.parents_subset_nonDescendants v)
  have hS₂ : {v} ∪ (nonDescendants G v \ parents G v) ∪ parents G v =
      insert v (nonDescendants G v) := by rw [union_assoc, hS₁, singleton_union]
  rw [hS₁, hS₂, singleton_union,
    margin_insert_nonDescendants_eq_mul hG hk_dep hk_sum hk_prod v x,
    margin_insert_parents_eq_mul hG hk_dep hk_sum hk_prod v x]; ring

private theorem sum_margin_insert_update_eq {S : Finset V} {v : V} (hv : v ∉ S)
    (p : (∀ w, X w) → ℝ≥0) (x : ∀ w, X w) :
    ∑ a : X v, margin p (insert v S) (Function.update x v a) = margin p S x := by
  have hsdiff : insert v S \ {v} = S := by
    ext u; simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne, fun hu => ⟨Or.inr hu, fun h => hv (h ▸ hu)⟩⟩
  rw [← hsdiff, ← sum_margin_eq_margin_sdiff (singleton_subset_iff.2 (mem_insert_self v S)) x,
    sum_filter_agree_compl_eq_sum_erase (mem_singleton_self v)]
  simp [hsdiff, ← funext_iff, filter_eq']

private theorem prefix_subset_nonDescendants {e : Fin (Fintype.card V) ≃ V}
    (he : ∀ ⦃i j⦄, G.Adj (e i) (e j) → i < j) {m : ℕ} (hm : m < Fintype.card V) :
    (univ.filter fun u : V => (e.symm u : ℕ) < m) ⊆ nonDescendants G (e ⟨m, hm⟩) := by
  intro u hu; have hlt : (e.symm u : ℕ) < m := (mem_filter.1 hu).2
  refine mem_nonDescendants.2 fun hvu => ?_
  have hle : ∀ ⦃a b⦄, ReflTransGen G.Adj a b → (e.symm a : ℕ) ≤ e.symm b := fun a b hab => by
    induction hab with
    | refl => exact le_rfl | tail _ h ih => exact le_trans ih (le_of_lt (he (by simpa using h)))
  have h := hle hvu; simp only [Equiv.symm_apply_apply] at h; omega

private theorem margin_prefix_eq_prod_kernels [DecidableRel G.Adj]
    (hp : ∑ x, p x = 1) (hloc : IsDirectedLocalMarkov G p)
    {e : Fin (Fintype.card V) ≃ V} (he : ∀ ⦃i j⦄, G.Adj (e i) (e j) → i < j)
    (k : V → (∀ v, X v) → ℝ≥0)
    (hk_pos : ∀ v x, margin p (parents G v) x ≠ 0 →
      k v x = margin p (insert v (parents G v)) x / margin p (parents G v) x) :
    ∀ m : ℕ, m ≤ Fintype.card V → ∀ x : ∀ v, X v,
      margin p (univ.filter fun u => (e.symm u : ℕ) < m) x =
        ∏ v ∈ univ.filter (fun u => (e.symm u : ℕ) < m), k v x := by
  intro m; induction m with
  | zero => intro _ x; simp [hp]
  | succ m ih =>
    intro hm x
    set S : Finset V := univ.filter fun u => (e.symm u : ℕ) < m; set v : V := e ⟨m, hm⟩
    have hsucc : (univ.filter fun u => (e.symm u : ℕ) < m + 1) = insert v S := by
      ext u; simp only [S, v, mem_filter, mem_univ, true_and, mem_insert]
      rw [Nat.lt_succ_iff_lt_or_eq, or_comm]
      exact or_congr_left ⟨fun h => by apply e.symm.injective; ext; simpa using h,
        fun h => by rw [h, Equiv.symm_apply_apply]⟩
    have hparS : parents G v ⊆ S := fun u hu =>
      mem_filter.2 ⟨mem_univ _, he (by simpa [v] using mem_parents.1 hu : G.Adj (e (e.symm u)) _)⟩
    have hci_x := condIndep_iff.1 ((hloc v).mono_right
      (sdiff_subset_sdiff (prefix_subset_nonDescendants he hm) Subset.rfl)) x
    rw [union_assoc, sdiff_union_of_subset hparS, singleton_union, singleton_union] at hci_x
    rw [hsucc, prod_insert (by simp [S, v]), ← ih (Nat.le_of_succ_le hm) x]
    rcases eq_or_ne (margin p (parents G v) x) 0 with h0 | h0
    · rw [margin_eq_zero_of_subset hparS h0,
        margin_eq_zero_of_subset (hparS.trans (subset_insert v S)) h0, mul_zero]
    · rw [hk_pos v x h0, div_mul_eq_mul_div, ← hci_x, mul_div_cancel_left₀ _ h0]

/-- **Directed local Markov implies factorization.** On an acyclic digraph, any probability law
(`∑ x, p x = 1`) satisfying the directed local Markov property factorizes recursively. No
positivity is assumed. -/
theorem IsDirectedLocalMarkov.dagFactorizes [DecidableRel G.Adj] (hG : IsAcyclicDigraph G)
    (hp : ∑ x, p x = 1) (hloc : IsDirectedLocalMarkov G p) : DagFactorizes G p := by
  have hne : Nonempty (∀ v, X v) := by
    by_contra h; have : IsEmpty (∀ v, X v) := not_nonempty_iff.1 h; simp at hp
  obtain ⟨x₀⟩ := hne; obtain ⟨e, he⟩ := isAcyclicDigraph_iff_exists_topologicalEquiv.1 hG
  let k : V → (∀ v, X v) → ℝ≥0 := fun v x =>
    if margin p (parents G v) x = 0 then (if x v = x₀ v then 1 else 0)
    else margin p (insert v (parents G v)) x / margin p (parents G v) x
  refine ⟨k, fun v x y hxy => ?_, fun v x => ?_, fun x => ?_⟩
  · have hpar := dependsOn_margin (p := p) (A := parents G v)
      fun u hu => hxy u (Set.mem_insert_of_mem v hu)
    have hins := dependsOn_margin (p := p) (A := insert v (parents G v))
      fun u hu => hxy u (by simpa using hu)
    simp only [k, hpar, hins, hxy v (Set.mem_insert v _)]
  · have hvpar : v ∉ parents G v := hG.notMem_parents_self v
    have hupd : ∀ a : X v, margin p (parents G v) (Function.update x v a) =
        margin p (parents G v) x := fun a => margin_update_of_notMem hvpar a
    by_cases h0 : margin p (parents G v) x = 0
    · simp [k, hupd, h0]
    · simp only [k, hupd, h0, ↓reduceIte, div_eq_mul_inv, ← sum_mul,
        sum_margin_insert_update_eq hvpar p x, mul_inv_cancel₀ h0]
  · have hfull := margin_prefix_eq_prod_kernels hp hloc he k
      (fun v y hy => by simp [k, hy]) (Fintype.card V) le_rfl x
    rwa [show (univ.filter fun u : V => (e.symm u : ℕ) < Fintype.card V) = univ by ext u; simp,
      margin_univ] at hfull

/-- For an acyclic digraph and probability law (`∑ x, p x = 1`), recursive factorization and the
directed local Markov property are equivalent, without positivity. -/
theorem dagFactorizes_iff_isDirectedLocalMarkov [DecidableRel G.Adj]
    (hG : IsAcyclicDigraph G) (hp : ∑ x, p x = 1) :
    DagFactorizes G p ↔ IsDirectedLocalMarkov G p :=
  ⟨fun h => h.isDirectedLocalMarkov hG, fun h => h.dagFactorizes hG hp⟩

/-- Over a nonempty configuration space and an acyclic digraph, recursive factorization is
equivalent to total mass `1` and the directed local Markov property. -/
theorem dagFactorizes_iff_sum_eq_one_and_isDirectedLocalMarkov [DecidableRel G.Adj]
    [Nonempty (∀ v, X v)] (hG : IsAcyclicDigraph G) :
    DagFactorizes G p ↔ ∑ x, p x = 1 ∧ IsDirectedLocalMarkov G p :=
  ⟨fun h => ⟨h.sum_eq_one hG, h.isDirectedLocalMarkov hG⟩,
    fun ⟨hsum, hloc⟩ => hloc.dagFactorizes hG hsum⟩

/-! ### Edgeless digraph and mutual independence -/

theorem isDirectedLocalMarkov_bot_iff :
    IsDirectedLocalMarkov (⊥ : Digraph V) p ↔ ∀ v, CondIndep p {v} (univ.erase v) ∅ := by
  simp [isDirectedLocalMarkov_def]
/-- On `⊥`, directed local Markov is equivalent to mutual independence of disjoint blocks. -/
theorem isDirectedLocalMarkov_bot_iff_forall_disjoint :
    IsDirectedLocalMarkov (⊥ : Digraph V) p ↔
      ∀ A B : Finset V, Disjoint A B → CondIndep p A B ∅ := by
  constructor
  · intro hloc A B hAB
    rcases eq_or_ne (∑ x, p x) 0 with h0 | hc
    · exact condIndep_iff.2 fun x => by
        simp [margin_def, fun y => (sum_eq_zero_iff.1 h0) y (mem_univ y)]
    · set q : (∀ v, X v) → ℝ≥0 := (∑ x, p x)⁻¹ • p
      have hqsum : ∑ x, q x = 1 := by simp [q, ← mul_sum, inv_mul_cancel₀ hc]
      obtain ⟨k, hk_dep, _, hq_prod⟩ :=
        ((isDirectedLocalMarkov_smul_iff (inv_ne_zero hc)).2 hloc).dagFactorizes
          isAcyclicDigraph_bot hqsum
      have hdep : ∀ S : Finset V,
          DependsOn (fun x => ∏ v ∈ S, k v x) ((S : Set V) ∪ ((∅ : Finset V) : Set V)) :=
        fun S x y hxy => prod_congr rfl fun v hv => hk_dep v fun u hu =>
          hxy u (Set.mem_union_left _ (mem_coe.2 ((by simpa using hu : u = v) ▸ hv)))
      have hq_ci : CondIndep q A Aᶜ ∅ :=
        condIndep_of_eq_mul (X := X) (p := q) (A := A) (B := Aᶜ) (S := ∅) (by simp)
          (hdep A) (hdep Aᶜ) (fun x => by rw [hq_prod x, ← prod_mul_prod_compl A])
      exact (condIndep_smul_iff (inv_ne_zero hc)).1
        (hq_ci.mono_right (subset_compl_iff_disjoint_left.2 hAB))
  · intro h; exact isDirectedLocalMarkov_bot_iff.2 fun v => h {v} (univ.erase v) (by simp)
/-- On `⊥`, a probability law factorizes recursively iff it is the product of its 1-margins. -/
theorem dagFactorizes_bot_iff_prod_margin (hp : ∑ x, p x = 1) :
    DagFactorizes (⊥ : Digraph V) p ↔ ∀ x, p x = ∏ v, margin p {v} x := by
  constructor
  · rintro ⟨k, hk_dep, hk_sum, hk_prod⟩ x
    have hm : ∀ v, margin p {v} x = k v x := fun v => by
      simpa [hp] using margin_insert_parents_eq_mul isAcyclicDigraph_bot hk_dep hk_sum hk_prod v x
    simp_rw [hm]; exact hk_prod x
  · intro hprod
    refine ⟨fun v x => margin p {v} x, fun v => by simpa using dependsOn_margin (p := p) (A := {v}),
      fun v x => by simpa [hp] using sum_margin_insert_update_eq (S := ∅) (notMem_empty v) p x,
      hprod⟩
/-- On `⊥`, a probability law factorizes recursively iff all disjoint blocks are independent. -/
theorem dagFactorizes_bot_iff_forall_disjoint (hp : ∑ x, p x = 1) :
    DagFactorizes (⊥ : Digraph V) p ↔ ∀ A B : Finset V, Disjoint A B → CondIndep p A B ∅ := by
  rw [dagFactorizes_iff_isDirectedLocalMarkov isAcyclicDigraph_bot hp,
    isDirectedLocalMarkov_bot_iff_forall_disjoint]
end Factorization

/-! ### Concrete checks and sharpness counterexamples -/

section Examples

private def pair2 (a b : Bool) : Fin 2 → Bool | 0 => a | 1 => b
private def triple3 (a b c : Bool) : Fin 3 → Bool | 0 => a | 1 => b | 2 => c
private theorem prod_fin2 (f : Fin 2 → ℝ≥0) : ∏ i : Fin 2, f i = f 0 * f 1 := by
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, prod_pair (by decide)]
private theorem prod_fin3 (f : Fin 3 → ℝ≥0) : ∏ i : Fin 3, f i = f 0 * f 1 * f 2 := by
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide, prod_insert (by decide),
    prod_pair (by decide), mul_assoc]
private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ≥0) :
    ∑ x : Fin 2 → Bool, f x = f (pair2 false false) + f (pair2 false true) +
      f (pair2 true false) + f (pair2 true true) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun ab => pair2 ab.fst ab.snd, fun x => (x 0, x 1), fun ⟨_, _⟩ => rfl,
     fun x => funext fun i => by match i with | 0 | 1 => rfl⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring
private theorem sum_fin3_bool (f : (Fin 3 → Bool) → ℝ≥0) :
    ∑ x : Fin 3 → Bool, f x =
      (f (triple3 false false false) + f (triple3 false false true) +
       f (triple3 false true false) + f (triple3 false true true)) +
      (f (triple3 true false false) + f (triple3 true false true) +
       f (triple3 true true false) + f (triple3 true true true)) := by
  let e : Bool × (Bool × Bool) ≃ (Fin 3 → Bool) :=
    ⟨fun abc => triple3 abc.fst abc.snd.fst abc.snd.snd, fun x => (x 0, x 1, x 2),
     fun ⟨_, _, _⟩ => rfl, fun x => funext fun i => by match i with | 0 | 1 | 2 => rfl⟩
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring

private abbrev chainDigraph : Digraph (Fin 3) :=
  Digraph.mk' fun u v => (u == 0 && v == 1) || (u == 1 && v == 2)

/-- Check on the chain `0 → 1 → 2`: acyclicity, parents, descendants, ancestors, and local Markov
reducing to `{2} ⊥ {0} | {1}`. -/
example {X : Fin 3 → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    (p : (∀ v, X v) → ℝ≥0) :
    IsAcyclicDigraph chainDigraph ∧ parents chainDigraph 2 = {1} ∧
    descendants chainDigraph 0 = univ ∧ ancestors chainDigraph {2} = univ ∧
    (IsDirectedLocalMarkov chainDigraph p ↔ CondIndep p {2} {0} {1}) := by
  have hac : IsAcyclicDigraph chainDigraph := isAcyclicDigraph_of_lt id fun u v h => by
    match u, v with | 0, 1 | 1, 2 => decide | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, _ => cases h
  have hp0 : parents chainDigraph 0 = ∅ := by decide
  have hp1 : parents chainDigraph 1 = {0} := by decide
  have hp2 : parents chainDigraph 2 = {1} := by decide
  have hd0 : descendants chainDigraph 0 = univ := by
    ext w; match w with
    | 0 => exact ⟨fun _ => mem_univ _, fun _ => self_mem_descendants⟩
    | 1 => exact ⟨fun _ => mem_univ _, fun _ => mem_descendants.2 (.single (by decide))⟩
    | 2 => exact ⟨fun _ => mem_univ _, fun _ =>
        mem_descendants.2 ((ReflTransGen.single (by decide : chainDigraph.Adj 0 1)).tail
          (by decide))⟩
  have hd1 : descendants chainDigraph 1 = {1, 2} := by
    ext w; match w with
    | 0 => exact ⟨fun h => absurd h (notMem_descendants_of_forall_not_adj (by decide) fun u h' => by
        match u with | 0 | 1 | 2 => cases h'), by decide⟩
    | 1 => exact ⟨fun _ => by decide, fun _ => self_mem_descendants⟩
    | 2 => exact ⟨fun _ => by decide, fun _ => mem_descendants.2 (.single (by decide))⟩
  have hd2 : descendants chainDigraph 2 = {2} :=
    descendants_eq_singleton_of_forall_not_adj fun w h => by match w with | 0 | 1 | 2 => cases h
  have ha2 : ancestors chainDigraph {2} = univ := by
    ext u; rw [mem_ancestors_singleton_iff_mem_descendants]
    match u with | 0 => simp [hd0] | 1 => simp [hd1] | 2 => simp [hd2]
  have hnd2 : nonDescendants chainDigraph 2 \ parents chainDigraph 2 = {0} := by
    rw [nonDescendants, hd2, hp2]; decide
  refine ⟨hac, hp2, hd0, ha2, ⟨fun h => by have := h 2; rwa [hnd2, hp2] at this, fun h v => ?_⟩⟩
  match v with
  | 0 => rw [show nonDescendants chainDigraph 0 \ parents chainDigraph 0 = ∅ by
      rw [nonDescendants, hd0, hp0]; decide]; exact condIndep_empty_right
  | 1 => rw [show nonDescendants chainDigraph 1 \ parents chainDigraph 1 = ∅ by
      rw [nonDescendants, hd1, hp1]; decide]; exact condIndep_empty_right
  | 2 => rwa [hnd2, hp2]

private abbrev colliderDigraph : Digraph (Fin 3) :=
  Digraph.mk' fun u v => (u == 0 || u == 1) && v == 2
private def xorLaw : (Fin 3 → Bool) → ℝ≥0 :=
  fun x => if x 2 = xor (x 0) (x 1) then (1 / 4 : ℝ≥0) else 0
private def xorKernel : Fin 3 → (Fin 3 → Bool) → ℝ≥0 :=
  fun v x => if v = 2 then (if x 2 = xor (x 0) (x 1) then 1 else 0) else (1 / 2 : ℝ≥0)

private theorem xorKernel_spec :
    (∀ v, DependsOn (xorKernel v) (insert v (parents colliderDigraph v) : Set (Fin 3))) ∧
    (∀ v x, ∑ a : Bool, xorKernel v (Function.update x v a) = 1) ∧
    ∀ x, xorLaw x = ∏ v, xorKernel v x := by
  have hp2 : parents colliderDigraph 2 = {0, 1} := by decide
  refine ⟨fun v x y hxy => ?_, fun v x => ?_, fun x => ?_⟩
  · match v with
    | 0 | 1 => simp [xorKernel]
    | 2 => simp [xorKernel, hxy 0 (by simp [hp2]), hxy 1 (by simp [hp2]), hxy 2 (by simp [hp2])]
  · match v with
    | 0 | 1 => simp [xorKernel]
    | 2 => simp only [xorKernel, ↓reduceIte, Fintype.sum_bool, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; cases xor (x 0) (x 1) <;> simp
  · rw [prod_fin3]; simp [xorKernel, xorLaw]; split_ifs <;> norm_num

private theorem not_condIndep_xorLaw : ¬CondIndep xorLaw {0} {1} {2} := by
  intro h; have hx := condIndep_iff.1 h (fun _ => false)
  rw [show margin xorLaw {2} (fun _ => false) = (1 / 2 : ℝ≥0) by
        rw [margin_def, sum_filter, sum_fin3_bool]; simp [xorLaw, triple3]; norm_num,
      show margin xorLaw ({0} ∪ {1} ∪ {2}) (fun _ => false) = (1 / 4 : ℝ≥0) by
        rw [show ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = univ by decide, margin_univ]; simp [xorLaw],
      show margin xorLaw ({0} ∪ {2}) (fun _ => false) = (1 / 4 : ℝ≥0) by
        rw [margin_def, sum_filter, sum_fin3_bool]; simp [xorLaw, triple3],
      show margin xorLaw ({1} ∪ {2}) (fun _ => false) = (1 / 4 : ℝ≥0) by
        rw [margin_def, sum_filter, sum_fin3_bool]; simp [xorLaw, triple3]] at hx
  norm_num at hx

/-- Check on the collider `0 → 2 ← 1`: `xorLaw` factorizes recursively (giving `{0} ⊥ {1} | ∅`),
fails `{0} ⊥ {1} | {2}`, and shows sharpness of `IsAncestral` in `margin_eq_prod_of_isAncestral`
at the non-ancestral set `{2}` (`margin xorLaw {2} = 1/2 ≠ 1 = xorKernel 2`). -/
example :
    IsAcyclicDigraph colliderDigraph ∧ DagFactorizes colliderDigraph xorLaw ∧
    CondIndep xorLaw {0} {1} ∅ ∧ ¬CondIndep xorLaw {0} {1} {2} ∧ ¬IsAncestral colliderDigraph {2} ∧
    margin xorLaw {2} (fun _ => false) ≠
      ∏ v ∈ ({2} : Finset (Fin 3)), xorKernel v (fun _ => false) := by
  have hac : IsAcyclicDigraph colliderDigraph := isAcyclicDigraph_of_lt id fun u v h => by
    match u, v with | 0, 2 | 1, 2 => decide | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, _ => cases h
  have hfac : DagFactorizes colliderDigraph xorLaw := ⟨xorKernel, xorKernel_spec⟩
  have hp0 : parents colliderDigraph 0 = ∅ := by decide
  have hd0 : descendants colliderDigraph 0 = {0, 2} := by
    ext w; match w with
    | 0 => exact ⟨fun _ => by decide, fun _ => self_mem_descendants⟩
    | 1 => exact ⟨fun h => absurd h (notMem_descendants_of_forall_not_adj (by decide) fun u h' => by
        match u with | 0 | 1 | 2 => cases h'), by decide⟩
    | 2 => exact ⟨fun _ => by decide, fun _ => mem_descendants.2 (.single (by decide))⟩
  have hloc := hfac.isDirectedLocalMarkov hac 0
  rw [show nonDescendants colliderDigraph 0 \ parents colliderDigraph 0 = {1} by
    rw [nonDescendants, hd0, hp0]; decide, hp0] at hloc
  refine ⟨hac, hfac, hloc, not_condIndep_xorLaw, fun h => ?_, ?_⟩
  · have h0 : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) :=
      isAncestral_iff_forall_adj.1 h (by decide) (mem_singleton_self 2)
    simp at h0
  · rw [show margin xorLaw {2} (fun _ => false) = (1 / 2 : ℝ≥0) by
        rw [margin_def, sum_filter, sum_fin3_bool]; simp [xorLaw, triple3]; norm_num,
      prod_singleton]; simp [xorKernel]

/-- Acyclicity excludes a single looped vertex. -/
example : ¬IsAcyclicDigraph ({ Adj := fun _ _ => True } : Digraph Unit) :=
  fun h => h.not_adj_self () trivial

private abbrev twoCycleDigraph : Digraph (Fin 2) := Digraph.mk' fun u v => u != v
/-- Sharpness of acyclicity in `isAncestral_insert_nonDescendants` and `DagFactorizes.sum_eq_one`:
on `0 ↔ 1`, `insert 0 (nonDescendants G 0)` is not ancestral, and a factorizing law has mass `2`. -/
example :
    ¬IsAcyclicDigraph twoCycleDigraph ∧
    ¬IsAncestral twoCycleDigraph (insert 0 (nonDescendants twoCycleDigraph 0)) ∧
    ∃ p : (Fin 2 → Bool) → ℝ≥0, DagFactorizes twoCycleDigraph p ∧ ∑ x, p x ≠ 1 := by
  have hd0 : descendants twoCycleDigraph 0 = univ := by
    ext w; match w with
    | 0 => exact ⟨fun _ => mem_univ _, fun _ => self_mem_descendants⟩
    | 1 => exact ⟨fun _ => mem_univ _, fun _ => mem_descendants.2 (.single (by decide))⟩
  have hp0 : parents twoCycleDigraph 0 = {1} := by decide
  have hp1 : parents twoCycleDigraph 1 = {0} := by decide
  let p : (Fin 2 → Bool) → ℝ≥0 := fun x => if x 0 = x 1 then 1 else 0
  refine ⟨fun h => h 0 ((TransGen.single (by decide : twoCycleDigraph.Adj 0 1)).tail (by decide)),
    fun h => by
      rw [show nonDescendants twoCycleDigraph 0 = ∅ by simp [nonDescendants, hd0]] at h
      have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
        isAncestral_iff_forall_adj.1 h (by decide : twoCycleDigraph.Adj 1 0) (mem_singleton_self 0)
      simp at h1,
    p, ⟨fun _ => p, fun v x y hxy => by
        simp [p, hxy 0 (by match v with | 0 => simp | 1 => simp [hp1]),
          hxy 1 (by match v with | 0 => simp [hp0] | 1 => simp)],
      fun v x => by match v with
        | 0 => simp only [p, Fintype.sum_bool, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; cases x 1 <;> simp
        | 1 => simp only [p, Fintype.sum_bool, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; cases x 0 <;> simp,
      fun x => by rw [prod_fin2]; by_cases h : x 0 = x 1 <;> simp [p, h]⟩,
    by rw [sum_fin2_bool]; simp [p, pair2]⟩

private abbrev twoLoopDigraph : Digraph (Fin 2) := Digraph.mk' fun u v => u == v
/-- Sharpness of acyclicity in `IsDirectedLocalMarkov.dagFactorizes`: on two looped vertices,
two copies of a fair bit have mass `1` and are directed local Markov, yet do not factorize. -/
example :
    ∃ p : (Fin 2 → Bool) → ℝ≥0,
      ∑ x, p x = 1 ∧ IsDirectedLocalMarkov twoLoopDigraph p ∧ ¬DagFactorizes twoLoopDigraph p := by
  let p : (Fin 2 → Bool) → ℝ≥0 := fun x => if x 0 = x 1 then (1 / 2 : ℝ≥0) else 0
  have hp0 : parents twoLoopDigraph 0 = {0} := by decide
  have hp1 : parents twoLoopDigraph 1 = {1} := by decide
  refine ⟨p, by rw [sum_fin2_bool]; simp [p, pair2]; norm_num, fun v => ?_, ?_⟩
  · rw [show parents twoLoopDigraph v = {v} by match v with | 0 => exact hp0 | 1 => exact hp1]
    exact condIndep_of_subset Subset.rfl
  · rintro ⟨k, hk_dep, _, hk_prod⟩
    have h00 : k 0 (pair2 false false) * k 1 (pair2 false false) = (1 / 2 : ℝ≥0) := by
      have := hk_prod (pair2 false false); rw [prod_fin2] at this; simpa [p, pair2] using this.symm
    have h11 : k 0 (pair2 true true) * k 1 (pair2 true true) = (1 / 2 : ℝ≥0) := by
      have := hk_prod (pair2 true true); rw [prod_fin2] at this; simpa [p, pair2] using this.symm
    have h01 : k 0 (pair2 false true) * k 1 (pair2 false true) = 0 := by
      have := hk_prod (pair2 false true); rw [prod_fin2] at this; simpa [p, pair2] using this.symm
    rw [show k 0 (pair2 false true) = k 0 (pair2 false false) from
          hk_dep 0 fun u hu => by have hu0 : u = 0 := (by simpa [hp0] using hu); subst hu0; rfl,
        show k 1 (pair2 false true) = k 1 (pair2 true true) from
          hk_dep 1 fun u hu => by have hu1 : u = 1 := (by simpa [hp1] using hu); subst hu1; rfl]
      at h01
    rcases mul_eq_zero.1 h01 with h | h
    · rw [h, zero_mul] at h00; norm_num at h00
    · rw [h, mul_zero] at h11; norm_num at h11

private abbrev cyclicColliderDigraph : Digraph (Fin 3) :=
  Digraph.mk' fun u v => (u == 0 && v == 2) || (u == 2 && v == 0) || (u == 1 && v == 2)
/-- Sharpness of acyclicity in `DagFactorizes.isDirectedLocalMarkov`: on `0 ↔ 2`, `1 → 2`,
`xorLaw` has mass `1` and factorizes recursively, yet fails local Markov at `0`. -/
example :
    ∑ x, xorLaw x = 1 ∧ DagFactorizes cyclicColliderDigraph xorLaw ∧
    ¬IsDirectedLocalMarkov cyclicColliderDigraph xorLaw := by
  have hle : colliderDigraph ≤ cyclicColliderDigraph := fun u v h => by
    match u, v with | 0, 2 | 1, 2 => decide | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, _ => cases h
  refine ⟨by rw [sum_fin3_bool]; simp [xorLaw, triple3]; norm_num,
    DagFactorizes.mono ⟨xorKernel, xorKernel_spec⟩ hle, fun hloc => ?_⟩
  have hp0 : parents cyclicColliderDigraph 0 = {2} := by decide
  have hd0 : descendants cyclicColliderDigraph 0 = {0, 2} := by
    ext w; match w with
    | 0 => exact ⟨fun _ => by decide, fun _ => self_mem_descendants⟩
    | 1 => exact ⟨fun h => absurd h (notMem_descendants_of_forall_not_adj (by decide) fun u h' =>
        by match u with | 0 | 1 | 2 => cases h'), by decide⟩
    | 2 => exact ⟨fun _ => by decide, fun _ => mem_descendants.2 (.single (by decide))⟩
  have h0 := hloc 0
  rw [show nonDescendants cyclicColliderDigraph 0 \ parents cyclicColliderDigraph 0 = {1} by
    rw [nonDescendants, hd0, hp0]; decide, hp0] at h0
  exact not_condIndep_xorLaw h0

/-- Sharpness of total mass `1` in `IsDirectedLocalMarkov.dagFactorizes` and `Nonempty` in
`DagFactorizes.sum_eq_one`. -/
example :
    (let p : (Unit → Bool) → ℝ≥0 := fun _ => 1
     IsDirectedLocalMarkov (⊥ : Digraph Unit) p ∧ ¬DagFactorizes (⊥ : Digraph Unit) p) ∧
    (let q : (Unit → Empty) → ℝ≥0 := fun _ => 0
     DagFactorizes (⊥ : Digraph Unit) q ∧ ∑ x : Unit → Empty, q x ≠ 1) := by
  refine ⟨⟨fun _ => by simp, fun hfac => ?_⟩,
    ⟨⟨fun _ _ => 0, fun _ x => (x ()).elim, fun _ x => (x ()).elim, fun x => (x ()).elim⟩, by simp⟩⟩
  have hsum : ∑ _ : Unit → Bool, (1 : ℝ≥0) = 1 := hfac.sum_eq_one isAcyclicDigraph_bot
  rw [← Fintype.sum_equiv (Equiv.funUnique Unit Bool).symm _ _ (fun _ => rfl),
    Fintype.sum_bool] at hsum; norm_num at hsum
end Examples
end TauCeti.GraphicalModel
