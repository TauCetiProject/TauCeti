/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Extension.Linear
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Digraph.Basic
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
import TauCeti.Combinatorics.Quiver.Reachable

/-!
# Acyclic digraphs, parents, ancestors and descendants

A digraph `G : Digraph V`, whose adjacency `G.Adj u v` is read as an arrow `u → v`, is *acyclic*
when no vertex reaches itself by a nonempty directed walk, that is, when `Relation.TransGen G.Adj`
is irreflexive. This excludes loops. Acyclic digraphs are the graphs of directed graphical models,
and this file supplies the order-theoretic facts about them that such models are built on.

For a finite vertex type, the *parents* of a vertex `v` are the vertices with an arrow into `v`,
its *descendants* are the vertices that `v` reaches by a directed walk, and the *ancestors* of a
set `A` are the vertices that reach some vertex of `A`; descendants and ancestors include the
vertex, respectively the set, itself. A set is *ancestral* when it contains the ancestors of its
vertices.

## Main definitions

* `Digraph.IsAcyclic G`: no vertex reaches itself by a nonempty directed walk.
* `Digraph.parents G v`: the vertices `u` with `u → v`.
* `Digraph.descendants G v`: the vertices reachable from `v`, including `v`.
* `Digraph.ancestors G A`: the vertices from which some vertex of `A` is reachable, including `A`.
* `Digraph.IsAncestral G A`: `G.ancestors A = A`.

## Main statements

* `Digraph.isAcyclic_iff_exists_isStrictTotalOrder`: a digraph is acyclic if and only if some
  strict total order on its vertices contains every arrow.
* `Digraph.isAcyclic_iff_exists_equiv_fin`: a digraph on finitely many vertices is acyclic if and
  only if its vertices can be numbered `0, …, n - 1` with every parent numbered before its child.
* `Digraph.isAcyclic_iff_wellFounded`: on finitely many vertices, acyclicity is well-foundedness
  of the arrow relation.
* `Digraph.isAcyclic_iff_quiver_isAcyclic`: acyclicity agrees with acyclicity of the quiver whose
  arrows are those of the digraph, `TauCeti.Quiver.IsAcyclic`.
* `Digraph.IsAcyclic.isAncestral_insert_sdiff_descendants`: in an acyclic digraph, a vertex
  together with its non-descendants is an ancestral set. Acyclicity cannot be dropped: with the
  arrows `u → v` and `v → u` the vertex `u` has no non-descendants, but `v` is an ancestor of `u`.

## References

* Robin Evans, *Graphical Models*, lecture notes, University of Oxford, 2018, Definitions 6.1
  and 6.2, pp. 32–33.
-/

public section

open Relation

namespace Digraph

variable {V : Type*} {G H : Digraph V} {u v w : V}

/-! ### Acyclicity -/

variable (G) in
/-- A digraph is *acyclic* when no vertex reaches itself by a nonempty directed walk. In
particular an acyclic digraph has no loops. -/
def IsAcyclic : Prop :=
  ∀ v, ¬TransGen G.Adj v v

theorem isAcyclic_def : G.IsAcyclic ↔ ∀ v, ¬TransGen G.Adj v v :=
  Iff.rfl

namespace IsAcyclic

/-- In an acyclic digraph there is no arrow back along a directed walk. -/
theorem not_adj_of_reflTransGen (hG : G.IsAcyclic) (h : ReflTransGen G.Adj u v) :
    ¬G.Adj v u :=
  fun h' ↦ hG u (TransGen.tail' h h')

/-- An acyclic digraph has no loops. -/
theorem not_adj_self (hG : G.IsAcyclic) (v : V) : ¬G.Adj v v :=
  hG.not_adj_of_reflTransGen .refl

/-- In an acyclic digraph the arrows go in one direction only. -/
theorem not_adj_of_adj (hG : G.IsAcyclic) (h : G.Adj u v) : ¬G.Adj v u :=
  hG.not_adj_of_reflTransGen (.single h)

/-- The two ends of an arrow of an acyclic digraph are distinct. -/
theorem ne_of_adj (hG : G.IsAcyclic) (h : G.Adj u v) : u ≠ v := by
  rintro rfl
  exact hG.not_adj_self u h

/-- In an acyclic digraph, vertices that reach each other are equal. -/
theorem eq_of_reflTransGen (hG : G.IsAcyclic) (huv : ReflTransGen G.Adj u v)
    (hvu : ReflTransGen G.Adj v u) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.1 huv with h | h
  · exact h.symm
  · exact (hG u (h.trans_left hvu)).elim

/-- A digraph below an acyclic digraph is acyclic. -/
theorem anti (hGH : G ≤ H) (hH : H.IsAcyclic) : G.IsAcyclic :=
  fun v h ↦ hH v (TransGen.mono (fun _ _ ↦ adj_of_le hGH) _ _ h)

/-- Reachability in an acyclic digraph is a partial order. -/
theorem isPartialOrder (hG : G.IsAcyclic) : IsPartialOrder V (ReflTransGen G.Adj) where
  refl _ := .refl
  trans _ _ _ := ReflTransGen.trans
  antisymm _ _ := hG.eq_of_reflTransGen

/-- Reachability by nonempty directed walks in an acyclic digraph is a strict order. -/
theorem isStrictOrder (hG : G.IsAcyclic) : IsStrictOrder V (TransGen G.Adj) where
  irrefl := hG
  trans _ _ _ := TransGen.trans

end IsAcyclic

@[simp]
theorem isAcyclic_bot : (⊥ : Digraph V).IsAcyclic := by
  intro v h
  cases h <;> simp_all

/-- A digraph is acyclic if and only if some strict total order on its vertices contains every
arrow: every parent precedes its child. -/
theorem isAcyclic_iff_exists_isStrictTotalOrder :
    G.IsAcyclic ↔ ∃ r : V → V → Prop, IsStrictTotalOrder V r ∧ ∀ ⦃u v⦄, G.Adj u v → r u v := by
  refine ⟨fun hG ↦ ?_, fun ⟨r, hr, hGr⟩ v h ↦ irrefl_of r v (transGen_minimal hGr _ _ h)⟩
  have := hG.isPartialOrder
  -- Extend reachability to a linear order `s` (Szpilrajn) and take its strict part.
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (ReflTransGen G.Adj)
  refine ⟨fun u v ↦ s u v ∧ u ≠ v,
    { trichotomous := fun u v h₁ h₂ ↦ ?_
      irrefl := fun u h ↦ h.2 rfl
      trans := fun u v w huv hvw ↦ ⟨_root_.trans huv.1 hvw.1, ?_⟩ },
    fun u v h ↦ ⟨hle _ _ (.single h), hG.ne_of_adj h⟩⟩
  · by_contra huv
    rcases total_of s u v with h | h
    · exact h₁ ⟨h, huv⟩
    · exact h₂ ⟨h, Ne.symm huv⟩
  · rintro rfl
    exact huv.2 (antisymm huv.1 hvw.1)

/-- **Topological order.** A digraph on finitely many vertices is acyclic if and only if its
vertices can be numbered `0, …, n - 1` so that every parent is numbered before its child. -/
theorem isAcyclic_iff_exists_equiv_fin [Finite V] :
    G.IsAcyclic ↔ ∃ e : V ≃ Fin (Nat.card V), ∀ ⦃u v⦄, G.Adj u v → e u < e v := by
  refine ⟨fun hG ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · classical
    cases nonempty_fintype V
    obtain ⟨r, hr, hGr⟩ := isAcyclic_iff_exists_isStrictTotalOrder.1 hG
    -- The strict order `<` of `linearOrderOfSTO r` is `r` itself.
    let : LinearOrder V := linearOrderOfSTO r
    let e := (Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm).symm
    exact ⟨e.toEquiv, fun u v h ↦ e.lt_iff_lt.2 (hGr h)⟩
  · intro v hv
    have h := TransGen.lift e (fun _ _ h ↦ he h) _ _ hv
    rw [Function.onFun, transGen_eq_self] at h
    exact lt_irrefl _ h

/-- On finitely many vertices, a digraph is acyclic if and only if its arrow relation is
well-founded: every nonempty set of vertices contains a vertex with no parent in the set. -/
theorem isAcyclic_iff_wellFounded [Finite V] : G.IsAcyclic ↔ WellFounded G.Adj := by
  refine ⟨fun hG ↦ ?_, fun h v hv ↦ (WellFounded.transGen h).irrefl.irrefl v hv⟩
  have := hG.isStrictOrder
  exact Subrelation.wf (fun h ↦ .single h) (Finite.wellFounded_of_trans_of_irrefl (TransGen G.Adj))

/-- A digraph is acyclic if and only if the quiver with one arrow `u ⟶ v` for each arrow
`u → v` of the digraph is acyclic in the sense of `TauCeti.Quiver.IsAcyclic`: every closed path
is trivial. -/
theorem isAcyclic_iff_quiver_isAcyclic :
    G.IsAcyclic ↔ @TauCeti.Quiver.IsAcyclic V ⟨G.AdjHom⟩ := by
  let : Quiver V := ⟨G.AdjHom⟩
  have hreach {a b : V} : Quiver.Reachable a b ↔ ReflTransGen G.Adj a b := by
    rw [Quiver.reachable_iff_reflTransGen]
    exact iff_of_eq (congrArg (ReflTransGen · a b) (funext₂ fun _ _ ↦ propext nonempty_adjHom_iff))
  rw [TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos]
  constructor
  · intro hG a p hp
    cases p with
    | nil => exact lt_irrefl 0 hp
    | cons q e => exact hG.not_adj_of_reflTransGen (hreach.1 q.reachable) e.down
  · intro h a ha
    obtain ⟨b, hab, hba⟩ := TransGen.tail'_iff.1 ha
    obtain ⟨q⟩ := hreach.2 hab
    exact h (q.cons ⟨hba⟩) (by simp)

/-! ### Parents, descendants and ancestors -/

section Finset

variable [Fintype V]

variable (G) in
/-- The parents of `v`: the vertices `u` with an arrow `u → v`. -/
def parents [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (G.Adj · v)

open Classical in
variable (G) in
/-- The descendants of `v`: the vertices `w` reachable from `v` by a directed walk, including `v`
itself. -/
noncomputable def descendants (v : V) : Finset V :=
  Finset.univ.filter (ReflTransGen G.Adj v)

open Classical in
variable (G) in
/-- The ancestors of a set `A` of vertices: the vertices from which some vertex of `A` is
reachable by a directed walk, including the vertices of `A` themselves. -/
noncomputable def ancestors (A : Finset V) : Finset V :=
  Finset.univ.filter fun u ↦ ∃ a ∈ A, ReflTransGen G.Adj u a

@[simp]
theorem mem_parents [DecidableRel G.Adj] : u ∈ G.parents v ↔ G.Adj u v := by
  simp [parents]

@[simp]
theorem mem_descendants : w ∈ G.descendants v ↔ ReflTransGen G.Adj v w := by
  simp [descendants]

@[simp]
theorem mem_ancestors {A : Finset V} : u ∈ G.ancestors A ↔ ∃ a ∈ A, ReflTransGen G.Adj u a := by
  simp [ancestors]

theorem mem_ancestors_singleton : u ∈ G.ancestors {v} ↔ ReflTransGen G.Adj u v := by
  simp

/-- `u` is an ancestor of `v` exactly when `v` is a descendant of `u`. -/
theorem mem_ancestors_singleton_iff_mem_descendants :
    u ∈ G.ancestors {v} ↔ v ∈ G.descendants u := by
  simp

theorem self_mem_descendants (v : V) : v ∈ G.descendants v :=
  mem_descendants.2 .refl

theorem mem_descendants_of_adj (h : G.Adj v w) : w ∈ G.descendants v :=
  mem_descendants.2 (.single h)

theorem subset_ancestors (A : Finset V) : A ⊆ G.ancestors A :=
  fun a ha ↦ mem_ancestors.2 ⟨a, ha, .refl⟩

theorem ancestors_mono : Monotone G.ancestors := by
  intro A B hAB u hu
  obtain ⟨a, ha, hua⟩ := mem_ancestors.1 hu
  exact mem_ancestors.2 ⟨a, hAB ha, hua⟩

@[simp]
theorem ancestors_empty : G.ancestors ∅ = ∅ := by
  ext
  simp

@[simp]
theorem ancestors_ancestors (A : Finset V) : G.ancestors (G.ancestors A) = G.ancestors A := by
  refine le_antisymm (fun u hu ↦ ?_) (subset_ancestors _)
  obtain ⟨b, hb, hub⟩ := mem_ancestors.1 hu
  obtain ⟨a, ha, hba⟩ := mem_ancestors.1 hb
  exact mem_ancestors.2 ⟨a, ha, hub.trans hba⟩

theorem ancestors_union [DecidableEq V] (A B : Finset V) :
    G.ancestors (A ∪ B) = G.ancestors A ∪ G.ancestors B := by
  ext u
  simp only [mem_ancestors, Finset.mem_union, or_and_right, exists_or]

theorem parents_subset_ancestors [DecidableRel G.Adj] (v : V) : G.parents v ⊆ G.ancestors {v} :=
  fun _ hu ↦ mem_ancestors_singleton.2 (.single (mem_parents.1 hu))

/-- A vertex of an acyclic digraph is not its own parent. -/
theorem IsAcyclic.notMem_parents [DecidableRel G.Adj] (hG : G.IsAcyclic) (v : V) :
    v ∉ G.parents v :=
  fun h ↦ hG.not_adj_self v (mem_parents.1 h)

/-- In an acyclic digraph no parent of a vertex is also one of its descendants. -/
theorem IsAcyclic.disjoint_parents_descendants [DecidableRel G.Adj] (hG : G.IsAcyclic) (v : V) :
    Disjoint (G.parents v) (G.descendants v) :=
  Finset.disjoint_left.2 fun _ hu hu' ↦
    hG.not_adj_of_reflTransGen (mem_descendants.1 hu') (mem_parents.1 hu)

/-! ### Ancestral sets -/

variable (G) in
/-- A set of vertices is *ancestral* when it contains the ancestors of its vertices. -/
def IsAncestral (A : Finset V) : Prop :=
  G.ancestors A = A

theorem isAncestral_def {A : Finset V} : G.IsAncestral A ↔ G.ancestors A = A :=
  Iff.rfl

theorem isAncestral_iff_ancestors_subset {A : Finset V} : G.IsAncestral A ↔ G.ancestors A ⊆ A :=
  ⟨le_of_eq, fun h ↦ le_antisymm h (subset_ancestors A)⟩

/-- A set is ancestral exactly when it contains the tail of every arrow whose head it
contains. -/
theorem isAncestral_iff_forall_adj {A : Finset V} :
    G.IsAncestral A ↔ ∀ ⦃u v⦄, G.Adj u v → v ∈ A → u ∈ A := by
  rw [isAncestral_iff_ancestors_subset]
  refine ⟨fun h u v huv hv ↦ h (mem_ancestors.2 ⟨v, hv, .single huv⟩), fun h u hu ↦ ?_⟩
  obtain ⟨a, ha, hua⟩ := mem_ancestors.1 hu
  clear hu
  induction hua using ReflTransGen.head_induction_on with
  | refl => exact ha
  | head huv _ ih => exact h huv ih

theorem isAncestral_ancestors (A : Finset V) : G.IsAncestral (G.ancestors A) :=
  ancestors_ancestors A

@[simp]
theorem isAncestral_empty : G.IsAncestral ∅ :=
  ancestors_empty

@[simp]
theorem isAncestral_univ : G.IsAncestral Finset.univ :=
  isAncestral_iff_ancestors_subset.2 (Finset.subset_univ _)

/-- An ancestral set contains every vertex from which one of its vertices is reachable. -/
theorem IsAncestral.mem_of_reflTransGen {A : Finset V} (hA : G.IsAncestral A) (ha : v ∈ A)
    (h : ReflTransGen G.Adj u v) : u ∈ A :=
  isAncestral_iff_ancestors_subset.1 hA (mem_ancestors.2 ⟨v, ha, h⟩)

/-- An ancestral set contains the parents of its vertices. -/
theorem IsAncestral.parents_subset [DecidableRel G.Adj] {A : Finset V} (hA : G.IsAncestral A)
    (hv : v ∈ A) : G.parents v ⊆ A :=
  fun _ hu ↦ hA.mem_of_reflTransGen hv (.single (mem_parents.1 hu))

theorem IsAncestral.union [DecidableEq V] {A B : Finset V} (hA : G.IsAncestral A)
    (hB : G.IsAncestral B) : G.IsAncestral (A ∪ B) := by
  rw [isAncestral_def, ancestors_union, hA, hB]

theorem IsAncestral.inter [DecidableEq V] {A B : Finset V} (hA : G.IsAncestral A)
    (hB : G.IsAncestral B) : G.IsAncestral (A ∩ B) := by
  rw [isAncestral_iff_forall_adj] at hA hB ⊢
  intro u v huv hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hA huv hv.1, hB huv hv.2⟩

/-- In an acyclic digraph, a vertex together with its non-descendants is an ancestral set. -/
theorem IsAcyclic.isAncestral_insert_sdiff_descendants [DecidableEq V] (hG : G.IsAcyclic)
    (v : V) : G.IsAncestral (insert v (Finset.univ \ G.descendants v)) := by
  rw [isAncestral_iff_forall_adj]
  intro u w huw hw
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_descendants] at hw ⊢
  -- A parent of `v`, or of a non-descendant of `v`, is not a descendant of `v`.
  refine Or.inr fun hvu ↦ ?_
  rcases hw with rfl | hw
  · exact hG.not_adj_of_reflTransGen hvu huw
  · exact hw (hvu.tail huw)

end Finset

end Digraph
