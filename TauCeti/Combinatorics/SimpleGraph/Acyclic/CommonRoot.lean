/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents
public import TauCeti.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Option

/-!
# Attaching and deleting a common root of a tree

Adding a new vertex and joining it to a chosen vertex of each tree in a finite family gives a
tree. Conversely, every tree is obtained in this way from the connected components left after
deleting one of its vertices.

## Main definitions

* `SimpleGraph.attachRoot`: the disjoint union of a family of graphs with a new common root,
  joined to a chosen vertex of each member.
* `SimpleGraph.attachRootCongr`: rooted isomorphisms of the members give an isomorphism of the
  graphs with a common root attached.
* `SimpleGraph.deleteVertexEquiv`: the vertices of a graph are a deleted vertex together with
  the vertices of the components left after deleting it.

## Main results

* `SimpleGraph.attachRoot_isTree`: a common root attached to a finite family of finite trees
  gives a tree.
* `SimpleGraph.exists_equiv_components_of_attachRoot_iso`: deleting the common root leaves
  the members of the family as the remaining components.
* `SimpleGraph.IsTree.exists_attachRoot_iso`: a tree is obtained by attaching a common root to
  the components left after deleting any one of its vertices.
-/

public section

/-- A sigma congruence sends a pair to the reindexed first component, together with the image
of the second component under the equivalence of its fiber. -/
@[simp]
theorem Equiv.sigmaCongr_apply_mk {α₁ α₂ : Type*} {β₁ : α₁ → Type*} {β₂ : α₂ → Type*}
    (f : α₁ ≃ α₂) (F : ∀ a, β₁ a ≃ β₂ (f a)) (a : α₁) (b : β₁ a) :
    Equiv.sigmaCongr f F ⟨a, b⟩ = ⟨f a, F a b⟩ :=
  rfl

namespace SimpleGraph

variable {ι : Type*} {V : ι → Type*}

/-- The graph obtained by adding a new vertex `none` to the disjoint union of the graphs `G i`
and joining it to the chosen vertex `r i` of each graph. Unlike the cone over a graph, the new
vertex is joined only to the chosen vertices. -/
def attachRoot (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) :
    SimpleGraph (Option (Σ i, V i)) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => y.2 = r y.1
    | some x, none => x.2 = r x.1
    | some x, some y => (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Adj x y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).loopless.irrefl x h⟩

variable (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)

/-- The common root is adjacent to the chosen root of each member of the family and to no other
vertex. -/
@[simp]
theorem attachRoot_adj_none_some (x : Σ i, V i) :
    (attachRoot G r).Adj none (some x) ↔ x.2 = r x.1 :=
  -- This is the defining clause of the adjacency of `attachRoot`.
  Iff.rfl

/-- A vertex other than the common root is adjacent to the common root exactly when it is the
chosen root of its member of the family. -/
@[simp]
theorem attachRoot_adj_some_none (x : Σ i, V i) :
    (attachRoot G r).Adj (some x) none ↔ x.2 = r x.1 :=
  -- This is the defining clause of the adjacency of `attachRoot`.
  Iff.rfl

/-- Away from the common root, adjacency is adjacency in the indexed disjoint union. -/
@[simp]
theorem attachRoot_adj_some_some (x y : Σ i, V i) :
    (attachRoot G r).Adj (some x) (some y) ↔
      (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Adj x y :=
  -- This is the defining clause of the adjacency of `attachRoot`.
  Iff.rfl

/-- The inclusion of the `i`-th graph into the graph obtained by attaching a common root. -/
def attachRootIncl (i : ι) : G i →g attachRoot G r where
  toFun v := some ⟨i, v⟩
  map_rel' {a b} h :=
    (attachRoot_adj_some_some G r _ _).2 ((iSup_map_sigmaMk_adj G i a b).2 h)

/-- The inclusion of a member sends each vertex to the corresponding non-root vertex. -/
@[simp]
theorem attachRootIncl_apply (i : ι) (v : V i) : attachRootIncl G r i v = some ⟨i, v⟩ :=
  (rfl)

/-- A common root attached to a finite family of finite graphs gives at most as many edges as
the members have in total, plus one for each member. -/
private theorem card_edgeSet_attachRoot_le [Finite ι] [∀ i, Finite (V i)] :
    Nat.card (attachRoot G r).edgeSet ≤ Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) := by
  classical
  let F : ((Σ i, (G i).edgeSet) ⊕ ι) → Sym2 (Option (Σ i, V i)) :=
    Sum.elim (fun x ↦ Sym2.map (fun v ↦ some ⟨x.1, v⟩) x.2.val)
      (fun i ↦ s(none, some ⟨i, r i⟩))
  have hF : ∀ e ∈ (attachRoot G r).edgeSet, e ∈ Set.range F := by
    intro e
    refine Sym2.ind (fun x y h => ?_) e
    rw [mem_edgeSet] at h
    rcases x with _ | x <;> rcases y with _ | y
    · exact ((attachRoot G r).irrefl h).elim
    · rcases y with ⟨i, v⟩
      have hv : v = r i := (attachRoot_adj_none_some G r _).1 h
      subst hv
      exact ⟨.inr i, rfl⟩
    · rcases x with ⟨i, v⟩
      have hv : v = r i := (attachRoot_adj_some_none G r _).1 h
      subst hv
      exact ⟨.inr i, Sym2.eq_swap⟩
    · obtain ⟨i, hi⟩ := iSup_adj.1 ((attachRoot_adj_some_some G r _ _).1 h)
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).1 hi
      exact ⟨.inl ⟨i, ⟨s(a, b), hab⟩⟩, rfl⟩
  -- Finite vertex types give finitely many edges.
  have : ∀ i, Finite (G i).edgeSet := fun i ↦ inferInstance
  have : Finite (Σ i, (G i).edgeSet) := @Finite.instSigma _ _ _ (fun i ↦ inferInstance)
  have : Finite ((Σ i, (G i).edgeSet) ⊕ ι) := inferInstance
  let f := fun x : (attachRoot G r).edgeSet ↦ (hF x.val x.property).choose
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  apply Subtype.ext
  rw [← (hF x.val x.property).choose_spec, ← (hF y.val y.property).choose_spec]
  exact congrArg F hxy

/-- Attaching a new common root to the chosen roots of a finite family of finite trees gives a
tree. -/
theorem attachRoot_isTree [Finite ι] [∀ i, Finite (V i)] (hG : ∀ i, (G i).IsTree) :
    (attachRoot G r).IsTree := by
  classical
  let := Fintype.ofFinite ι
  -- Every vertex is reachable from the common root through the root of its own tree.
  have hreach : ∀ x, (attachRoot G r).Reachable none x := by
    rintro (_ | ⟨i, v⟩)
    · exact .refl _
    · have h : (attachRoot G r).Adj none (some ⟨i, r i⟩) :=
        (attachRoot_adj_none_some G r _).2 rfl
      exact h.reachable.trans
        (((hG i).connected.preconnected (r i) v).map (attachRootIncl G r i))
  have hconn : (attachRoot G r).Connected :=
    { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨none⟩ }
  -- A connected graph with at most one fewer edge than vertices is a tree.
  refine isTree_iff_connected_and_card.2
    ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hcard := card_edgeSet_attachRoot_le G r
  have hsum : Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) = Nat.card (Σ i, V i) := by
    rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma, Nat.card_eq_fintype_card (α := ι)]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (isTree_iff_connected_and_card.1 (hG i)).2
  rw [hsum] at hcard
  rw [Finite.card_option]
  omega

variable {G r}
variable {κ : Type*} {W : κ → Type*}

private theorem attachRootCongr_adj {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k}
    (σ : ι ≃ κ) (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i))
    (x y : Option (Σ i, V i)) :
    (attachRoot H s).Adj (Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv) x)
        (Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv) y) ↔
      (attachRoot G r).Adj x y := by
  have hroot : ∀ (i : ι) (a : V i), ψ i a = s (σ i) ↔ a = r i := by
    intro i a
    rw [← hψ i]
    exact (ψ i).injective.eq_iff
  have e0 : Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv) none = none := by
    simp
  have e1 : ∀ i a, Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv)
      (some ⟨i, a⟩) = some ⟨σ i, ψ i a⟩ := by
    intro i a
    rw [Equiv.optionCongr_apply, Option.map_some, Equiv.sigmaCongr_apply_mk]
    rfl
  rcases x with _ | ⟨i, a⟩ <;> rcases y with _ | ⟨j, b⟩
  · simp [e0]
  · simp only [e0, e1, attachRoot_adj_none_some]
    exact hroot j b
  · simp only [e0, e1, attachRoot_adj_some_none]
    exact hroot i a
  · -- Edges away from the common root stay within a single fiber.
    simp only [e1, attachRoot_adj_some_some]
    by_cases hij : i = j
    · subst hij
      simp only [iSup_map_sigmaMk_adj]
      exact (ψ i).map_rel_iff
    · exact iff_of_false
        (not_adj_iSup_map_sigmaMk_of_fst_ne H (fun h ↦ hij (σ.injective h)))
        (not_adj_iSup_map_sigmaMk_of_fst_ne G hij)

/-- Rooted isomorphisms between two families of graphs, along a reindexing, extend to an
isomorphism of the graphs obtained by attaching a common root. -/
def attachRootCongr {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) :
    attachRoot G r ≃g attachRoot H s where
  toEquiv := Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv)
  map_rel_iff' {x y} := attachRootCongr_adj σ ψ hψ x y

/-- The isomorphism induced by rooted isomorphisms preserves the common root. -/
@[simp]
theorem attachRootCongr_none {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) :
    attachRootCongr σ ψ hψ none = none :=
  (rfl)

/-- The isomorphism induced by rooted isomorphisms acts on each member by the given
isomorphism. -/
@[simp]
theorem attachRootCongr_some {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) (i : ι) (v : V i) :
    attachRootCongr σ ψ hψ (some ⟨i, v⟩) = some ⟨σ i, ψ i v⟩ :=
  (rfl)

section Delete

variable {U : Type*} {H : SimpleGraph U} {x : U}

-- The non-root vertices, matched with the vertices other than `x` by an isomorphism that sends
-- the common root to `x`.
private noncomputable def deleteEquiv (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    (Σ i, V i) ≃ ↥({x}ᶜ : Set U) :=
  letI := Classical.decEq U
  (Equiv.optionSubtype x ⟨φ.toEquiv, hφ⟩).trans
    (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff.symm)

private theorem deleteEquiv_apply (φ : attachRoot G r ≃g H) (hφ : φ none = x)
    (y : Σ i, V i) : (deleteEquiv φ hφ y : U) = φ (some y) := by
  simp [deleteEquiv]

-- Deleting the common root and `x` leaves isomorphic graphs.
private noncomputable def deleteIso (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    (⨆ i, (G i).map (Function.Embedding.sigmaMk i)) ≃g H.induce ({x}ᶜ : Set U) where
  toEquiv := deleteEquiv φ hφ
  map_rel_iff' {y z} := by
    rw [induce_adj, ← attachRoot_adj_some_some G r]
    rw [deleteEquiv_apply, deleteEquiv_apply]
    exact φ.map_rel_iff

private theorem deleteIso_apply (φ : attachRoot G r ≃g H) (hφ : φ none = x) (y : Σ i, V i) :
    (deleteIso φ hφ y : U) = φ (some y) :=
  deleteEquiv_apply φ hφ y

private theorem deleteIso_mem (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) (v : V i) :
    deleteIso φ hφ ⟨i, v⟩ ∈
      (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteIso φ hφ ⟨i, r i⟩) := by
  apply (ConnectedComponent.mem_supp_iff _ _).2
  apply ConnectedComponent.eq.2
  let inc : G i →g (⨆ i, (G i).map (Function.Embedding.sigmaMk i)) :=
    ⟨fun a ↦ ⟨i, a⟩, fun h ↦ (iSup_map_sigmaMk_adj G i _ _).2 h⟩
  exact ((hG i) v (r i)).map ((deleteIso φ hφ).toHom.comp inc)

private theorem fst_eq_of_deleteIso_reachable (φ : attachRoot G r ≃g H) (hφ : φ none = x)
    {y z : Σ i, V i}
    (h : (H.induce ({x}ᶜ : Set U)).Reachable (deleteIso φ hφ y) (deleteIso φ hφ z)) :
    y.1 = z.1 := by
  -- Transport the walk back along the isomorphism; each fiber is separate.
  have hb := fst_eq_of_reachable_iSup_map_sigmaMk G (h.map (deleteIso φ hφ).symm.toHom)
  have hy : (deleteIso φ hφ).symm.toHom (deleteIso φ hφ y) = y :=
    (deleteIso φ hφ).symm_apply_apply y
  have hz : (deleteIso φ hφ).symm.toHom (deleteIso φ hφ z) = z :=
    (deleteIso φ hφ).symm_apply_apply z
  rwa [hy, hz] at hb

-- The connected components left after deleting `x` are indexed by the members of the family.
private noncomputable def componentsEquiv (hG : ∀ i, (G i).Preconnected)
    (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent :=
  Equiv.ofBijective
    (fun i ↦ (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteIso φ hφ ⟨i, r i⟩))
    ⟨fun _ _ h ↦ fst_eq_of_deleteIso_reachable φ hφ (ConnectedComponent.eq.1 h), fun c ↦ by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      obtain ⟨⟨i, a⟩, rfl⟩ := (deleteIso φ hφ).surjective v
      exact ⟨i, (deleteIso_mem hG φ hφ i a).symm.trans hv⟩⟩

-- Each fiber is matched with the vertices of the component it determines.
private noncomputable def fiberEquiv (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) : V i ≃ componentsEquiv hG φ hφ i :=
  Equiv.ofBijective (fun v ↦ ⟨deleteIso φ hφ ⟨i, v⟩, deleteIso_mem hG φ hφ i v⟩) (by
    constructor
    · intro a b h
      exact eq_of_heq
        (Sigma.mk.inj_iff.1 ((deleteIso φ hφ).injective (congrArg Subtype.val h))).2
    · intro v
      obtain ⟨⟨j, a⟩, ha⟩ := (deleteIso φ hφ).surjective v.val
      have hj : j = i := by
        apply fst_eq_of_deleteIso_reachable φ hφ (y := ⟨j, a⟩) (z := ⟨i, r i⟩)
        apply ConnectedComponent.eq.1
        rw [ha]
        exact (ConnectedComponent.mem_supp_iff _ _).1 v.property
      subst hj
      exact ⟨a, Subtype.ext ha⟩)

private theorem fiberEquiv_apply (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) (v : V i) :
    (fiberEquiv hG φ hφ i v).val.val = φ (some ⟨i, v⟩) := by
  exact deleteIso_apply φ hφ _

-- Each fiber maps isomorphically onto the component it determines.
private noncomputable def fiberIso (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) : G i ≃g (componentsEquiv hG φ hφ i).toSimpleGraph where
  toEquiv := fiberEquiv hG φ hφ i
  map_rel_iff' {a b} := by
    rw [ConnectedComponent.toSimpleGraph_adj, induce_adj, fiberEquiv_apply, fiberEquiv_apply,
      φ.map_rel_iff, attachRoot_adj_some_some, iSup_map_sigmaMk_adj]

private theorem fiberIso_apply (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) (v : V i) :
    (fiberIso hG φ hφ i v).val.val = φ (some ⟨i, v⟩) :=
  fiberEquiv_apply hG φ hφ i v

/-- If a tree H is isomorphic to the graph obtained by attaching a common root to a family of
connected graphs, with the common root sent to x, then deleting x leaves components that are
rooted-isomorphic to the members of the family. -/
theorem exists_equiv_components_of_attachRoot_iso (hH : H.IsTree)
    (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    ∃ E : ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent,
      ∀ i, ∃ ψ : G i ≃g (E i).toSimpleGraph,
        ψ (r i) = SimpleGraph.IsTree.cutRoot hH x (E i) := by
  refine ⟨componentsEquiv hG φ hφ, fun i ↦ ⟨fiberIso hG φ hφ i, ?_⟩⟩
  apply SimpleGraph.IsTree.cutRoot_unique
  -- The chosen root of each member is joined to the common root.
  rw [fiberIso_apply, ← hφ]
  exact φ.map_rel_iff.2 ((attachRoot_adj_none_some G r _).2 rfl)

/-- The vertices of a graph consist of a vertex x together with the vertices of the connected
components left after deleting x. -/
noncomputable def deleteVertexEquiv (H : SimpleGraph U) (x : U) :
    Option (Σ c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent, c) ≃ U :=
  letI := Classical.decEq U
  (Equiv.optionCongr (H.induce ({x}ᶜ : Set U)).verticesEquivSigmaConnectedComponent.symm).trans
    (Equiv.optionSubtypeNe x)

/-- The vertex equivalence sends none to the deleted vertex. -/
@[simp]
theorem deleteVertexEquiv_none (H : SimpleGraph U) (x : U) :
    deleteVertexEquiv H x none = x := by
  classical
  unfold deleteVertexEquiv
  exact Equiv.optionSubtypeNe_none x

/-- The vertex equivalence sends a vertex of a remaining component to itself. -/
@[simp]
theorem deleteVertexEquiv_some (H : SimpleGraph U) (x : U)
    (c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent) (v : c) :
    deleteVertexEquiv H x (some ⟨c, v⟩) = v.val.val := by
  classical
  unfold deleteVertexEquiv
  refine (Equiv.optionSubtypeNe_some x
    ((H.induce ({x}ᶜ : Set U)).verticesEquivSigmaConnectedComponent.symm ⟨c, v⟩)).trans ?_
  simp only [verticesEquivSigmaConnectedComponent_symm_apply]
  -- Mathlib states no apply lemma for `Equiv.sigmaFiberEquiv`; by its definition it sends a
  -- pair to the vertex in its second component.
  rfl

/-- Every tree is isomorphic, preserving the root, to the graph obtained by attaching a common
root to the components left after deleting any one of its vertices. -/
theorem IsTree.exists_attachRoot_iso (hH : H.IsTree) (x : U) :
    ∃ φ : attachRoot (fun c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent ↦ c.toSimpleGraph)
      (SimpleGraph.IsTree.cutRoot hH x) ≃g H, φ none = x := by
  refine ⟨⟨deleteVertexEquiv H x, ?_⟩, deleteVertexEquiv_none H x⟩
  -- Compare the edges at the deleted vertex and the edges within the remaining components.
  rintro (_ | ⟨c, v⟩) (_ | ⟨d, w⟩)
  · simp
  · simp only [deleteVertexEquiv_none, deleteVertexEquiv_some, attachRoot_adj_none_some]
    exact ⟨SimpleGraph.IsTree.cutRoot_unique hH x d w,
      fun h ↦ h ▸ SimpleGraph.IsTree.cutRoot_adj hH x d⟩
  · simp only [deleteVertexEquiv_none, deleteVertexEquiv_some, attachRoot_adj_some_none]
    rw [adj_comm]
    exact ⟨SimpleGraph.IsTree.cutRoot_unique hH x c v,
      fun h ↦ h ▸ SimpleGraph.IsTree.cutRoot_adj hH x c⟩
  · simp only [deleteVertexEquiv_some, attachRoot_adj_some_some]
    constructor
    · intro h
      have hcut : (H.induce ({x}ᶜ : Set U)).Adj v.val w.val := induce_adj.2 h
      have hcd : c = d := by
        rw [← (ConnectedComponent.mem_supp_iff c _).1 v.property,
          ← (ConnectedComponent.mem_supp_iff d _).1 w.property]
        exact ConnectedComponent.connectedComponentMk_eq_of_adj hcut
      subst hcd
      rw [iSup_map_sigmaMk_adj]
      exact hcut
    · intro h
      have hcd : c = d := by
        by_contra hne
        exact not_adj_iSup_map_sigmaMk_of_fst_ne _ hne h
      subst hcd
      rw [iSup_map_sigmaMk_adj] at h
      exact induce_adj.1 h

end Delete

end SimpleGraph
