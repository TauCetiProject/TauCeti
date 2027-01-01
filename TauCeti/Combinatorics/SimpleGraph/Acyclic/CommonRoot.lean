/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents
public import TauCeti.Combinatorics.SimpleGraph.Sum
public import TauCeti.Logic.Equiv.Sigma
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Attaching and deleting a common root of a tree

Adding a new vertex and joining it to a chosen vertex of each tree in an arbitrary family gives
a tree. Conversely, every tree is obtained by attaching a common root to the possibly infinite
family of connected components left after deleting one of its vertices.

## Main definitions

* `SimpleGraph.attachRoot`: the disjoint union of a family of graphs with a new common root,
  joined to a chosen vertex of each member.
* `SimpleGraph.attachRootCongr`: rooted isomorphisms of the members give an isomorphism of the
  graphs with a common root attached.

## Main results

* `SimpleGraph.isTree_attachRoot`: attaching a common root to any family of trees gives a tree.
* `SimpleGraph.IsTree.exists_equiv_components_of_attachRoot_iso`: deleting the common root leaves
  the members of the family as the remaining components.
* `SimpleGraph.IsTree.exists_attachRoot_iso`: a tree is obtained by attaching a common root to
  the components left after deleting any one of its vertices.
-/

public section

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

private theorem preconnected_of_attachRoot (h : (attachRoot G r).Preconnected) (i : ι) :
    (G i).Preconnected := by
  let p : Option (Σ j, V j) → Prop
    | none => True
    | some ⟨j, v⟩ => (G j).Reachable (r j) v
  have hp : ∀ a b, (attachRoot G r).Adj a b → p a = p b := by
    rintro (_ | ⟨j, v⟩) (_ | ⟨k, w⟩) hadj
    · rfl
    · have hw : w = r k := (attachRoot_adj_none_some G r _).1 hadj
      subst w
      exact propext ⟨fun _ ↦ .refl _, fun _ ↦ trivial⟩
    · have hv : v = r j := (attachRoot_adj_some_none G r _).1 hadj
      subst v
      exact propext ⟨fun _ ↦ trivial, fun _ ↦ .refl _⟩
    · have hjk : j = k := fst_eq_of_reachable_iSup_map_sigmaMk G
        ((attachRoot_adj_some_some G r _ _).1 hadj).reachable
      subst k
      have hvw := ((iSup_map_sigmaMk_adj G j v w).1
        ((attachRoot_adj_some_some G r _ _).1 hadj)).reachable
      exact propext ⟨fun hv ↦ hv.trans hvw, fun hw ↦ hw.trans hvw.symm⟩
  have hroot (v : V i) : (G i).Reachable (r i) v := by
    have hr : (attachRoot G r).Reachable none (some ⟨i, v⟩) := h none _
    have heq : p none = p (some ⟨i, v⟩) := by
      exact hr.apply_eq_apply (f := p) (fun a b ha ↦ hp a b ha)
    have hv : p (some ⟨i, v⟩) := Eq.mp heq trivial
    exact hv
  exact fun v w ↦ (hroot v).symm.trans (hroot w)

private theorem adj_none_some_of_connected_le_attachRoot {K : SimpleGraph (Option (Σ i, V i))}
    (hK : K.Connected) (hle : K ≤ attachRoot G r) (i : ι) :
    K.Adj none (some ⟨i, r i⟩) := by
  by_contra hn
  let p : Option (Σ j, V j) → Prop := fun a ↦ a.map Sigma.fst = some i
  have hnone (a : Σ j, V j) (ha : K.Adj none (some a)) : p none = p (some a) := by
    obtain ⟨j, v⟩ := a
    have hv : v = r j := (attachRoot_adj_none_some G r _).1 (hle ha)
    subst v
    have hji : j ≠ i := by
      rintro rfl
      exact hn ha
    simp [p, hji]
  have hp : ∀ a b, K.Adj a b → p a = p b := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · exact hnone b hab
    · exact (hnone a hab.symm).symm
    · have hfst := fst_eq_of_reachable_iSup_map_sigmaMk G
        ((attachRoot_adj_some_some G r _ _).1 (hle hab)).reachable
      simp only [p, Option.map_some, hfst]
  have hr : K.Reachable none (some ⟨i, r i⟩) := hK.preconnected none _
  have heq : p none = p (some ⟨i, r i⟩) := by
    exact hr.apply_eq_apply (f := p) (fun a b ha ↦ hp a b ha)
  simp [p] at heq

/-- Attaching a new common root to the chosen roots of an arbitrary family of trees gives
a tree. -/
theorem isTree_attachRoot (hG : ∀ i, (G i).IsTree) : (attachRoot G r).IsTree := by
  have hreach : ∀ x, (attachRoot G r).Reachable none x := by
    rintro (_ | ⟨i, v⟩)
    · exact .refl _
    · exact ((attachRoot_adj_none_some G r ⟨i, r i⟩).2 rfl).reachable.trans
        (((hG i).connected.preconnected (r i) v).map (attachRootIncl G r i))
  have hconn : (attachRoot G r).Connected :=
    { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨none⟩ }
  refine isTree_iff_minimal_connected.2 ⟨hconn, ?_⟩
  intro K hK hKG
  let F (i : ι) := SimpleGraph.comap (fun v : V i ↦ some ⟨i, v⟩) K
  have hKF : K ≤ attachRoot F r := by
    rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩) h
    · exact (K.irrefl h).elim
    · exact (attachRoot_adj_none_some F r _).2 ((attachRoot_adj_none_some G r _).1 (hKG h))
    · exact (attachRoot_adj_some_none F r _).2 ((attachRoot_adj_some_none G r _).1 (hKG h))
    · have hij : i = j := fst_eq_of_reachable_iSup_map_sigmaMk G
        ((attachRoot_adj_some_some G r _ _).1 (hKG h)).reachable
      subst j
      exact (attachRoot_adj_some_some F r _ _).2 ((iSup_map_sigmaMk_adj F i v w).2 h)
  have hF (i : ι) : G i ≤ F i := by
    apply (isTree_iff_minimal_connected.1 (hG i)).2
    · exact {
        preconnected := preconnected_of_attachRoot F r (hK.preconnected.mono hKF) i
        nonempty := ⟨r i⟩ }
    · intro v w h
      exact (iSup_map_sigmaMk_adj G i v w).1 ((attachRoot_adj_some_some G r _ _).1 (hKG h))
  rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩) hadj
  · exact ((attachRoot G r).irrefl hadj).elim
  · have hw : w = r j := (attachRoot_adj_none_some G r _).1 hadj
    subst w
    exact adj_none_some_of_connected_le_attachRoot G r hK hKG j
  · have hv : v = r i := (attachRoot_adj_some_none G r _).1 hadj
    subst v
    exact (adj_none_some_of_connected_le_attachRoot G r hK hKG i).symm
  · have hij : i = j := fst_eq_of_reachable_iSup_map_sigmaMk G
      ((attachRoot_adj_some_some G r _ _).1 hadj).reachable
    subst j
    exact hF i ((iSup_map_sigmaMk_adj G i v w).1 ((attachRoot_adj_some_some G r _ _).1 hadj))

variable {G r}

/-- If attaching a common root gives a tree, each member is itself a tree. -/
theorem IsTree.of_attachRoot (h : (attachRoot G r).IsTree) (i : ι) : (G i).IsTree where
  connected :=
    { preconnected := preconnected_of_attachRoot G r h.connected.preconnected i
      nonempty := ⟨r i⟩ }
  isAcyclic := h.isAcyclic.comap (attachRootIncl G r i) fun _ _ he ↦
    (Function.Embedding.sigmaMk i).injective (Option.some.inj he)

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
    y.1 = z.1 :=
  fst_eq_of_reachable_iSup_map_sigmaMk G (Iso.reachable_iff.mp h)

-- The connected components left after deleting `x` are indexed by the members of the family.
private noncomputable def componentsEquiv (hG : ∀ i, (G i).Preconnected)
    (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent :=
  Equiv.ofBijective
    (fun i ↦ (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteIso φ hφ ⟨i, r i⟩))
    ⟨fun _ _ h ↦ fst_eq_of_deleteIso_reachable φ hφ (ConnectedComponent.eq.1 h), fun c ↦ by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      obtain ⟨⟨i, a⟩, rfl⟩ := (deleteIso φ hφ).surjective v
      have hi := (ConnectedComponent.mem_supp_iff _ _).1 (deleteIso_mem hG φ hφ i a)
      exact ⟨i, hi.symm.trans ((ConnectedComponent.mem_supp_iff _ _).1 hv)⟩⟩

-- Each fiber is matched with the vertices of the component it determines.
private noncomputable def fiberEquiv (hG : ∀ i, (G i).Preconnected) (φ : attachRoot G r ≃g H)
    (hφ : φ none = x) (i : ι) : V i ≃ componentsEquiv hG φ hφ i :=
  (Equiv.sigmaSubtype i).symm.trans <| (deleteIso φ hφ).toEquiv.subtypeEquiv fun ⟨j, v⟩ ↦ by
    change j = i ↔ deleteIso φ hφ ⟨j, v⟩ ∈ (componentsEquiv hG φ hφ i).supp
    have hj : (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteIso φ hφ ⟨j, v⟩) =
        componentsEquiv hG φ hφ j :=
      (ConnectedComponent.mem_supp_iff _ _).1 (deleteIso_mem hG φ hφ j v)
    rw [ConnectedComponent.mem_supp_iff, hj]
    exact (componentsEquiv hG φ hφ).injective.eq_iff.symm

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
theorem IsTree.exists_equiv_components_of_attachRoot_iso (hH : H.IsTree)
    (φ : attachRoot G r ≃g H) (hφ : φ none = x) :
    ∃ E : ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent,
      ∀ i, ∃ ψ : G i ≃g (E i).toSimpleGraph,
        ψ (r i) = SimpleGraph.IsTree.cutRoot hH x (E i) := by
  have hG := preconnected_of_attachRoot G r
    (φ.preconnected_iff.mpr hH.connected.preconnected)
  refine ⟨componentsEquiv hG φ hφ, fun i ↦ ⟨fiberIso hG φ hφ i, ?_⟩⟩
  apply SimpleGraph.IsTree.cutRoot_unique
  -- The chosen root of each member is joined to the common root.
  rw [fiberIso_apply, ← hφ]
  exact φ.map_rel_iff.2 ((attachRoot_adj_none_some G r _).2 rfl)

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
      exact (c.toSimpleGraph_adj v.property w.property).2 hcut
    · intro h
      have hcd : c = d := by
        by_contra hne
        exact not_adj_iSup_map_sigmaMk_of_fst_ne _ hne h
      subst hcd
      rw [iSup_map_sigmaMk_adj] at h
      exact induce_adj.1 ((c.toSimpleGraph_adj v.property w.property).1 h)

end Delete

end SimpleGraph
