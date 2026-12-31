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

* `SimpleGraph.cone`: the disjoint union of a family of graphs with a new common root.

## Main results

* `SimpleGraph.cone_isTree`: a common root attached to a finite family of trees gives a tree.
* `SimpleGraph.coneCongr`: rooted isomorphisms of the members give an isomorphism of the cones.
* `SimpleGraph.IsTree.exists_cone_iso`: a tree is the cone on the components left after deleting
  any vertex.
-/

public section

namespace SimpleGraph

variable {ι : Type*} {V : ι → Type*}

/-- The graph obtained by adding a new vertex `none` to the disjoint union of the graphs `G i`
and joining it to the chosen vertex `r i` of each graph. -/
def cone (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i) :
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
theorem cone_adj_none_some (x : Σ i, V i) : (cone G r).Adj none (some x) ↔ x.2 = r x.1 :=
  Iff.rfl

/-- A vertex other than the common root is adjacent to the common root exactly when it is the
chosen root of its member of the family. -/
@[simp]
theorem cone_adj_some_none (x : Σ i, V i) : (cone G r).Adj (some x) none ↔ x.2 = r x.1 :=
  Iff.rfl

/-- Away from the common root, adjacency is adjacency in the indexed disjoint union. -/
@[simp]
theorem cone_adj_some_some (x y : Σ i, V i) :
    (cone G r).Adj (some x) (some y) ↔
      (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Adj x y :=
  Iff.rfl

/-- The inclusion of the `i`-th graph into the graph obtained by attaching a common root. -/
@[expose]
def coneIncl (i : ι) : G i →g cone G r where
  toFun v := some ⟨i, v⟩
  map_rel' {a b} h := (cone_adj_some_some G r _ _).2 ((iSup_map_sigmaMk_adj G i a b).2 h)

/-- The inclusion of a member sends each vertex to the corresponding non-root vertex. -/
@[simp]
theorem coneIncl_apply (i : ι) (v : V i) : coneIncl G r i v = some ⟨i, v⟩ :=
  rfl

/-- Each edge of a cone is an edge of one of the members or an edge from the common root. -/
theorem card_edgeSet_cone_le (G : ∀ i, SimpleGraph (V i)) (r : ∀ i, V i)
    [Finite ι] [∀ i, Finite (V i)] :
    Nat.card (cone G r).edgeSet ≤ Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) := by
  classical
  let F : ((Σ i, (G i).edgeSet) ⊕ ι) → Sym2 (Option (Σ i, V i)) :=
    Sum.elim (fun x ↦ Sym2.map (fun v ↦ some ⟨x.1, v⟩) x.2.val)
      (fun i ↦ s(none, some ⟨i, r i⟩))
  have hF : ∀ e ∈ (cone G r).edgeSet, e ∈ Set.range F := by
    intro e
    refine Sym2.ind (fun x y h => ?_) e
    rw [mem_edgeSet] at h
    rcases x with _ | x <;> rcases y with _ | y
    · exact ((cone G r).irrefl h).elim
    · rcases y with ⟨i, v⟩
      have hv : v = r i := (cone_adj_none_some G r _).1 h
      subst hv
      exact ⟨.inr i, rfl⟩
    · rcases x with ⟨i, v⟩
      have hv : v = r i := (cone_adj_some_none G r _).1 h
      subst hv
      exact ⟨.inr i, Sym2.eq_swap⟩
    · obtain ⟨i, hi⟩ := iSup_adj.1 ((cone_adj_some_some G r _ _).1 h)
      obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).1 hi
      exact ⟨.inl ⟨i, ⟨s(a, b), hab⟩⟩, rfl⟩
  -- Finite vertex types give finitely many edges.
  have : ∀ i, Finite (G i).edgeSet := fun i ↦ inferInstance
  have : Finite (Σ i, (G i).edgeSet) := @Finite.instSigma _ _ _ (fun i ↦ inferInstance)
  have : Finite ((Σ i, (G i).edgeSet) ⊕ ι) := inferInstance
  let f := fun x : (cone G r).edgeSet ↦ (hF x.val x.property).choose
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  apply Subtype.ext
  rw [← (hF x.val x.property).choose_spec, ← (hF y.val y.property).choose_spec]
  exact congrArg F hxy

/-- Attaching a new common root to the chosen roots of a finite family of finite trees gives a
tree. -/
theorem cone_isTree [Finite ι] [∀ i, Finite (V i)] (hG : ∀ i, (G i).IsTree) :
    (cone G r).IsTree := by
  classical
  let := Fintype.ofFinite ι
  -- Every vertex is reachable from the common root through the root of its own tree.
  have hreach : ∀ x, (cone G r).Reachable none x := by
    rintro (_ | ⟨i, v⟩)
    · exact .refl _
    · have h : (cone G r).Adj none (some ⟨i, r i⟩) := (cone_adj_none_some G r _).2 rfl
      exact h.reachable.trans (((hG i).connected.preconnected (r i) v).map (coneIncl G r i))
  have hconn : (cone G r).Connected :=
    { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨none⟩ }
  -- A connected graph with at most one fewer edge than vertices is a tree.
  refine isTree_iff_connected_and_card.2
    ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hcard := card_edgeSet_cone_le G r
  have hsum : Nat.card ((Σ i, (G i).edgeSet) ⊕ ι) = Nat.card (Σ i, V i) := by
    rw [Nat.card_sum, Nat.card_sigma, Nat.card_sigma, Nat.card_eq_fintype_card (α := ι)]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (isTree_iff_connected_and_card.1 (hG i)).2
  rw [hsum] at hcard
  rw [Finite.card_option]
  omega

variable {G r}
variable {κ : Type*} {W : κ → Type*}

/-- Rooted isomorphisms between two families of graphs, along a reindexing, extend to an
isomorphism of the graphs obtained by attaching a common root. -/
def coneCongr {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) :
    cone G r ≃g cone H s := by
  have hroot : ∀ (i : ι) (a : V i), ψ i a = s (σ i) ↔ a = r i := by
    intro i a
    rw [← hψ i]
    exact (ψ i).injective.eq_iff
  refine ⟨Equiv.optionCongr (Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv), ?_⟩
  let F := Equiv.sigmaCongr σ fun i ↦ (ψ i).toEquiv
  -- Evaluate the induced map on the common root and on each fiber.
  change ∀ x y, (cone H s).Adj (Equiv.optionCongr F x) (Equiv.optionCongr F y) ↔
    (cone G r).Adj x y
  have e0 : Equiv.optionCongr F none = none := rfl
  have e1 : ∀ i a, Equiv.optionCongr F (some ⟨i, a⟩) = some ⟨σ i, ψ i a⟩ := by
    intro i a
    -- The underlying map of a sigma congruence acts coordinatewise.
    rfl
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩)
  · simp [e0]
  · simp only [e0, e1, cone_adj_none_some]
    exact hroot j b
  · simp only [e0, e1, cone_adj_some_none]
    exact hroot i a
  · -- Edges away from the common root stay within a single fiber.
    simp only [e1, cone_adj_some_some]
    by_cases hij : i = j
    · subst hij
      simp only [iSup_map_sigmaMk_adj]
      exact (ψ i).map_rel_iff
    · exact iff_of_false
        (not_adj_iSup_map_sigmaMk_of_fst_ne H (fun h ↦ hij (σ.injective h)))
        (not_adj_iSup_map_sigmaMk_of_fst_ne G hij)

/-- The isomorphism induced by rooted isomorphisms preserves the common root. -/
@[simp]
theorem coneCongr_none {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) :
    coneCongr σ ψ hψ none = none := by
  rw [coneCongr]
  rfl

/-- The isomorphism induced by rooted isomorphisms acts on each member by the given
isomorphism. -/
@[simp]
theorem coneCongr_some {H : ∀ k, SimpleGraph (W k)} {s : ∀ k, W k} (σ : ι ≃ κ)
    (ψ : ∀ i, G i ≃g H (σ i)) (hψ : ∀ i, ψ i (r i) = s (σ i)) (i : ι) (v : V i) :
    coneCongr σ ψ hψ (some ⟨i, v⟩) = some ⟨σ i, ψ i v⟩ := by
  rw [coneCongr]
  rfl

section Delete

variable {U : Type*} {H : SimpleGraph U} {x : U}

/-- The image in H with x deleted of a vertex of the disjoint union, under an isomorphism from a
cone that sends the common root to x. -/
private def deleteImage (φ : cone G r ≃g H) (hφ : φ none = x) (y : Σ i, V i) :
    ↥({x}ᶜ : Set U) :=
  ⟨φ (some y), by
    rw [Set.mem_compl_singleton_iff, ← hφ]
    exact φ.injective.ne (Option.some_ne_none y)⟩

private theorem deleteImage_adj (φ : cone G r ≃g H) (hφ : φ none = x) (y z : Σ i, V i) :
    (H.induce ({x}ᶜ : Set U)).Adj (deleteImage φ hφ y) (deleteImage φ hφ z) ↔
      (⨆ i, (G i).map (Function.Embedding.sigmaMk i)).Adj y z := by
  rw [induce_adj, ← cone_adj_some_some G r]
  exact φ.map_rel_iff

private def deleteHom (φ : cone G r ≃g H) (hφ : φ none = x) :
    (⨆ i, (G i).map (Function.Embedding.sigmaMk i)) →g H.induce ({x}ᶜ : Set U) :=
  ⟨deleteImage φ hφ, fun h ↦ (deleteImage_adj φ hφ _ _).2 h⟩

private theorem deleteImage_bijective (φ : cone G r ≃g H) (hφ : φ none = x) :
    Function.Bijective (deleteImage φ hφ) := by
  constructor
  · intro y z h
    exact Option.some.inj (φ.injective (congrArg Subtype.val h))
  · intro v
    obtain ⟨y, hy⟩ := φ.surjective v.val
    rcases y with _ | y
    · exact (v.property (hy.symm.trans hφ)).elim
    · exact ⟨y, Subtype.ext hy⟩

private theorem fst_eq_of_deleteImage_reachable (φ : cone G r ≃g H) (hφ : φ none = x)
    {y z : Σ i, V i}
    (h : (H.induce ({x}ᶜ : Set U)).Reachable (deleteImage φ hφ y) (deleteImage φ hφ z)) :
    y.1 = z.1 := by
  -- Transport walks back along the bijection and use that each fiber is separate.
  let e := Equiv.ofBijective _ (deleteImage_bijective φ hφ)
  let back : H.induce ({x}ᶜ : Set U) →g (⨆ i, (G i).map (Function.Embedding.sigmaMk i)) :=
    ⟨e.symm, by
      intro u v huv
      apply (deleteImage_adj φ hφ _ _).1
      have hu : deleteImage φ hφ (e.symm u) = u := e.apply_symm_apply u
      have hv : deleteImage φ hφ (e.symm v) = v := e.apply_symm_apply v
      rwa [hu, hv]⟩
  have hb := fst_eq_of_reachable_iSup_map_sigmaMk G (h.map back)
  have hy : back (deleteImage φ hφ y) = y := e.symm_apply_apply y
  have hz : back (deleteImage φ hφ z) = z := e.symm_apply_apply z
  rwa [hy, hz] at hb

private theorem deleteImage_mem (hG : ∀ i, (G i).IsTree) (φ : cone G r ≃g H)
    (hφ : φ none = x) (i : ι) (v : V i) :
    deleteImage φ hφ ⟨i, v⟩ ∈
      (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteImage φ hφ ⟨i, r i⟩) := by
  apply (ConnectedComponent.mem_supp_iff _ _).2
  apply ConnectedComponent.eq.2
  let inc : G i →g (⨆ i, (G i).map (Function.Embedding.sigmaMk i)) :=
    ⟨fun a ↦ ⟨i, a⟩, fun h ↦ (iSup_map_sigmaMk_adj G i _ _).2 h⟩
  exact ((hG i).connected.preconnected v (r i)).map ((deleteHom φ hφ).comp inc)

/-- The connected components left after deleting the common root are indexed by the members of
the family. -/
noncomputable def coneComponentsEquiv (hG : ∀ i, (G i).IsTree) (φ : cone G r ≃g H)
    (hφ : φ none = x) : ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent :=
  Equiv.ofBijective
    (fun i ↦ (H.induce ({x}ᶜ : Set U)).connectedComponentMk (deleteImage φ hφ ⟨i, r i⟩))
    (by
      constructor
      · intro i j h
        exact fst_eq_of_deleteImage_reachable φ hφ (ConnectedComponent.eq.1 h)
      · intro c
        obtain ⟨v, hv⟩ := c.nonempty_supp
        obtain ⟨⟨i, a⟩, rfl⟩ := (deleteImage_bijective φ hφ).2 v
        exact ⟨i, (deleteImage_mem hG φ hφ i a).symm.trans hv⟩)

-- Each fiber maps isomorphically onto the component it determines.
private noncomputable def fiberIso (hG : ∀ i, (G i).IsTree) (φ : cone G r ≃g H)
    (hφ : φ none = x) (i : ι) :
    G i ≃g (coneComponentsEquiv hG φ hφ i).toSimpleGraph := by
  let f := deleteImage φ hφ
  have hbij := deleteImage_bijective φ hφ
  let g : V i → coneComponentsEquiv hG φ hφ i :=
    fun v ↦ ⟨f ⟨i, v⟩, deleteImage_mem hG φ hφ i v⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (hbij.1 (congrArg Subtype.val h))).2
    · intro v
      obtain ⟨⟨j, a⟩, ha⟩ := hbij.2 v.val
      have hj : j = i := by
        apply fst_eq_of_deleteImage_reachable φ hφ (y := ⟨j, a⟩) (z := ⟨i, r i⟩)
        apply ConnectedComponent.eq.1
        rw [ha]
        exact (ConnectedComponent.mem_supp_iff _ _).1 v.property
      subst hj
      exact ⟨a, Subtype.ext ha⟩
  refine ⟨Equiv.ofBijective g hg, ?_⟩
  intro a b
  -- Adjacency in a connected component is adjacency in the graph with x deleted.
  change (H.induce ({x}ᶜ : Set U)).Adj (f ⟨i, a⟩) (f ⟨i, b⟩) ↔ (G i).Adj a b
  rw [deleteImage_adj, iSup_map_sigmaMk_adj]

/-- If a tree H is isomorphic to a cone on a family of trees, with the common root sent to x,
then deleting x leaves components that are rooted-isomorphic to the members of the family. -/
theorem exists_equiv_components_of_cone_iso (hH : H.IsTree) (hG : ∀ i, (G i).IsTree)
    (φ : cone G r ≃g H) (hφ : φ none = x) :
    ∃ E : ι ≃ (H.induce ({x}ᶜ : Set U)).ConnectedComponent,
      ∀ i, ∃ ψ : G i ≃g (E i).toSimpleGraph,
        ψ (r i) = SimpleGraph.IsTree.cutRoot hH x (E i) := by
  refine ⟨coneComponentsEquiv hG φ hφ, fun i ↦ ⟨fiberIso hG φ hφ i, ?_⟩⟩
  apply SimpleGraph.IsTree.cutRoot_unique
  -- The chosen root of each member is joined to the common root.
  change H.Adj x (φ (some ⟨i, r i⟩))
  rw [← hφ]
  exact φ.map_rel_iff.2 ((cone_adj_none_some G r _).2 rfl)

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
  -- The inverse partition of vertices forgets the component of a vertex.
  rfl

/-- Every tree is isomorphic, preserving the root, to the cone obtained by attaching a common
root to the components left after deleting any one of its vertices. -/
theorem IsTree.exists_cone_iso (hH : H.IsTree) (x : U) :
    ∃ φ : cone (fun c : (H.induce ({x}ᶜ : Set U)).ConnectedComponent ↦ c.toSimpleGraph)
      (SimpleGraph.IsTree.cutRoot hH x) ≃g H, φ none = x := by
  refine ⟨⟨deleteVertexEquiv H x, ?_⟩, deleteVertexEquiv_none H x⟩
  -- Compare the edges at the deleted vertex and the edges within the remaining components.
  rintro (_ | ⟨c, v⟩) (_ | ⟨d, w⟩)
  · simp
  · simp only [deleteVertexEquiv_none, deleteVertexEquiv_some, cone_adj_none_some]
    exact ⟨SimpleGraph.IsTree.cutRoot_unique hH x d w,
      fun h ↦ h ▸ SimpleGraph.IsTree.cutRoot_adj hH x d⟩
  · simp only [deleteVertexEquiv_none, deleteVertexEquiv_some, cone_adj_some_none]
    rw [adj_comm]
    exact ⟨SimpleGraph.IsTree.cutRoot_unique hH x c v,
      fun h ↦ h ▸ SimpleGraph.IsTree.cutRoot_adj hH x c⟩
  · simp only [deleteVertexEquiv_some, cone_adj_some_some]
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
