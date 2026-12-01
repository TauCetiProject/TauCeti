/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.RibbonGraph.Basic
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Ribbon graphs are finite sets with two permutations

Finite bipartite ribbon graphs and their morphisms form a category
(`TauCeti.BipartiteRibbonGraph.instCategory`). The generators `0` and `1` of `FreeGroup (Fin 2)`
act on the edges of a graph `Γ` by its rotations `rotB` and `rotW`, and the **edge functor**
`TauCeti.BipartiteRibbonGraph.edgeFunctor` sends `Γ` to its edges with this action, an object of
Mathlib's `Action FintypeCat (FreeGroup (Fin 2))`.

The edge functor is an equivalence of categories (`TauCeti.BipartiteRibbonGraph.edgeEquivalence`):

* it is faithful, since a morphism is determined by its edge map
  (`TauCeti.BipartiteRibbonGraph.Hom.ext`);
* it is full, since the vertices are the cycles of the rotations
  (`TauCeti.BipartiteRibbonGraph.blackEnd_eq_blackEnd_iff`,
  `TauCeti.BipartiteRibbonGraph.whiteEnd_eq_whiteEnd_iff`), so an equivariant map of edges
  induces the maps of vertices;
* it is essentially surjective, since every finite `FreeGroup (Fin 2)`-set `A` is the edge set of
  the ribbon graph `TauCeti.BipartiteRibbonGraph.ofAction A` whose vertices are the cycles of the
  two generators (`TauCeti.BipartiteRibbonGraph.edgesOfActionIso`), the empty set included.

The requirement that every vertex is the end of an edge is what makes the functor full: a graph
with no edges and one black vertex has the same, empty, edge set as the empty graph but no
morphism to it.

The equivalence identifies the isomorphisms and automorphisms of ribbon graphs with those of their
edge actions, and connectedness with transitivity:

* the structure isomorphisms `TauCeti.BipartiteRibbonGraph.Iso` are the isomorphisms of the
  category (`TauCeti.BipartiteRibbonGraph.isoEquivIso`) and so the isomorphisms of the edge
  actions (`TauCeti.BipartiteRibbonGraph.isoEquivIsoEdges`); in particular two graphs are
  isomorphic exactly when their edge actions are
  (`TauCeti.BipartiteRibbonGraph.nonempty_iso_iff_edges`);
* the automorphism group of a graph is the automorphism group of its edge action
  (`TauCeti.BipartiteRibbonGraph.autMulEquivAutEdges`), an automorphism acting by its edge
  permutation;
* a graph is connected exactly when its edge action is nonempty and transitive
  (`TauCeti.BipartiteRibbonGraph.isConnected_iff_nonempty_and_isPretransitive`), since the image
  of the edge action is the rotation group (`TauCeti.BipartiteRibbonGraph.range_edgeAction`).

## Main definitions

* `TauCeti.BipartiteRibbonGraph.edgeAction`: the action of `FreeGroup (Fin 2)` on the edges.
* `TauCeti.BipartiteRibbonGraph.edgeFunctor`: the edge functor.
* `TauCeti.BipartiteRibbonGraph.ofAction`: the ribbon graph of a finite `FreeGroup (Fin 2)`-set,
  built by `TauCeti.BipartiteRibbonGraph.ofPerms` from the two generators.
* `TauCeti.BipartiteRibbonGraph.edgeEquivalence`: **finite bipartite ribbon graphs are finite
  `FreeGroup (Fin 2)`-sets.**
* `TauCeti.BipartiteRibbonGraph.isoEquivIsoEdges`: isomorphisms of ribbon graphs are isomorphisms
  of their edge actions.
* `TauCeti.BipartiteRibbonGraph.autMulEquivAutEdges`: **automorphisms of a ribbon graph are
  automorphisms of its edge action.**
* `TauCeti.BipartiteRibbonGraph.isConnected_iff_nonempty_and_isPretransitive`: **connected ribbon
  graphs are the nonempty transitive `FreeGroup (Fin 2)`-sets.**

## References

* S. K. Lando, A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer 2004, §1.3 and §1.5.
-/

public section

noncomputable section

universe u

open CategoryTheory Equiv

namespace TauCeti

namespace BipartiteRibbonGraph

/-- Finite bipartite ribbon graphs form a category, with the morphisms `Hom`. -/
instance instCategory : Category BipartiteRibbonGraph.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc f g h := Hom.comp_assoc h g f

/-- The categorical identity of a ribbon graph is `BipartiteRibbonGraph.Hom.id`. -/
@[simp]
theorem id_eq_id (Γ : BipartiteRibbonGraph.{u}) : 𝟙 Γ = Hom.id Γ :=
  (rfl)

/-- Categorical composition of ribbon-graph morphisms is `BipartiteRibbonGraph.Hom.comp`, in the
opposite order. -/
@[simp]
theorem comp_eq_comp {Γ Δ Θ : BipartiteRibbonGraph.{u}} (f : Γ ⟶ Δ) (g : Δ ⟶ Θ) :
    f ≫ g = g.comp f :=
  (rfl)

/-- Morphisms of ribbon graphs in the category are equal when their edge maps are. -/
@[ext]
theorem hom_ext {Γ Δ : BipartiteRibbonGraph.{u}} {f g : Γ ⟶ Δ} (h : f.edge = g.edge) : f = g :=
  Hom.ext h

variable (Γ : BipartiteRibbonGraph.{u})

/-- The action of `FreeGroup (Fin 2)` on the edges of a ribbon graph: the generator `0` acts by the
black rotation and `1` by the white rotation. -/
def edgeAction : FreeGroup (Fin 2) →* Perm Γ.E :=
  FreeGroup.lift ![Γ.rotB, Γ.rotW]

@[simp]
theorem edgeAction_of_zero : Γ.edgeAction (FreeGroup.of 0) = Γ.rotB := by
  simp [edgeAction]

@[simp]
theorem edgeAction_of_one : Γ.edgeAction (FreeGroup.of 1) = Γ.rotW := by
  simp [edgeAction]

/-- The edges of a ribbon graph, with the action of `FreeGroup (Fin 2)` by the rotations. -/
-- Exposed so that the underlying finite set of `Γ.edges` is `Γ.E` by definition: the statements
-- of `edges_ρ_apply`, `edgesMap_hom_apply` and `homOfEdgesMap_edge` need it.
@[expose] def edges : Action FintypeCat.{u} (FreeGroup (Fin 2)) :=
  letI : MulAction (FreeGroup (Fin 2)) Γ.E := MulAction.compHom Γ.E Γ.edgeAction
  Action.FintypeCat.ofMulAction (FreeGroup (Fin 2)) (FintypeCat.of Γ.E)

/-- A group element acts on the edges through `edgeAction`. -/
@[simp]
theorem edges_ρ_apply (g : FreeGroup (Fin 2)) (e : Γ.edges.V) :
    ConcreteCategory.hom (Γ.edges.ρ g).asHom e = Γ.edgeAction g e :=
  (rfl)

variable {Γ} {Δ : BipartiteRibbonGraph.{u}}

/-- A map of edges which intertwines both rotations intertwines the whole action. -/
theorem edgeAction_semiconj {φ : Γ.E → Δ.E} (hB : Function.Semiconj φ Γ.rotB Δ.rotB)
    (hW : Function.Semiconj φ Γ.rotW Δ.rotW) (g : FreeGroup (Fin 2)) :
    Function.Semiconj φ (Γ.edgeAction g) (Δ.edgeAction g) := by
  induction g using FreeGroup.induction_on with
  | one => exact fun _ ↦ by simp
  | of i =>
    fin_cases i
    · simpa using hB
    · simpa using hW
  | inv_of i ih =>
    simp only [map_inv]
    exact ih.inverses_right (fun x ↦ by simp) (fun x ↦ by simp)
  | mul g h ihg ihh =>
    simp only [map_mul, Perm.coe_mul]
    exact ihg.comp_right ihh

/-- The equivariant map of edges induced by a morphism of ribbon graphs. -/
-- Exposed, like `edgeFunctor` which is built from it, so that `edgeFunctor_map` holds by `rfl`.
@[expose] def edgesMap (f : Γ ⟶ Δ) : Γ.edges ⟶ Δ.edges where
  hom := FintypeCat.homMk f.edge
  comm g := FintypeCat.hom_ext _ _ fun e ↦ by
    simp only [ConcreteCategory.comp_apply, edges_ρ_apply]
    exact edgeAction_semiconj f.map_rotB f.map_rotW g e

@[simp]
theorem edgesMap_hom_apply (f : Γ ⟶ Δ) (e : Γ.E) : (edgesMap f).hom e = f.edge e :=
  (rfl)

variable (Γ Δ) in
/-- A map of edges which intertwines the action is a morphism of ribbon graphs: the vertices are
the cycles of the rotations, so the map of edges induces the maps of vertices. -/
def homOfEdgesMap (φ : Γ.edges ⟶ Δ.edges) : Γ ⟶ Δ :=
  have hφ (g : FreeGroup (Fin 2)) (e : Γ.E) :
      φ.hom (Γ.edgeAction g e) = Δ.edgeAction g (φ.hom e) := by
    -- `φ.comm g` evaluated at `e`: each side's action is `edgeAction` by `edges_ρ_apply`, which
    -- holds by definition. It cannot be rewritten here, since `Γ.E` and the carrier of `Γ.edges`
    -- agree only up to unfolding `edges`.
    exact ConcreteCategory.congr_hom (φ.comm g) e
  have hB : Function.Semiconj φ.hom Γ.rotB Δ.rotB := fun e ↦ by
    simpa using hφ (FreeGroup.of 0) e
  have hW : Function.Semiconj φ.hom Γ.rotW Δ.rotW := fun e ↦ by
    simpa using hφ (FreeGroup.of 1) e
  { edge := φ.hom
    black := fun b ↦ Δ.blackEnd (φ.hom (Function.surjInv Γ.blackEnd_surjective b))
    white := fun w ↦ Δ.whiteEnd (φ.hom (Function.surjInv Γ.whiteEnd_surjective w))
    map_blackEnd := fun e ↦ by
      refine (Δ.blackEnd_eq_blackEnd_iff.mpr ?_)
      have h := Γ.blackEnd_eq_blackEnd_iff.mp
        (Function.surjInv_eq Γ.blackEnd_surjective (Γ.blackEnd e)).symm
      exact h.map hB
    map_whiteEnd := fun e ↦ by
      refine (Δ.whiteEnd_eq_whiteEnd_iff.mpr ?_)
      have h := Γ.whiteEnd_eq_whiteEnd_iff.mp
        (Function.surjInv_eq Γ.whiteEnd_surjective (Γ.whiteEnd e)).symm
      exact h.map hW
    map_rotB := hB
    map_rotW := hW }

@[simp]
theorem homOfEdgesMap_edge (φ : Γ.edges ⟶ Δ.edges) : (homOfEdgesMap Γ Δ φ).edge = φ.hom :=
  (rfl)

/-- The **edge functor**: a ribbon graph goes to its edges, with the action of `FreeGroup (Fin 2)`
by the black and white rotations. -/
-- Exposed so that the values of the functor are `edges` and `edgesMap` by definition: the
-- statements of `edgeFunctor_obj` and `edgeFunctor_map` need it.
@[expose] def edgeFunctor :
    BipartiteRibbonGraph.{u} ⥤ Action FintypeCat.{u} (FreeGroup (Fin 2)) where
  obj := edges
  map := edgesMap
  map_id Γ := Action.Hom.ext (FintypeCat.hom_ext _ _ fun e ↦ Hom.id_edge_apply (Γ := Γ) e)
  map_comp f g := Action.Hom.ext (FintypeCat.hom_ext _ _ fun e ↦ Hom.comp_edge_apply g f e)

@[simp] theorem edgeFunctor_obj (Γ : BipartiteRibbonGraph.{u}) : edgeFunctor.obj Γ = Γ.edges :=
  (rfl)

@[simp] theorem edgeFunctor_map (f : Γ ⟶ Δ) : edgeFunctor.map f = edgesMap f :=
  (rfl)

/-- The edge functor is fully faithful. -/
def edgeFunctorFullyFaithful : edgeFunctor.{u}.FullyFaithful where
  preimage {Γ Δ} φ := homOfEdgesMap Γ Δ φ
  map_preimage _ := Action.Hom.ext (FintypeCat.hom_ext _ _ fun _ ↦ rfl)
  preimage_map _ := hom_ext rfl

instance : edgeFunctor.{u}.Full := edgeFunctorFullyFaithful.full

instance : edgeFunctor.{u}.Faithful := edgeFunctorFullyFaithful.faithful

/-- The ribbon graph of a finite `FreeGroup (Fin 2)`-set: its edges are the points, and its black
and white vertices are the cycles of the generators `0` and `1`. -/
-- Exposed so that the edges of `ofAction A` are the points of `A` by definition: the statements
-- of `edgeAction_ofAction` and `edgesOfActionIso_hom_hom_apply` need it.
@[expose] def ofAction (A : Action FintypeCat.{u} (FreeGroup (Fin 2))) :
    BipartiteRibbonGraph.{u} :=
  letI := Fintype.ofFinite A.V
  letI := Classical.decEq A.V
  ofPerms A.V (MulAction.toPerm (FreeGroup.of 0 : FreeGroup (Fin 2)))
    (MulAction.toPerm (FreeGroup.of 1 : FreeGroup (Fin 2)))

variable (A : Action FintypeCat.{u} (FreeGroup (Fin 2)))

/-- The edges of the ribbon graph of a finite `FreeGroup (Fin 2)`-set are its points. -/
theorem ofAction_E : (ofAction A).E = A.V :=
  (rfl)

/-- The black rotation of the ribbon graph of a finite `FreeGroup (Fin 2)`-set is the action of
the generator `0`. -/
@[simp] theorem rotB_ofAction :
    (ofAction A).rotB = (MulAction.toPerm (FreeGroup.of 0 : FreeGroup (Fin 2)) : Perm A.V) :=
  (rfl)

/-- The white rotation of the ribbon graph of a finite `FreeGroup (Fin 2)`-set is the action of
the generator `1`. -/
@[simp] theorem rotW_ofAction :
    (ofAction A).rotW = (MulAction.toPerm (FreeGroup.of 1 : FreeGroup (Fin 2)) : Perm A.V) :=
  (rfl)

/-- The action on the edges of the ribbon graph of a finite `FreeGroup (Fin 2)`-set is the given
action. -/
@[simp] theorem edgeAction_ofAction :
    (ofAction A).edgeAction = MulAction.toPermHom (FreeGroup (Fin 2)) A.V :=
  FreeGroup.ext_hom _ _ fun i ↦ by
    fin_cases i
    · exact (edgeAction_of_zero _).trans ((rotB_ofAction A).trans
        (MulAction.toPermHom_apply _ _ _).symm)
    · exact (edgeAction_of_one _).trans ((rotW_ofAction A).trans
        (MulAction.toPermHom_apply _ _ _).symm)

/-- The edges of the ribbon graph of a finite `FreeGroup (Fin 2)`-set are that set. -/
def edgesOfActionIso : (ofAction A).edges ≅ A :=
  Action.mkIso (FintypeCat.equivEquivIso (Equiv.refl A.V)) fun g ↦
    FintypeCat.hom_ext _ _ fun e ↦ by
      simp only [ConcreteCategory.comp_apply, edges_ρ_apply, edgeAction_ofAction]
      -- Both sides are `g • e` for Mathlib's `Action.instMulAction` on `A.V`, which is `A.ρ g`
      -- applied to `e` by definition, and `edgesOfActionIso` is the identity on points.
      rfl

/-- The isomorphism `edgesOfActionIso` is the identity on points. -/
@[simp] theorem edgesOfActionIso_hom_hom_apply (e : A.V) :
    ConcreteCategory.hom (edgesOfActionIso A).hom.hom e = e :=
  (rfl)

instance : edgeFunctor.{u}.EssSurj where
  mem_essImage A := ⟨ofAction A, ⟨edgesOfActionIso A⟩⟩

instance : edgeFunctor.{u}.IsEquivalence where

/-- **Finite bipartite ribbon graphs are finite `FreeGroup (Fin 2)`-sets**: the edge functor is an
equivalence of categories. -/
def edgeEquivalence : BipartiteRibbonGraph.{u} ≌ Action FintypeCat.{u} (FreeGroup (Fin 2)) :=
  edgeFunctor.asEquivalence

@[simp] theorem edgeEquivalence_functor : edgeEquivalence.{u}.functor = edgeFunctor :=
  (rfl)

/-! ### Isomorphisms of ribbon graphs and of edge actions -/

/-- An isomorphism of ribbon graphs is an isomorphism of the category. -/
def Iso.toCatIso (f : Γ.Iso Δ) : Γ ≅ Δ where
  hom := f.toHom
  inv := f.symm.toHom
  hom_inv_id := hom_ext (funext fun e ↦ by simp)
  inv_hom_id := hom_ext (funext fun e ↦ by simp)

@[simp]
theorem Iso.toCatIso_hom_edge (f : Γ.Iso Δ) : f.toCatIso.hom.edge = f.edge :=
  funext f.toHom_edge_apply

@[simp]
theorem Iso.toCatIso_inv_edge (f : Γ.Iso Δ) : f.toCatIso.inv.edge = f.symm.edge :=
  funext f.symm.toHom_edge_apply

/-- The edge map of the inverse of a categorical isomorphism undoes that of the isomorphism. -/
@[simp]
theorem inv_edge_hom_edge (i : Γ ≅ Δ) (e : Γ.E) : i.inv.edge (i.hom.edge e) = e := by
  rw [← Hom.comp_edge_apply, ← comp_eq_comp, i.hom_inv_id, id_eq_id, Hom.id_edge_apply]

/-- The edge map of a categorical isomorphism undoes that of its inverse. -/
@[simp]
theorem hom_edge_inv_edge (i : Γ ≅ Δ) (e : Δ.E) : i.hom.edge (i.inv.edge e) = e := by
  rw [← Hom.comp_edge_apply, ← comp_eq_comp, i.inv_hom_id, id_eq_id, Hom.id_edge_apply]

/-- The edge map of a categorical isomorphism of ribbon graphs, as an equivalence. -/
def edgeEquivOfIso (i : Γ ≅ Δ) : Γ.E ≃ Δ.E where
  toFun := i.hom.edge
  invFun := i.inv.edge
  left_inv := inv_edge_hom_edge i
  right_inv := hom_edge_inv_edge i

@[simp]
theorem edgeEquivOfIso_apply (i : Γ ≅ Δ) (e : Γ.E) : edgeEquivOfIso i e = i.hom.edge e :=
  (rfl)

@[simp]
theorem edgeEquivOfIso_symm_apply (i : Γ ≅ Δ) (e : Δ.E) :
    (edgeEquivOfIso i).symm e = i.inv.edge e :=
  (rfl)

/-- **Isomorphisms of ribbon graphs are the isomorphisms of the category.** -/
def isoEquivIso : Γ.Iso Δ ≃ (Γ ≅ Δ) where
  toFun := Iso.toCatIso
  invFun i := Iso.ofEdge (edgeEquivOfIso i)
    (fun e ↦ i.hom.map_rotB e : Function.Semiconj (edgeEquivOfIso i) Γ.rotB Δ.rotB)
    (fun e ↦ i.hom.map_rotW e : Function.Semiconj (edgeEquivOfIso i) Γ.rotW Δ.rotW)
  left_inv f := Iso.ext (Equiv.ext fun e ↦
    (DFunLike.congr_fun (Iso.ofEdge_edge _ _ _) e).trans (congrFun (Iso.toCatIso_hom_edge f) e))
  right_inv _ := CategoryTheory.Iso.ext (hom_ext (funext fun e ↦
    (congrFun (Iso.toCatIso_hom_edge _) e).trans (DFunLike.congr_fun (Iso.ofEdge_edge _ _ _) e)))

@[simp]
theorem isoEquivIso_apply_hom_edge (f : Γ.Iso Δ) : (isoEquivIso f).hom.edge = f.edge :=
  Iso.toCatIso_hom_edge f

@[simp]
theorem isoEquivIso_symm_apply_edge (i : Γ ≅ Δ) : (isoEquivIso.symm i).edge = edgeEquivOfIso i :=
  Iso.ofEdge_edge _ _ _

/-- **Isomorphisms of ribbon graphs are isomorphisms of their edge actions.** -/
def isoEquivIsoEdges : Γ.Iso Δ ≃ (edgeFunctor.obj Γ ≅ edgeFunctor.obj Δ) :=
  isoEquivIso.trans edgeFunctorFullyFaithful.isoEquiv

/-- An isomorphism of ribbon graphs acts on the edge actions by its edge map. -/
@[simp]
theorem isoEquivIsoEdges_hom_hom_apply (f : Γ.Iso Δ) (e : (edgeFunctor.obj Γ).V) :
    ConcreteCategory.hom (isoEquivIsoEdges f).hom.hom e = f.edge e := by
  rw [isoEquivIsoEdges, Equiv.trans_apply, Functor.FullyFaithful.isoEquiv_apply,
    Functor.mapIso_hom]
  -- `edgeFunctor.map` is `edgesMap` (`edgeFunctor_map`), whose carrier `edgeFunctor.obj Γ` is
  -- `Γ.edges` only up to unfolding, so the last two steps are applied as terms.
  exact (edgesMap_hom_apply _ e).trans (congrFun (isoEquivIso_apply_hom_edge f) e)

/-- An isomorphism of edge actions comes from the isomorphism of ribbon graphs with the same edge
map. -/
@[simp]
theorem isoEquivIsoEdges_symm_apply_edge_apply (i : edgeFunctor.obj Γ ≅ edgeFunctor.obj Δ)
    (e : Γ.E) : (isoEquivIsoEdges.symm i).edge e = ConcreteCategory.hom i.hom.hom e := by
  rw [isoEquivIsoEdges, Equiv.symm_trans_apply, isoEquivIso_symm_apply_edge, edgeEquivOfIso_apply,
    Functor.FullyFaithful.isoEquiv_symm_apply, Functor.FullyFaithful.preimageIso_hom]
  -- The preimage under the edge functor is `homOfEdgesMap`, by `edgeFunctorFullyFaithful`.
  exact congrFun (homOfEdgesMap_edge _) e

/-- **Two ribbon graphs are isomorphic exactly when their edge actions are.** -/
theorem nonempty_iso_iff_edges : Nonempty (Γ.Iso Δ) ↔ Nonempty (Γ.edges ≅ Δ.edges) :=
  isoEquivIsoEdges.nonempty_congr

/-! ### Automorphisms -/

variable (Γ) in
/-- The automorphisms of a ribbon graph are its automorphisms in the category. -/
def autMulEquivAut : Γ.Aut ≃* CategoryTheory.Aut Γ where
  toEquiv := isoEquivIso.trans CategoryTheory.Aut.isoEquiv.symm
  map_mul' _ _ := congrArg CategoryTheory.Aut.of (CategoryTheory.Iso.ext (hom_ext (funext fun e ↦
    by simp)))

/-- The automorphism in the category of an automorphism of a ribbon graph is `isoEquivIso` of it. -/
theorem autMulEquivAut_apply_asIso (f : Γ.Aut) : (autMulEquivAut Γ f).asIso = isoEquivIso f :=
  -- `autMulEquivAut` is `isoEquivIso` followed by Mathlib's `Aut.isoEquiv.symm`.
  CategoryTheory.Aut.isoEquiv_symm_apply_asIso (isoEquivIso f)

/-- The automorphism in the category of an automorphism has its edge permutation. -/
@[simp]
theorem autMulEquivAut_apply_hom_edge (f : Γ.Aut) :
    (autMulEquivAut Γ f).asIso.hom.edge = f.edge := by
  rw [autMulEquivAut_apply_asIso, isoEquivIso_apply_hom_edge]

/-- The automorphism of a ribbon graph of an automorphism in the category has the edge
equivalence of its underlying isomorphism. -/
@[simp]
theorem autMulEquivAut_symm_apply_edge (a : CategoryTheory.Aut Γ) :
    ((autMulEquivAut Γ).symm a).edge = edgeEquivOfIso a.asIso :=
  -- `(autMulEquivAut Γ).symm` is `Aut.isoEquiv` followed by `isoEquivIso.symm`.
  isoEquivIso_symm_apply_edge a.asIso

variable (Γ) in
/-- **Automorphisms of a ribbon graph are automorphisms of its edge action**, through Mathlib's
`CategoryTheory.Functor.FullyFaithful.autMulEquivOfFullyFaithful` for the edge functor. -/
noncomputable def autMulEquivAutEdges : Γ.Aut ≃* CategoryTheory.Aut (edgeFunctor.obj Γ) :=
  (autMulEquivAut Γ).trans (edgeFunctorFullyFaithful.autMulEquivOfFullyFaithful Γ)

/-- The automorphism of the edge action of an automorphism is the isomorphism of edge actions
`isoEquivIsoEdges` of it. -/
theorem autMulEquivAutEdges_asIso (f : Γ.Aut) :
    (autMulEquivAutEdges Γ f).asIso = isoEquivIsoEdges f := by
  refine CategoryTheory.Iso.ext ?_
  rw [autMulEquivAutEdges, MulEquiv.trans_apply,
    Functor.FullyFaithful.autMulEquivOfFullyFaithful_apply_asIso_hom, autMulEquivAut_apply_asIso,
    isoEquivIsoEdges, Equiv.trans_apply, Functor.FullyFaithful.isoEquiv_apply, Functor.mapIso_hom]

/-- An automorphism acts on the edge action by its edge permutation. -/
@[simp]
theorem autMulEquivAutEdges_asIso_hom_hom_apply (f : Γ.Aut) (e : (edgeFunctor.obj Γ).V) :
    ConcreteCategory.hom (autMulEquivAutEdges Γ f).asIso.hom.hom e = f.edge e := by
  rw [autMulEquivAutEdges_asIso]
  exact isoEquivIsoEdges_hom_hom_apply f e

/-- An automorphism of the edge action comes from the automorphism of the ribbon graph with the same
edge permutation. -/
@[simp]
theorem autMulEquivAutEdges_symm_apply_edge_apply (a : CategoryTheory.Aut (edgeFunctor.obj Γ))
    (e : Γ.E) :
    ((autMulEquivAutEdges Γ).symm a).edge e = ConcreteCategory.hom a.asIso.hom.hom e := by
  rw [autMulEquivAutEdges, MulEquiv.symm_trans_apply, autMulEquivAut_symm_apply_edge,
    edgeEquivOfIso_apply, Functor.FullyFaithful.autMulEquivOfFullyFaithful_symm_apply_asIso_hom]
  -- The preimage under the edge functor is `homOfEdgesMap`, by `edgeFunctorFullyFaithful`.
  exact congrFun (homOfEdgesMap_edge _) e

/-! ### Connectedness -/

variable (Γ) in
/-- The image of the edge action is the rotation group. -/
theorem range_edgeAction : Γ.edgeAction.range = Γ.rotationGroup := by
  rw [edgeAction, FreeGroup.range_lift_eq_closure, Matrix.range_cons_cons_empty,
    closure_pair_eq_rotationGroup]

/-- A group element acts on the edges through `edgeAction`, as a `MulAction`. -/
@[simp]
theorem edges_smul_apply (g : FreeGroup (Fin 2)) (e : Γ.edges.V) : g • e = Γ.edgeAction g e :=
  -- The action on `Γ.edges.V` is `Γ.edges.ρ g`, by definition of `Action.instMulActionV`.
  edges_ρ_apply Γ g e

variable (Γ) in
/-- **Connected ribbon graphs are the nonempty transitive `FreeGroup (Fin 2)`-sets**: a graph is
connected exactly when it has an edge and its edge action is transitive. -/
theorem isConnected_iff_nonempty_and_isPretransitive :
    Γ.IsConnected ↔ Nonempty Γ.E ∧ MulAction.IsPretransitive (FreeGroup (Fin 2)) Γ.edges.V := by
  rw [isConnected_def]
  refine and_congr Iff.rfl ⟨fun ⟨h⟩ ↦ ⟨fun e e' ↦ ?_⟩, fun ⟨h⟩ ↦ ⟨fun e e' ↦ ?_⟩⟩
  · obtain ⟨⟨σ, hσ⟩, hσe⟩ := h e e'
    rw [← range_edgeAction] at hσ
    obtain ⟨w, rfl⟩ := hσ
    -- The rotation group acts on edges by its underlying permutations (`Subgroup.mk_smul`,
    -- `Equiv.Perm.smul_def`); this is applied by definition, since `e` is a point of
    -- `Γ.edges.V`, which is `Γ.E` only up to unfolding `edges`.
    exact ⟨w, (edges_smul_apply w e).trans hσe⟩
  · obtain ⟨w, hw⟩ := h e e'
    -- As above, the permutation `Γ.edgeAction w` acts on `e` by `edges_smul_apply`.
    exact ⟨⟨Γ.edgeAction w, range_edgeAction Γ ▸ ⟨w, rfl⟩⟩, (edges_smul_apply w e).symm.trans hw⟩


end BipartiteRibbonGraph

end TauCeti
