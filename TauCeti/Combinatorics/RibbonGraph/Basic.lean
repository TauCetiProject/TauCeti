/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Order.Setoid.Basic
public import TauCeti.GroupTheory.Perm.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Finite bipartite ribbon graphs

A finite bipartite ribbon graph consists of a finite set of edges, finite sets of black and white
vertices, an endpoint of each colour for every edge, and a cyclic order on the edges incident to
each vertex.  The cyclic orders are encoded by two permutations of the common edge set.  The two
endpoint maps are surjective, which excludes isolated vertices, and requiring each incidence
fibre to be a single cycle makes the encoding extensional: there is no unused cyclic-order data
away from the incident edges.

The product of the two vertex rotations determines the face permutation, whose orbits are the
faces.  Gluing a disc into each face gives a closed oriented surface, one for each connected
component, and `eulerChar` is its Euler characteristic `|B| + |W| - |E| + |F|`.  This file also
provides morphisms, isomorphisms, automorphisms, connected components, vertex and face degrees,
the vertex counts as cycle counts of the two rotations, the three degree-sum formulas, and the
copy of a ribbon graph in a higher universe.

## References

* S. K. Lando, A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia of
  Mathematical Sciences 141, Springer, 2004, Chapter 1.
-/

open Equiv

public section

namespace TauCeti

universe u

/-- A finite bipartite ribbon graph, encoded by its two endpoint maps and the cyclic rotations of
the common edge set around black and white vertices. -/
structure BipartiteRibbonGraph : Type (u + 1) where
  /-- The finite type of edges. -/
  E : Type u
  /-- The finite type of black vertices. -/
  B : Type u
  /-- The finite type of white vertices. -/
  W : Type u
  /-- Finiteness of the edge set. -/
  fintypeE : Fintype E
  /-- Finiteness of the black vertex set. -/
  fintypeB : Fintype B
  /-- Finiteness of the white vertex set. -/
  fintypeW : Fintype W
  /-- Decidable equality on edges. -/
  decidableEqE : DecidableEq E
  /-- Decidable equality on black vertices. -/
  decidableEqB : DecidableEq B
  /-- Decidable equality on white vertices. -/
  decidableEqW : DecidableEq W
  /-- The black endpoint of an edge. -/
  blackEnd : E → B
  /-- The white endpoint of an edge. -/
  whiteEnd : E → W
  /-- The cyclic rotation of edges around their black endpoints. -/
  rotB : Equiv.Perm E
  /-- The cyclic rotation of edges around their white endpoints. -/
  rotW : Equiv.Perm E
  /-- Every black vertex is incident to an edge. -/
  blackEnd_surjective : Function.Surjective blackEnd
  /-- Every white vertex is incident to an edge. -/
  whiteEnd_surjective : Function.Surjective whiteEnd
  /-- The black rotation is a single cycle on every black incidence fibre. -/
  isCycleOn_rotB : ∀ b, rotB.IsCycleOn (blackEnd ⁻¹' {b})
  /-- The white rotation is a single cycle on every white incidence fibre. -/
  isCycleOn_rotW : ∀ w, rotW.IsCycleOn (whiteEnd ⁻¹' {w})

namespace BipartiteRibbonGraph

attribute [instance] fintypeE fintypeB fintypeW decidableEqE decidableEqB decidableEqW

variable (Γ : BipartiteRibbonGraph.{u})

/-- The black rotation preserves black endpoints. -/
@[simp]
theorem blackEnd_rotB (e : Γ.E) : Γ.blackEnd (Γ.rotB e) = Γ.blackEnd e := by
  simpa using (Γ.isCycleOn_rotB (Γ.blackEnd e)).apply_mem_iff (x := e)

/-- The white rotation preserves white endpoints. -/
@[simp]
theorem whiteEnd_rotW (e : Γ.E) : Γ.whiteEnd (Γ.rotW e) = Γ.whiteEnd e := by
  simpa using (Γ.isCycleOn_rotW (Γ.whiteEnd e)).apply_mem_iff (x := e)

/-- Two edges share their black end exactly when they lie in one cycle of the black rotation:
the black vertices are the cycles of `rotB`. -/
theorem blackEnd_eq_blackEnd_iff {e e' : Γ.E} :
    Γ.blackEnd e = Γ.blackEnd e' ↔ Γ.rotB.SameCycle e e' :=
  ⟨fun h ↦ (Γ.isCycleOn_rotB (Γ.blackEnd e')).2 (by simpa using h) (by simp),
    fun h ↦ h.apply_eq_of_apply_eq Γ.blackEnd_rotB⟩

/-- Two edges share their white end exactly when they lie in one cycle of the white rotation:
the white vertices are the cycles of `rotW`. -/
theorem whiteEnd_eq_whiteEnd_iff {e e' : Γ.E} :
    Γ.whiteEnd e = Γ.whiteEnd e' ↔ Γ.rotW.SameCycle e e' :=
  ⟨fun h ↦ (Γ.isCycleOn_rotW (Γ.whiteEnd e')).2 (by simpa using h) (by simp),
    fun h ↦ h.apply_eq_of_apply_eq Γ.whiteEnd_rotW⟩

/-- The black vertices are the cycles of the black rotation, fixed points included. -/
theorem orbitCount_rotB : orbitCount Γ.rotB = Fintype.card Γ.B := by
  rw [orbitCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Quotient.congrRight fun _ _ ↦ Γ.blackEnd_eq_blackEnd_iff.symm).trans
    (Setoid.quotientKerEquivOfSurjective Γ.blackEnd Γ.blackEnd_surjective))

/-- The white vertices are the cycles of the white rotation, fixed points included. -/
theorem orbitCount_rotW : orbitCount Γ.rotW = Fintype.card Γ.W := by
  rw [orbitCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Quotient.congrRight fun _ _ ↦ Γ.whiteEnd_eq_whiteEnd_iff.symm).trans
    (Setoid.quotientKerEquivOfSurjective Γ.whiteEnd Γ.whiteEnd_surjective))

/-! ### Permutations, faces, and connected components -/

/-- The face permutation of a bipartite ribbon graph.  The inverse matches the product-one
convention `facePerm * rotW * rotB = 1`. -/
@[expose] def facePerm : Equiv.Perm Γ.E :=
  (Γ.rotW * Γ.rotB)⁻¹

/-- The face permutation is the inverse of the product of the two vertex rotations. -/
theorem facePerm_def : Γ.facePerm = (Γ.rotW * Γ.rotB)⁻¹ := (rfl)

/-- The face permutation follows the product-one convention `facePerm * rotW * rotB = 1`. -/
@[simp]
theorem facePerm_mul_rotW_mul_rotB : Γ.facePerm * Γ.rotW * Γ.rotB = 1 := by
  simp [facePerm, mul_assoc]

/-- A face is an orbit of the face permutation on edges. -/
abbrev Face : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm)

/-- The faces of a finite bipartite ribbon graph form a finite type, computably: lying in the same
face is decided by iterating the face permutation. -/
instance : Fintype Γ.Face :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle Γ.facePerm)))

/-- Equality of faces of a finite bipartite ribbon graph is decidable. -/
instance instDecidableEqFace : DecidableEq Γ.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle Γ.facePerm)))

/-- The subgroup of edge permutations generated by the two vertex rotations. -/
def rotationGroup : Subgroup (Equiv.Perm Γ.E) :=
  Subgroup.closure {Γ.rotB, Γ.rotW}

/-- The rotation group is generated by the two vertex rotations. -/
theorem closure_pair_eq_rotationGroup :
    Subgroup.closure {Γ.rotB, Γ.rotW} = Γ.rotationGroup := (rfl)

/-- The black rotation lies in the rotation group. -/
@[simp] theorem rotB_mem_rotationGroup : Γ.rotB ∈ Γ.rotationGroup :=
  Subgroup.subset_closure (by simp)

/-- The white rotation lies in the rotation group. -/
@[simp] theorem rotW_mem_rotationGroup : Γ.rotW ∈ Γ.rotationGroup :=
  Subgroup.subset_closure (by simp)

/-- A connected component is an orbit of the group generated by the two vertex rotations. -/
abbrev ConnectedComponent : Type u :=
  MulAction.orbitRel.Quotient Γ.rotationGroup Γ.E

/-- The connected components of a finite bipartite ribbon graph form a finite type. -/
noncomputable instance : Fintype Γ.ConnectedComponent := Fintype.ofFinite _

/-- A bipartite ribbon graph is connected when it has an edge and its two rotations act jointly
transitively on the edge set. -/
def IsConnected : Prop :=
  Nonempty Γ.E ∧ MulAction.IsPretransitive Γ.rotationGroup Γ.E

/-- Connectedness of a bipartite ribbon graph: it has an edge, and the two rotations act
jointly transitively on the edges. -/
theorem isConnected_def :
    Γ.IsConnected ↔ Nonempty Γ.E ∧ MulAction.IsPretransitive Γ.rotationGroup Γ.E := Iff.rfl

/-- A ribbon graph is connected exactly when it has one connected component. -/
theorem isConnected_iff_card_connectedComponent_eq_one :
    Γ.IsConnected ↔ Fintype.card Γ.ConnectedComponent = 1 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hE, hΓ⟩
    exact ⟨(MulAction.pretransitive_iff_subsingleton_quotient _ _).mp hΓ,
      (nonempty_quotient_iff _).mpr hE⟩
  · rintro ⟨hsub, hne⟩
    exact ⟨(nonempty_quotient_iff _).mp hne,
      (MulAction.pretransitive_iff_subsingleton_quotient _ _).mpr hsub⟩

/-! ### Degrees and Euler characteristic -/

/-- The degree of a black vertex is the number of incident edges. -/
def blackDegree (b : Γ.B) : ℕ :=
  Fintype.card {e : Γ.E // Γ.blackEnd e = b}

/-- The degree of a black vertex is the number of edges whose black end it is. -/
theorem blackDegree_def (b : Γ.B) :
    Γ.blackDegree b = Fintype.card {e : Γ.E // Γ.blackEnd e = b} := (rfl)

/-- The degree of a white vertex is the number of incident edges. -/
def whiteDegree (w : Γ.W) : ℕ :=
  Fintype.card {e : Γ.E // Γ.whiteEnd e = w}

/-- The degree of a white vertex is the number of edges whose white end it is. -/
theorem whiteDegree_def (w : Γ.W) :
    Γ.whiteDegree w = Fintype.card {e : Γ.E // Γ.whiteEnd e = w} := (rfl)

/-- The degree of a face of `Γ`: the number of edges in that orbit of `facePerm`. -/
def faceDegree (f : Γ.Face) : ℕ := Fintype.card {e : Γ.E // (Quotient.mk'' e : Γ.Face) = f}

/-- The degree of a face is the number of edges belonging to that face orbit. -/
theorem faceDegree_def (f : Γ.Face) :
    Γ.faceDegree f = Fintype.card {e : Γ.E // (Quotient.mk'' e : Γ.Face) = f} := (rfl)

/-- Every black vertex has positive degree. -/
theorem blackDegree_pos (b : Γ.B) : 0 < Γ.blackDegree b := by
  obtain ⟨e, he⟩ := Γ.blackEnd_surjective b
  exact Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩

/-- Every white vertex has positive degree. -/
theorem whiteDegree_pos (w : Γ.W) : 0 < Γ.whiteDegree w := by
  obtain ⟨e, he⟩ := Γ.whiteEnd_surjective w
  exact Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩

/-- Every face orbit is nonempty, so every face has positive degree. -/
theorem faceDegree_pos (f : Γ.Face) : 0 < Γ.faceDegree f := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep f
  exact Fintype.card_pos_iff.mpr ⟨⟨e, rfl⟩⟩

/-- The sum of the black vertex degrees is the number of edges. -/
theorem sum_blackDegree : ∑ b, Γ.blackDegree b = Fintype.card Γ.E := by
  simp only [blackDegree]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.blackEnd)

/-- The sum of the white vertex degrees is the number of edges. -/
theorem sum_whiteDegree : ∑ w, Γ.whiteDegree w = Fintype.card Γ.E := by
  simp only [whiteDegree]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.whiteEnd)

/-- Every edge belongs to a unique face orbit, so the face degrees sum to `|E|`. -/
theorem sum_faceDegree : ∑ f, Γ.faceDegree f = Fintype.card Γ.E := by
  simpa [faceDegree, ← Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun e : Γ.E ↦ (Quotient.mk'' e : Γ.Face))

/-- The number of faces, counting every orbit of the face permutation. -/
@[expose] def faceCount : ℕ :=
  Fintype.card Γ.Face

/-- The number of faces is the number of orbits of the face permutation. -/
theorem faceCount_def : Γ.faceCount = Fintype.card Γ.Face := (rfl)

/-- The Euler characteristic `|B| + |W| + F - |E|` of the closed oriented surface obtained by
gluing a disc into each face of the ribbon graph (a disjoint union of closed surfaces when the
graph is disconnected). -/
@[expose] def eulerChar : ℤ :=
  Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount - Fintype.card Γ.E

/-- The Euler characteristic counts vertices of both colours and faces against edges. -/
theorem eulerChar_def :
    Γ.eulerChar = Fintype.card Γ.B + Fintype.card Γ.W + Γ.faceCount - Fintype.card Γ.E := (rfl)

/-! ### Morphisms and isomorphisms -/

/-- A morphism of bipartite ribbon graphs maps edges and both colours of vertices, preserving
incidences and intertwining both rotations. -/
structure Hom (Δ : BipartiteRibbonGraph) where
  /-- The map on edges. -/
  edge : Γ.E → Δ.E
  /-- The map on black vertices. -/
  black : Γ.B → Δ.B
  /-- The map on white vertices. -/
  white : Γ.W → Δ.W
  /-- Black incidence is preserved. -/
  map_blackEnd : ∀ e, Δ.blackEnd (edge e) = black (Γ.blackEnd e)
  /-- White incidence is preserved. -/
  map_whiteEnd : ∀ e, Δ.whiteEnd (edge e) = white (Γ.whiteEnd e)
  /-- The black rotations are intertwined. -/
  map_rotB : Function.Semiconj edge Γ.rotB Δ.rotB
  /-- The white rotations are intertwined. -/
  map_rotW : Function.Semiconj edge Γ.rotW Δ.rotW

attribute [simp] Hom.map_blackEnd Hom.map_whiteEnd Hom.map_rotB Hom.map_rotW

namespace Hom

variable {Γ Δ Θ Ξ : BipartiteRibbonGraph}

/-- The identity morphism of a bipartite ribbon graph. -/
@[refl]
def id (Γ : BipartiteRibbonGraph) : Γ.Hom Γ where
  edge := fun e ↦ e
  black := fun b ↦ b
  white := fun w ↦ w
  map_blackEnd _ := rfl
  map_whiteEnd _ := rfl
  map_rotB _ := rfl
  map_rotW _ := rfl

/-- Composition of morphisms of bipartite ribbon graphs. -/
def comp (g : Δ.Hom Θ) (f : Γ.Hom Δ) : Γ.Hom Θ where
  edge := g.edge ∘ f.edge
  black := g.black ∘ f.black
  white := g.white ∘ f.white
  map_blackEnd x := by rw [Function.comp_apply, g.map_blackEnd, f.map_blackEnd,
    Function.comp_apply]
  map_whiteEnd x := by rw [Function.comp_apply, g.map_whiteEnd, f.map_whiteEnd,
    Function.comp_apply]
  map_rotB x := by rw [Function.comp_apply, f.map_rotB, g.map_rotB, Function.comp_apply]
  map_rotW x := by rw [Function.comp_apply, f.map_rotW, g.map_rotW, Function.comp_apply]

/-- The identity morphism fixes every edge. -/
@[simp] theorem id_edge_apply (e : Γ.E) : (id Γ).edge e = e := (rfl)

/-- The identity morphism fixes every black vertex. -/
@[simp] theorem id_black_apply (b : Γ.B) : (id Γ).black b = b := (rfl)

/-- The identity morphism fixes every white vertex. -/
@[simp] theorem id_white_apply (w : Γ.W) : (id Γ).white w = w := (rfl)

/-- A composite morphism maps an edge by the two edge maps in turn. -/
@[simp] theorem comp_edge_apply (g : Δ.Hom Θ) (f : Γ.Hom Δ) (e : Γ.E) :
    (comp g f).edge e = g.edge (f.edge e) := (rfl)

/-- A composite morphism maps a black vertex by the two black-vertex maps in turn. -/
@[simp] theorem comp_black_apply (g : Δ.Hom Θ) (f : Γ.Hom Δ) (b : Γ.B) :
    (comp g f).black b = g.black (f.black b) := (rfl)

/-- A composite morphism maps a white vertex by the two white-vertex maps in turn. -/
@[simp] theorem comp_white_apply (g : Δ.Hom Θ) (f : Γ.Hom Δ) (w : Γ.W) :
    (comp g f).white w = g.white (f.white w) := (rfl)

/-- A morphism is determined by its edge map: every vertex is the end of an edge. -/
@[ext]
theorem ext {f g : Γ.Hom Δ} (hedge : f.edge = g.edge) : f = g := by
  have hblack : f.black = g.black := by
    funext b
    obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
    rw [← f.map_blackEnd, ← g.map_blackEnd, hedge]
  have hwhite : f.white = g.white := by
    funext w
    obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective w
    rw [← f.map_whiteEnd, ← g.map_whiteEnd, hedge]
  cases f
  cases g
  simp_all

/-- The identity morphism is a left identity for composition. -/
@[simp] theorem id_comp (f : Γ.Hom Δ) : comp (id Δ) f = f := by
  apply ext
  rfl

/-- The identity morphism is a right identity for composition. -/
@[simp] theorem comp_id (f : Γ.Hom Δ) : comp f (id Γ) = f := by
  apply ext
  rfl

/-- Composition of morphisms is associative. -/
theorem comp_assoc (h : Θ.Hom Ξ) (g : Δ.Hom Θ) (f : Γ.Hom Δ) :
    comp h (comp g f) = comp (comp h g) f := by
  ext
  rfl

end Hom

/-- An isomorphism of bipartite ribbon graphs is an equivalence on edges and on each colour of
vertices that preserves incidences and intertwines both rotations. -/
structure Iso (Δ : BipartiteRibbonGraph) where
  /-- The equivalence on edges. -/
  edge : Γ.E ≃ Δ.E
  /-- The equivalence on black vertices. -/
  black : Γ.B ≃ Δ.B
  /-- The equivalence on white vertices. -/
  white : Γ.W ≃ Δ.W
  /-- Black incidence is preserved. -/
  map_blackEnd : ∀ e, Δ.blackEnd (edge e) = black (Γ.blackEnd e)
  /-- White incidence is preserved. -/
  map_whiteEnd : ∀ e, Δ.whiteEnd (edge e) = white (Γ.whiteEnd e)
  /-- The black rotations are intertwined. -/
  map_rotB : Function.Semiconj edge Γ.rotB Δ.rotB
  /-- The white rotations are intertwined. -/
  map_rotW : Function.Semiconj edge Γ.rotW Δ.rotW

attribute [simp] Iso.map_blackEnd Iso.map_whiteEnd Iso.map_rotB Iso.map_rotW

/-- The morphism underlying an isomorphism of bipartite ribbon graphs. -/
def Iso.toHom {Γ Δ : BipartiteRibbonGraph} (f : Γ.Iso Δ) : Γ.Hom Δ where
  edge := f.edge
  black := f.black
  white := f.white
  map_blackEnd := f.map_blackEnd
  map_whiteEnd := f.map_whiteEnd
  map_rotB := f.map_rotB
  map_rotW := f.map_rotW

/-- The morphism underlying an isomorphism has the same edge map. -/
@[simp] theorem Iso.toHom_edge_apply {Γ Δ : BipartiteRibbonGraph} (f : Γ.Iso Δ)
    (e : Γ.E) : f.toHom.edge e = f.edge e := (rfl)

/-- The morphism underlying an isomorphism has the same black-vertex map. -/
@[simp] theorem Iso.toHom_black_apply {Γ Δ : BipartiteRibbonGraph} (f : Γ.Iso Δ)
    (b : Γ.B) : f.toHom.black b = f.black b := (rfl)

/-- The morphism underlying an isomorphism has the same white-vertex map. -/
@[simp] theorem Iso.toHom_white_apply {Γ Δ : BipartiteRibbonGraph} (f : Γ.Iso Δ)
    (w : Γ.W) : f.toHom.white w = f.white w := (rfl)

namespace Iso

variable {Γ Δ Θ Ξ : BipartiteRibbonGraph}

/-- The identity isomorphism. -/
@[refl]
def refl (Γ : BipartiteRibbonGraph) : Γ.Iso Γ where
  edge := Equiv.refl _
  black := Equiv.refl _
  white := Equiv.refl _
  map_blackEnd _ := rfl
  map_whiteEnd _ := rfl
  map_rotB _ := rfl
  map_rotW _ := rfl

/-- The inverse of a ribbon-graph isomorphism. -/
@[symm]
def symm (f : Γ.Iso Δ) : Δ.Iso Γ where
  edge := f.edge.symm
  black := f.black.symm
  white := f.white.symm
  map_blackEnd x := f.black.injective <| by
    rw [← f.map_blackEnd, f.edge.apply_symm_apply, f.black.apply_symm_apply]
  map_whiteEnd x := f.white.injective <| by
    rw [← f.map_whiteEnd, f.edge.apply_symm_apply, f.white.apply_symm_apply]
  map_rotB x := f.edge.injective <| by
    rw [f.map_rotB, f.edge.apply_symm_apply, f.edge.apply_symm_apply]
  map_rotW x := f.edge.injective <| by
    rw [f.map_rotW, f.edge.apply_symm_apply, f.edge.apply_symm_apply]

/-- Composition of ribbon-graph isomorphisms. -/
@[trans]
def trans (f : Γ.Iso Δ) (g : Δ.Iso Θ) : Γ.Iso Θ where
  edge := f.edge.trans g.edge
  black := f.black.trans g.black
  white := f.white.trans g.white
  map_blackEnd x := by rw [Equiv.trans_apply, g.map_blackEnd, f.map_blackEnd, Equiv.trans_apply]
  map_whiteEnd x := by rw [Equiv.trans_apply, g.map_whiteEnd, f.map_whiteEnd, Equiv.trans_apply]
  map_rotB x := by rw [Equiv.trans_apply, f.map_rotB, g.map_rotB, Equiv.trans_apply]
  map_rotW x := by rw [Equiv.trans_apply, f.map_rotW, g.map_rotW, Equiv.trans_apply]

/-- The identity isomorphism fixes every edge. -/
@[simp] theorem refl_edge_apply (e : Γ.E) : (refl Γ).edge e = e := (rfl)

/-- The identity isomorphism fixes every black vertex. -/
@[simp] theorem refl_black_apply (b : Γ.B) : (refl Γ).black b = b := (rfl)

/-- The identity isomorphism fixes every white vertex. -/
@[simp] theorem refl_white_apply (w : Γ.W) : (refl Γ).white w = w := (rfl)

/-- The inverse isomorphism maps edges by the inverse edge equivalence. -/
@[simp] theorem symm_edge_apply (f : Γ.Iso Δ) (e : Δ.E) :
    f.symm.edge e = f.edge.symm e := (rfl)

/-- The inverse isomorphism maps black vertices by the inverse black-vertex equivalence. -/
@[simp] theorem symm_black_apply (f : Γ.Iso Δ) (b : Δ.B) :
    f.symm.black b = f.black.symm b := (rfl)

/-- The inverse isomorphism maps white vertices by the inverse white-vertex equivalence. -/
@[simp] theorem symm_white_apply (f : Γ.Iso Δ) (w : Δ.W) :
    f.symm.white w = f.white.symm w := (rfl)

/-- A composite isomorphism maps an edge by the two edge equivalences in turn. -/
@[simp] theorem trans_edge_apply (f : Γ.Iso Δ) (g : Δ.Iso Θ) (e : Γ.E) :
    (f.trans g).edge e = g.edge (f.edge e) := (rfl)

/-- A composite isomorphism maps a black vertex by the two black-vertex equivalences in turn. -/
@[simp] theorem trans_black_apply (f : Γ.Iso Δ) (g : Δ.Iso Θ) (b : Γ.B) :
    (f.trans g).black b = g.black (f.black b) := (rfl)

/-- A composite isomorphism maps a white vertex by the two white-vertex equivalences in turn. -/
@[simp] theorem trans_white_apply (f : Γ.Iso Δ) (g : Δ.Iso Θ) (w : Γ.W) :
    (f.trans g).white w = g.white (f.white w) := (rfl)

/-- Relabeling by a ribbon-graph isomorphism conjugates the black rotation to the target's. -/
@[simp]
theorem permCongr_rotB (f : Γ.Iso Δ) : f.edge.permCongr Γ.rotB = Δ.rotB := by
  ext e
  simp only [Equiv.permCongr_apply]
  rw [f.map_rotB, f.edge.apply_symm_apply]

/-- Relabeling by a ribbon-graph isomorphism conjugates the white rotation to the target's. -/
@[simp]
theorem permCongr_rotW (f : Γ.Iso Δ) : f.edge.permCongr Γ.rotW = Δ.rotW := by
  ext e
  simp only [Equiv.permCongr_apply]
  rw [f.map_rotW, f.edge.apply_symm_apply]

/-- Relabeling by a ribbon-graph isomorphism conjugates the face permutation to the target's. -/
@[simp]
theorem permCongr_facePerm (f : Γ.Iso Δ) : f.edge.permCongr Γ.facePerm = Δ.facePerm := by
  rw [facePerm, facePerm]
  calc
    _ = (f.edge.permCongr (Γ.rotW * Γ.rotB))⁻¹ := f.edge.permCongrHom.map_inv _
    _ = _ := by rw [f.edge.permCongr_mul, f.permCongr_rotW, f.permCongr_rotB]

/-- Conjugating by an isomorphism carries the source rotation group onto the target one. -/
@[simp]
theorem map_rotationGroup (f : Γ.Iso Δ) :
    Γ.rotationGroup.map f.edge.permCongrHom = Δ.rotationGroup := by
  rw [rotationGroup, rotationGroup, MonoidHom.map_closure]
  simp

/-- An isomorphism conjugates the groups generated by the two vertex rotations. -/
def rotationGroupEquiv (f : Γ.Iso Δ) : Γ.rotationGroup ≃* Δ.rotationGroup :=
  Subgroup.congrOfMapEq f.edge.permCongrHom f.map_rotationGroup

/-- The induced equivalence of rotation groups conjugates a permutation by the edge
equivalence. -/
@[simp]
theorem coe_rotationGroupEquiv_apply (f : Γ.Iso Δ) (g : Γ.rotationGroup) :
    (f.rotationGroupEquiv g : Equiv.Perm Δ.E) = f.edge.permCongr g :=
  Subgroup.coe_congrOfMapEq_apply _ _ _

/-- The edge equivalence is equivariant for the induced equivalence of rotation groups. -/
private def edgeActionHom (f : Γ.Iso Δ) : Γ.E →ₑ[f.rotationGroupEquiv] Δ.E where
  toFun := f.edge
  map_smul' g e := by
    simp [MulAction.subgroup_smul_def]

/-- An isomorphism relabels the connected components of a bipartite ribbon graph. -/
def connectedComponentEquiv (f : Γ.Iso Δ) : Γ.ConnectedComponent ≃ Δ.ConnectedComponent :=
  MulAction.orbitRelQuotientCongr f.rotationGroupEquiv f.edge f.edgeActionHom.map_smul'

/-- The relabelling of connected components sends the component of an edge to the component of its
image. -/
@[simp]
theorem connectedComponentEquiv_mk (f : Γ.Iso Δ) (e : Γ.E) :
    f.connectedComponentEquiv (Quotient.mk'' e) = Quotient.mk'' (f.edge e) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ e

/-- Connectedness is invariant under isomorphism. -/
theorem isConnected_iff (f : Γ.Iso Δ) : Γ.IsConnected ↔ Δ.IsConnected :=
  and_congr f.edge.nonempty_congr
    (MulAction.isPretransitive_congr (f := f.edgeActionHom)
      f.rotationGroupEquiv.surjective f.edge.bijective)

/-- An isomorphism relabels the faces of a bipartite ribbon graph. -/
def faceEquiv (f : Γ.Iso Δ) : Γ.Face ≃ Δ.Face :=
  Quotient.congr f.edge fun x y ↦ by
    rw [← f.permCongr_facePerm]
    exact (Perm.sameCycle_permCongr Γ.facePerm f.edge).symm

/-- The relabelling of faces sends the face of an edge to the face of its image. -/
@[simp]
theorem faceEquiv_mk (f : Γ.Iso Δ) (e : Γ.E) :
    f.faceEquiv (Quotient.mk'' e) = Quotient.mk'' (f.edge e) := by
  simp only [faceEquiv, Quotient.congr_mk]

/-- An isomorphism preserves the degree of each black vertex. -/
@[simp]
theorem blackDegree_eq (f : Γ.Iso Δ) (b : Γ.B) :
    Δ.blackDegree (f.black b) = Γ.blackDegree b := by
  symm
  exact Fintype.card_congr <| f.edge.subtypeEquiv fun e ↦ by
    rw [f.map_blackEnd, f.black.injective.eq_iff]

/-- An isomorphism preserves the degree of each white vertex. -/
@[simp]
theorem whiteDegree_eq (f : Γ.Iso Δ) (w : Γ.W) :
    Δ.whiteDegree (f.white w) = Γ.whiteDegree w := by
  symm
  exact Fintype.card_congr <| f.edge.subtypeEquiv fun e ↦ by
    rw [f.map_whiteEnd, f.white.injective.eq_iff]

/-- An isomorphism preserves the degree of each face. -/
@[simp] theorem faceDegree_eq (φ : Γ.Iso Δ) (f : Γ.Face) :
    Δ.faceDegree (φ.faceEquiv f) = Γ.faceDegree f :=
  Eq.symm <| Fintype.card_congr <| φ.edge.subtypeEquiv fun _ ↦ by
    rw [← φ.faceEquiv_mk, φ.faceEquiv.injective.eq_iff]

/-- Isomorphic bipartite ribbon graphs have the same number of faces. -/
theorem faceCount_eq (f : Γ.Iso Δ) : Γ.faceCount = Δ.faceCount :=
  Fintype.card_congr f.faceEquiv

/-- Isomorphic bipartite ribbon graphs have the same Euler characteristic. -/
theorem eulerChar_eq (f : Γ.Iso Δ) : Γ.eulerChar = Δ.eulerChar := by
  rw [eulerChar, eulerChar, Fintype.card_congr f.black, Fintype.card_congr f.white,
    Fintype.card_congr f.edge, f.faceCount_eq]

/-- An isomorphism is determined by its edge equivalence: every vertex is the end of an edge. -/
@[ext]
theorem ext {f g : Γ.Iso Δ} (hedge : f.edge = g.edge) : f = g := by
  have hblack : f.black = g.black := by
    apply Equiv.ext
    intro b
    obtain ⟨e, rfl⟩ := Γ.blackEnd_surjective b
    rw [← f.map_blackEnd, ← g.map_blackEnd, hedge]
  have hwhite : f.white = g.white := by
    apply Equiv.ext
    intro w
    obtain ⟨e, rfl⟩ := Γ.whiteEnd_surjective w
    rw [← f.map_whiteEnd, ← g.map_whiteEnd, hedge]
  cases f
  cases g
  simp_all

/-- The identity isomorphism is a left identity for composition. -/
@[simp] theorem refl_trans (f : Γ.Iso Δ) : (refl Γ).trans f = f := by ext; rfl

/-- The identity isomorphism is a right identity for composition. -/
@[simp] theorem trans_refl (f : Γ.Iso Δ) : f.trans (refl Δ) = f := by ext; rfl

/-- Composing the inverse of an isomorphism with it gives the identity. -/
@[simp] theorem symm_trans_self (f : Γ.Iso Δ) : f.symm.trans f = refl Δ := by
  apply ext
  simpa only [symm, trans, refl] using Equiv.symm_trans_self f.edge

/-- Composing an isomorphism with its inverse gives the identity. -/
@[simp] theorem trans_symm_self (f : Γ.Iso Δ) : f.trans f.symm = refl Γ := by
  apply ext
  simpa only [symm, trans, refl] using Equiv.self_trans_symm f.edge

/-- Composition of isomorphisms is associative. -/
theorem trans_assoc (f : Γ.Iso Δ) (g : Δ.Iso Θ) (h : Θ.Iso Ξ) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  ext
  rfl

/-- Two edges share their black end exactly when their images under an edge bijection intertwining
the black rotations do. -/
private theorem blackEnd_eq_blackEnd_iff_of_semiconj (φ : Γ.E ≃ Δ.E)
    (hB : Function.Semiconj φ Γ.rotB Δ.rotB) (e e' : Γ.E) :
    Γ.blackEnd e = Γ.blackEnd e' ↔ Δ.blackEnd (φ e) = Δ.blackEnd (φ e') := by
  have hperm : φ.permCongr Γ.rotB = Δ.rotB :=
    Equiv.ext fun x ↦ by rw [Equiv.permCongr_apply, hB, φ.apply_symm_apply]
  rw [blackEnd_eq_blackEnd_iff, blackEnd_eq_blackEnd_iff, ← hperm, Perm.sameCycle_permCongr]

/-- Two edges share their white end exactly when their images under an edge bijection intertwining
the white rotations do. -/
private theorem whiteEnd_eq_whiteEnd_iff_of_semiconj (φ : Γ.E ≃ Δ.E)
    (hW : Function.Semiconj φ Γ.rotW Δ.rotW) (e e' : Γ.E) :
    Γ.whiteEnd e = Γ.whiteEnd e' ↔ Δ.whiteEnd (φ e) = Δ.whiteEnd (φ e') := by
  have hperm : φ.permCongr Γ.rotW = Δ.rotW :=
    Equiv.ext fun x ↦ by rw [Equiv.permCongr_apply, hW, φ.apply_symm_apply]
  rw [whiteEnd_eq_whiteEnd_iff, whiteEnd_eq_whiteEnd_iff, ← hperm, Perm.sameCycle_permCongr]

/-- An edge bijection intertwining both rotations is the edge map of an isomorphism. The vertex
maps are forced, the vertices of each colour being the cycles of the corresponding rotation. -/
noncomputable def ofEdge (φ : Γ.E ≃ Δ.E) (hB : Function.Semiconj φ Γ.rotB Δ.rotB)
    (hW : Function.Semiconj φ Γ.rotW Δ.rotW) : Γ.Iso Δ where
  edge := φ
  black := (Setoid.quotientKerEquivOfSurjective _ Γ.blackEnd_surjective).symm.trans <|
    (Quotient.congr φ (blackEnd_eq_blackEnd_iff_of_semiconj φ hB)).trans
      (Setoid.quotientKerEquivOfSurjective _ Δ.blackEnd_surjective)
  white := (Setoid.quotientKerEquivOfSurjective _ Γ.whiteEnd_surjective).symm.trans <|
    (Quotient.congr φ (whiteEnd_eq_whiteEnd_iff_of_semiconj φ hW)).trans
      (Setoid.quotientKerEquivOfSurjective _ Δ.whiteEnd_surjective)
  map_blackEnd e := by
    -- `Setoid.quotientKerEquivOfSurjective f _ ⟦x⟧` is `f x` by definition (it is `kerLift f`),
    -- and Mathlib states no lemma evaluating it.
    have h : (Setoid.quotientKerEquivOfSurjective _ Γ.blackEnd_surjective).symm (Γ.blackEnd e) =
        ⟦e⟧ := (Equiv.symm_apply_eq _).2 rfl
    rw [Equiv.trans_apply, Equiv.trans_apply, h, Quotient.congr_mk]
    rfl
  map_whiteEnd e := by
    -- `Setoid.quotientKerEquivOfSurjective f _ ⟦x⟧` is `f x` by definition (it is `kerLift f`),
    -- and Mathlib states no lemma evaluating it.
    have h : (Setoid.quotientKerEquivOfSurjective _ Γ.whiteEnd_surjective).symm (Γ.whiteEnd e) =
        ⟦e⟧ := (Equiv.symm_apply_eq _).2 rfl
    rw [Equiv.trans_apply, Equiv.trans_apply, h, Quotient.congr_mk]
    rfl
  map_rotB := hB
  map_rotW := hW

/-- The isomorphism built from an edge bijection has that bijection as its edge map. -/
@[simp] theorem ofEdge_edge (φ : Γ.E ≃ Δ.E) (hB : Function.Semiconj φ Γ.rotB Δ.rotB)
    (hW : Function.Semiconj φ Γ.rotW Δ.rotW) : (ofEdge φ hB hW).edge = φ := (rfl)

end Iso

/-- The group of automorphisms of a bipartite ribbon graph. -/
abbrev Aut : Type _ := Γ.Iso Γ

/-- The automorphisms of a bipartite ribbon graph form a group under composition. -/
instance : Group Γ.Aut where
  one := Iso.refl Γ
  mul f g := g.trans f
  inv f := f.symm
  one_mul := Iso.trans_refl
  mul_one := Iso.refl_trans
  mul_assoc _ _ _ := Iso.trans_assoc _ _ _ |>.symm
  inv_mul_cancel := Iso.trans_symm_self

/-- The identity automorphism acts trivially on edges. -/
@[simp] theorem Aut.one_edge : (1 : Γ.Aut).edge = 1 := (rfl)

/-- Automorphisms multiply by composing their edge permutations. -/
@[simp] theorem Aut.mul_edge {Γ : BipartiteRibbonGraph.{u}} (f g : Γ.Aut) :
    (f * g).edge = f.edge * g.edge := (rfl)

/-- The inverse automorphism acts on edges by the inverse permutation. -/
@[simp] theorem Aut.inv_edge {Γ : BipartiteRibbonGraph.{u}} (f : Γ.Aut) :
    f⁻¹.edge = f.edge⁻¹ := (rfl)

/-- Automorphisms of a bipartite ribbon graph act on its edges by evaluation. -/
instance (Γ : BipartiteRibbonGraph.{u}) : SMul Γ.Aut Γ.E := ⟨fun f e ↦ f.edge e⟩

/-- An automorphism acts on an edge by applying its underlying edge bijection. -/
@[simp] theorem Aut.smul_def {Γ : BipartiteRibbonGraph.{u}} (f : Γ.Aut) (e : Γ.E) :
    f • e = f.edge e := (rfl)

/-- The action of `Γ.Aut` on `Γ.E` is a multiplicative group action. -/
instance (Γ : BipartiteRibbonGraph.{u}) : MulAction Γ.Aut Γ.E :=
  { one_smul _ := by simp, mul_smul _ _ _ := by simp }

universe v
section
variable {Γ : BipartiteRibbonGraph.{u}} {Δ : BipartiteRibbonGraph.{v}} (φ : Γ.Iso Δ)

/-- Isomorphisms between finite bipartite ribbon graphs form a finite type. -/
instance : Finite (Γ.Iso Δ) := Finite.of_injective Iso.edge fun _ _ ↦ Iso.ext

/-- Conjugation by an isomorphism of ribbon graphs identifies their automorphism groups. -/
def Iso.autMulEquiv : Γ.Aut ≃* Δ.Aut :=
  ⟨⟨fun f ↦ φ.symm.trans (f.trans φ), fun g ↦ φ.trans (g.trans φ.symm),
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩

/-- Conjugating an automorphism by an isomorphism conjugates its edge permutation. -/
@[simp] theorem Iso.autMulEquiv_apply_edge (f : Γ.Aut) :
    (φ.autMulEquiv f).edge = φ.edge.permCongr f.edge := Equiv.ext fun _ ↦ rfl

/-- The inverse of `Iso.autMulEquiv` conjugates edge permutations by `φ.edge.symm`. -/
@[simp] theorem Iso.autMulEquiv_symm_apply_edge (g : Δ.Aut) :
    (φ.autMulEquiv.symm g).edge = φ.edge.symm.permCongr g.edge := Equiv.ext fun _ ↦ rfl

/-- Isomorphic bipartite ribbon graphs have automorphism groups of the same cardinality. -/
theorem Iso.natCard_aut_eq (φ : Γ.Iso Δ) : Nat.card Γ.Aut = Nat.card Δ.Aut :=
  Nat.card_congr φ.autMulEquiv.toEquiv

end

/-! ### Universe lifting -/

/-- The copy of a ribbon graph in a higher universe, with edges and vertices of both colours
wrapped in `ULift`. -/
@[expose]
def ulift : BipartiteRibbonGraph.{max u v} where
  E := ULift.{v} Γ.E
  B := ULift.{v} Γ.B
  W := ULift.{v} Γ.W
  fintypeE := inferInstance
  fintypeB := inferInstance
  fintypeW := inferInstance
  decidableEqE := inferInstance
  decidableEqB := inferInstance
  decidableEqW := inferInstance
  blackEnd e := ⟨Γ.blackEnd e.down⟩
  whiteEnd e := ⟨Γ.whiteEnd e.down⟩
  rotB := Equiv.ulift.symm.permCongr Γ.rotB
  rotW := Equiv.ulift.symm.permCongr Γ.rotW
  blackEnd_surjective b := ⟨⟨(Γ.blackEnd_surjective b.down).choose⟩, by
    simp [(Γ.blackEnd_surjective b.down).choose_spec]⟩
  whiteEnd_surjective w := ⟨⟨(Γ.whiteEnd_surjective w.down).choose⟩, by
    simp [(Γ.whiteEnd_surjective w.down).choose_spec]⟩
  isCycleOn_rotB b := by
    convert (Γ.isCycleOn_rotB b.down).permCongr Equiv.ulift.symm
    ext ⟨e⟩
    simp [Equiv.ulift, ULift.ext_iff]
  isCycleOn_rotW w := by
    convert (Γ.isCycleOn_rotW w.down).permCongr Equiv.ulift.symm
    ext ⟨e⟩
    simp [Equiv.ulift, ULift.ext_iff]

/-- A lifted edge has the lifted black end. -/
@[simp]
theorem ulift_blackEnd_up (e : Γ.E) :
    (Γ.ulift : BipartiteRibbonGraph.{max u v}).blackEnd (ULift.up e) = ULift.up (Γ.blackEnd e) :=
  (rfl)

/-- A lifted edge has the lifted white end. -/
@[simp]
theorem ulift_whiteEnd_up (e : Γ.E) :
    (Γ.ulift : BipartiteRibbonGraph.{max u v}).whiteEnd (ULift.up e) = ULift.up (Γ.whiteEnd e) :=
  (rfl)

/-- The black rotation of the lifted graph lifts the black rotation. -/
@[simp]
theorem ulift_rotB_up (e : Γ.E) :
    (Γ.ulift : BipartiteRibbonGraph.{max u v}).rotB (ULift.up e) = ULift.up (Γ.rotB e) :=
  (rfl)

/-- The white rotation of the lifted graph lifts the white rotation. -/
@[simp]
theorem ulift_rotW_up (e : Γ.E) :
    (Γ.ulift : BipartiteRibbonGraph.{max u v}).rotW (ULift.up e) = ULift.up (Γ.rotW e) :=
  (rfl)

/-- The number of edges is unchanged by universe lifting. -/
theorem card_E_ulift :
    Fintype.card (Γ.ulift : BipartiteRibbonGraph.{max u v}).E = Fintype.card Γ.E :=
  Fintype.card_ulift _

/-- A ribbon graph is isomorphic to its copy in a higher universe, by `ULift.down`. -/
def uliftIso : (Γ.ulift : BipartiteRibbonGraph.{max u v}).Iso Γ where
  edge := Equiv.ulift
  black := Equiv.ulift
  white := Equiv.ulift
  map_blackEnd _ := rfl
  map_whiteEnd _ := rfl
  map_rotB _ := rfl
  map_rotW _ := rfl

/-- The universe-lifting isomorphism sends a lifted edge to the edge it wraps. -/
@[simp] theorem uliftIso_edge_apply (e : (Γ.ulift : BipartiteRibbonGraph.{max u v}).E) :
    Γ.uliftIso.edge e = e.down := (rfl)

/-- The universe-lifting isomorphism sends a lifted black vertex to the vertex it wraps. -/
@[simp] theorem uliftIso_black_apply (b : (Γ.ulift : BipartiteRibbonGraph.{max u v}).B) :
    Γ.uliftIso.black b = b.down := (rfl)

/-- The universe-lifting isomorphism sends a lifted white vertex to the vertex it wraps. -/
@[simp] theorem uliftIso_white_apply (w : (Γ.ulift : BipartiteRibbonGraph.{max u v}).W) :
    Γ.uliftIso.white w = w.down := (rfl)

/-! ### Ribbon graphs from two permutations -/

/-- The finite bipartite ribbon graph with edges `E` and rotations `σ` and `τ`: its black and
white vertices are the cycles of `σ` and of `τ`, the cyclic orders around them being `σ` and `τ`
themselves. Every finite set with two permutations arises this way as the edge set of a ribbon
graph; the graph of a permutation triple is the case `E = Fin n`. -/
@[expose] def ofPerms (E : Type u) [Fintype E] [DecidableEq E] (σ τ : Perm E) :
    BipartiteRibbonGraph.{u} where
  E := E
  B := Quotient (Perm.SameCycle.setoid σ)
  W := Quotient (Perm.SameCycle.setoid τ)
  fintypeE := inferInstance
  fintypeB := @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle σ)))
  fintypeW := @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle τ)))
  decidableEqE := inferInstance
  decidableEqB := @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle σ)))
  decidableEqW := @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Perm.SameCycle τ)))
  blackEnd := Quotient.mk (Perm.SameCycle.setoid σ)
  whiteEnd := Quotient.mk (Perm.SameCycle.setoid τ)
  rotB := σ
  rotW := τ
  blackEnd_surjective := Quotient.mk_surjective
  whiteEnd_surjective := Quotient.mk_surjective
  isCycleOn_rotB := Equiv.Perm.isCycleOn_preimage_quotientMk σ
  isCycleOn_rotW := Equiv.Perm.isCycleOn_preimage_quotientMk τ

section OfPerms

variable {E : Type u} [Fintype E] [DecidableEq E] (σ τ : Perm E)

/-- The black rotation of `ofPerms E σ τ` is `σ`. -/
@[simp] theorem rotB_ofPerms : (ofPerms E σ τ).rotB = σ := (rfl)

/-- The white rotation of `ofPerms E σ τ` is `τ`. -/
@[simp] theorem rotW_ofPerms : (ofPerms E σ τ).rotW = τ := (rfl)

/-- The black end of an edge of `ofPerms E σ τ` is its cycle under `σ`. -/
@[simp] theorem blackEnd_ofPerms (e : E) :
    (ofPerms E σ τ).blackEnd e = Quotient.mk (Perm.SameCycle.setoid σ) e := (rfl)

/-- The white end of an edge of `ofPerms E σ τ` is its cycle under `τ`. -/
@[simp] theorem whiteEnd_ofPerms (e : E) :
    (ofPerms E σ τ).whiteEnd e = Quotient.mk (Perm.SameCycle.setoid τ) e := (rfl)

end OfPerms

end BipartiteRibbonGraph

end TauCeti
