/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Weighted
public import TauCeti.LinearAlgebra.Finsupp.Sum

/-!
# Hecke families and matchings on weighted graphs

When a weighted graph `G` is the dual graph of the special fibre of a semistable curve with many
correspondences, such as a Shimura curve at a prime of bad reduction, the correspondences act on
the free modules `E →₀ ℤ` and `V →₀ ℤ` of edge and vertex chains. Through `H1` they act on the
toric character lattice of the Jacobian, and through the Gram map on the component group of its
Néron model. This file records the combinatorial side of these actions.

A *Hecke family* `TauCeti.WeightedGraph.HeckeFamily G ι` has, for every index `i : ι` (a place),
an endomorphism of the edge module and one of the vertex module. The edge operators commute with
each other, and so do the vertex operators. There is a finite set of *exceptional* indices, and
away from it the operators intertwine the signed incidence boundary. They then preserve cycles
(`TauCeti.WeightedGraph.HeckeFamily.edgeOp_mem_H1`), and the endomorphisms of `H1` they induce
commute (`TauCeti.WeightedGraph.HeckeFamily.commute_H1Op`). At an exceptional index the boundary
need not be intertwined. An operator on `H1` then needs an explicit proof that the edge operator
preserves cycles. `TauCeti.WeightedGraph.HeckeFamily.H1Op` takes this stability law as an
argument at every index, so no action is assigned by default.

The action on the discriminant group `G.gram.componentGroup` of an operator `T` on `H1` uses a
Gram adjoint `T'` of `T`, for instance the operator at the same index of a second, adjoint
family: by `TauCeti.LatticePairing.range_le_comap_dualMap`, precomposition with `T'` induces
`TauCeti.LatticePairing.componentGroupMap`. Commuting operators induce commuting maps
(`TauCeti.LatticePairing.commute_componentGroupMap`).

In a *bipartite presentation* `TauCeti.WeightedGraph.BipartiteHeckeFamily G ι` the vertices come
in two labelled families, and each family has its own vertex operators. Away from the exceptional
indices the edge operators intertwine the source pushforward with the first and the target
pushforward with the second. Such a family is a Hecke family on the bipartite double
(`TauCeti.WeightedGraph.BipartiteHeckeFamily.toHeckeFamily`), whose cycles are the chains with
both pushforwards zero.

A *matching* `TauCeti.WeightedGraph.HeckeFamily.Matching F F'` of Hecke families on two weighted
graphs is an isomorphism of the graphs together with a finite set of indices, containing both
exceptional sets, outside of which the relabelling of edges and of vertices intertwines the two
families. Matchings have identities, inverses and composites, with the exceptional sets enlarged
by union. Away from its exceptional set, the isometry of first homologies induced by a matching
intertwines the operators on `H1`
(`TauCeti.WeightedGraph.HeckeFamily.Matching.H1Equiv_comp_H1Op`). Applied to a matching of the
adjoint families, the isomorphism of discriminant groups it induces intertwines the actions on the
component groups
(`TauCeti.WeightedGraph.HeckeFamily.Matching.componentGroupEquiv_comp_componentGroupMap`).
At an index in the exceptional set of a matching nothing is asserted. A matching of bipartite
families is in addition required to preserve each labelled family of vertices; it gives a matching
of the associated Hecke families on the bipartite doubles
(`TauCeti.WeightedGraph.BipartiteHeckeFamily.Matching.toHeckeFamily`). Matchings of bipartite
families also have identities, inverses and composites, compatibly with this passage.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, §§10.2, 12.5.
* K. Ribet, *On modular representations of Gal(Qbar/Q) arising from modular forms*, Invent. Math.
  100 (1990), 431–476.
-/

public section

namespace TauCeti

namespace WeightedGraph

universe u v w

variable {V : Type u} {E : Type v} {ι : Type w}

/-- A Hecke family on a weighted graph `G`, indexed by `ι`: commuting endomorphisms of the edge
module and commuting endomorphisms of the vertex module, one of each for every index, together
with a finite set of exceptional indices away from which the operators intertwine the signed
incidence boundary. -/
@[ext]
structure HeckeFamily (G : WeightedGraph V E) (ι : Type w) where
  /-- The operator at an index on the edge chains. -/
  edgeOp : ι → Module.End ℤ (E →₀ ℤ)
  /-- The operator at an index on the vertex chains. -/
  vertexOp : ι → Module.End ℤ (V →₀ ℤ)
  /-- The exceptional indices. -/
  exceptional : Set ι
  /-- There are finitely many exceptional indices. -/
  finite_exceptional : exceptional.Finite
  /-- The edge operators commute. -/
  commute_edgeOp (i j : ι) : Commute (edgeOp i) (edgeOp j)
  /-- The vertex operators commute. -/
  commute_vertexOp (i j : ι) : Commute (vertexOp i) (vertexOp j)
  /-- Away from the exceptional indices, the operators intertwine the boundary. -/
  boundary_comp_edgeOp (i : ι) (hi : i ∉ exceptional) :
    DualGraph.boundary G.src G.tgt ∘ₗ edgeOp i = vertexOp i ∘ₗ DualGraph.boundary G.src G.tgt

namespace HeckeFamily

variable {G : WeightedGraph V E} (F : G.HeckeFamily ι)

/-- Away from the exceptional indices, the boundary of the image of a chain under an edge operator
is the image of its boundary under the vertex operator. -/
theorem boundary_edgeOp {i : ι} (hi : i ∉ F.exceptional) (c : E →₀ ℤ) :
    DualGraph.boundary G.src G.tgt (F.edgeOp i c) =
      F.vertexOp i (DualGraph.boundary G.src G.tgt c) :=
  LinearMap.congr_fun (F.boundary_comp_edgeOp i hi) c

/-- Away from the exceptional indices, the edge operators preserve cycles. -/
theorem edgeOp_mem_H1 {i : ι} (hi : i ∉ F.exceptional) {c : E →₀ ℤ} (hc : c ∈ G.H1) :
    F.edgeOp i c ∈ G.H1 := by
  rw [mem_H1_iff] at hc ⊢
  rw [F.boundary_edgeOp hi, hc, map_zero]

/-- The endomorphism of `H1` induced by the edge operator at `i`, given the stability law that this
operator preserves cycles. Away from the exceptional indices the law holds by `edgeOp_mem_H1`; at
an exceptional index it has to be supplied. -/
noncomputable def H1Op (i : ι) (h : ∀ c ∈ G.H1, F.edgeOp i c ∈ G.H1) : Module.End ℤ G.H1 :=
  (F.edgeOp i).restrict h

@[simp] theorem coe_H1Op_apply (i : ι) (h : ∀ c ∈ G.H1, F.edgeOp i c ∈ G.H1) (x : G.H1) :
    (F.H1Op i h x : E →₀ ℤ) = F.edgeOp i x :=
  (rfl)

/-- The endomorphisms induced on `H1` commute, at exceptional indices as well, wherever they are
defined. -/
theorem commute_H1Op {i j : ι} (hi : ∀ c ∈ G.H1, F.edgeOp i c ∈ G.H1)
    (hj : ∀ c ∈ G.H1, F.edgeOp j c ∈ G.H1) : Commute (F.H1Op i hi) (F.H1Op j hj) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simpa using LinearMap.congr_fun (F.commute_edgeOp i j).eq x

end HeckeFamily

/-! ### Bipartite presentations -/

/-- A Hecke family in a bipartite presentation of a weighted graph `G`: the vertices form two
labelled families, the sources and the targets of the edges, each with its own commuting vertex
operators. Away from a finite set of exceptional indices, the edge operators intertwine the
pushforward along the sources with the source operators, and the pushforward along the targets
with the target operators. -/
@[ext]
structure BipartiteHeckeFamily (G : WeightedGraph V E) (ι : Type w) where
  /-- The operator at an index on the edge chains. -/
  edgeOp : ι → Module.End ℤ (E →₀ ℤ)
  /-- The operator at an index on the chains of the family of source vertices. -/
  srcOp : ι → Module.End ℤ (V →₀ ℤ)
  /-- The operator at an index on the chains of the family of target vertices. -/
  tgtOp : ι → Module.End ℤ (V →₀ ℤ)
  /-- The exceptional indices. -/
  exceptional : Set ι
  /-- There are finitely many exceptional indices. -/
  finite_exceptional : exceptional.Finite
  /-- The edge operators commute. -/
  commute_edgeOp (i j : ι) : Commute (edgeOp i) (edgeOp j)
  /-- The source operators commute. -/
  commute_srcOp (i j : ι) : Commute (srcOp i) (srcOp j)
  /-- The target operators commute. -/
  commute_tgtOp (i j : ι) : Commute (tgtOp i) (tgtOp j)
  /-- Away from the exceptional indices, the operators intertwine the source pushforward. -/
  lmapDomain_src_comp_edgeOp (i : ι) (hi : i ∉ exceptional) :
    Finsupp.lmapDomain ℤ ℤ G.src ∘ₗ edgeOp i = srcOp i ∘ₗ Finsupp.lmapDomain ℤ ℤ G.src
  /-- Away from the exceptional indices, the operators intertwine the target pushforward. -/
  lmapDomain_tgt_comp_edgeOp (i : ι) (hi : i ∉ exceptional) :
    Finsupp.lmapDomain ℤ ℤ G.tgt ∘ₗ edgeOp i = tgtOp i ∘ₗ Finsupp.lmapDomain ℤ ℤ G.tgt

namespace BipartiteHeckeFamily

variable {G : WeightedGraph V E} (F : G.BipartiteHeckeFamily ι)

/-- Away from the exceptional indices, the source pushforward of the image of a chain under an
edge operator is the image of its source pushforward under the source operator. -/
theorem mapDomain_src_edgeOp {i : ι} (hi : i ∉ F.exceptional) (c : E →₀ ℤ) :
    (F.edgeOp i c).mapDomain G.src = F.srcOp i (c.mapDomain G.src) :=
  LinearMap.congr_fun (F.lmapDomain_src_comp_edgeOp i hi) c

/-- Away from the exceptional indices, the target pushforward of the image of a chain under an
edge operator is the image of its target pushforward under the target operator. -/
theorem mapDomain_tgt_edgeOp {i : ι} (hi : i ∉ F.exceptional) (c : E →₀ ℤ) :
    (F.edgeOp i c).mapDomain G.tgt = F.tgtOp i (c.mapDomain G.tgt) :=
  LinearMap.congr_fun (F.lmapDomain_tgt_comp_edgeOp i hi) c

/-- A Hecke family in a bipartite presentation of `G` is a Hecke family on the bipartite double of
`G`, with the same edge operators and exceptional indices, whose vertex operator acts by the
source operator on the first copy of the vertices and by the target operator on the second. -/
noncomputable def toHeckeFamily : G.bipartiteDouble.HeckeFamily ι where
  edgeOp := F.edgeOp
  vertexOp i := Finsupp.sumMapEnd (F.srcOp i) (F.tgtOp i)
  exceptional := F.exceptional
  finite_exceptional := F.finite_exceptional
  commute_edgeOp := F.commute_edgeOp
  commute_vertexOp i j := Finsupp.commute_sumMapEnd (F.commute_srcOp i j) (F.commute_tgtOp i j)
  boundary_comp_edgeOp i hi := LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, DualGraph.boundary_apply, bipartiteDouble_src,
      bipartiteDouble_tgt, Finsupp.mapDomain_comp, map_sub, Finsupp.sumMapEnd_mapDomain_inl,
      Finsupp.sumMapEnd_mapDomain_inr, F.mapDomain_src_edgeOp hi, F.mapDomain_tgt_edgeOp hi]

@[simp] theorem toHeckeFamily_edgeOp : F.toHeckeFamily.edgeOp = F.edgeOp :=
  (rfl)

@[simp] theorem toHeckeFamily_exceptional : F.toHeckeFamily.exceptional = F.exceptional :=
  (rfl)

/-- The vertex operators of the bipartite double act by the source operators on the first copy of
the vertices and by the target operators on the second. -/
@[simp] theorem toHeckeFamily_vertexOp (i : ι) :
    F.toHeckeFamily.vertexOp i = Finsupp.sumMapEnd (F.srcOp i) (F.tgtOp i) :=
  (rfl)

end BipartiteHeckeFamily

/-! ### Matchings -/

namespace HeckeFamily

variable {V' V'' : Type*} {E' E'' : Type*} {G : WeightedGraph V E} {G' : WeightedGraph V' E'}
  {G'' : WeightedGraph V'' E''}

/-- A matching of Hecke families `F` on `G` and `F'` on `G'`: an isomorphism of the weighted graphs
together with a finite set of indices, containing the exceptional indices of both families, away
from which conjugating by the relabellings of edge chains and of vertex chains turns the operators
of `F` into those of `F'`. -/
@[ext]
structure Matching (F : G.HeckeFamily ι) (F' : G'.HeckeFamily ι) extends G.Iso G' where
  /-- The indices at which no intertwining is required. -/
  exceptional : Set ι
  /-- There are finitely many such indices. -/
  finite_exceptional : exceptional.Finite
  /-- The exceptional indices of the first family are exceptional for the matching. -/
  subset_exceptional_left : F.exceptional ⊆ exceptional
  /-- The exceptional indices of the second family are exceptional for the matching. -/
  subset_exceptional_right : F'.exceptional ⊆ exceptional
  /-- Away from the exceptional indices, relabelling the edges intertwines the edge operators. -/
  conj_edgeOp (i : ι) (hi : i ∉ exceptional) :
    (Finsupp.domLCongr edgeEquiv).conj (F.edgeOp i) = F'.edgeOp i
  /-- Away from the exceptional indices, relabelling the vertices intertwines the vertex
  operators. -/
  conj_vertexOp (i : ι) (hi : i ∉ exceptional) :
    (Finsupp.domLCongr vertexEquiv).conj (F.vertexOp i) = F'.vertexOp i

namespace Matching

/-- The identity matching of a Hecke family, with its exceptional indices. -/
def refl (F : G.HeckeFamily ι) : F.Matching F where
  toIso := Iso.refl G
  exceptional := F.exceptional
  finite_exceptional := F.finite_exceptional
  subset_exceptional_left := subset_rfl
  subset_exceptional_right := subset_rfl
  conj_edgeOp i _ := by
    rw [Iso.refl_edgeEquiv, Finsupp.domLCongr_refl, LinearEquiv.conj_refl]
  conj_vertexOp i _ := by
    rw [Iso.refl_vertexEquiv, Finsupp.domLCongr_refl, LinearEquiv.conj_refl]

@[simp] theorem refl_toIso (F : G.HeckeFamily ι) : (refl F).toIso = Iso.refl G :=
  (rfl)

@[simp] theorem refl_exceptional (F : G.HeckeFamily ι) :
    (refl F).exceptional = F.exceptional :=
  (rfl)

variable {F : G.HeckeFamily ι} {F' : G'.HeckeFamily ι} {F'' : G''.HeckeFamily ι}

/-- The inverse of a matching, with the same exceptional indices. -/
def symm (M : F.Matching F') : F'.Matching F where
  toIso := M.toIso.symm
  exceptional := M.exceptional
  finite_exceptional := M.finite_exceptional
  subset_exceptional_left := M.subset_exceptional_right
  subset_exceptional_right := M.subset_exceptional_left
  conj_edgeOp i hi := by
    rw [Iso.symm_edgeEquiv, ← M.conj_edgeOp i hi, ← Finsupp.domLCongr_symm,
      LinearEquiv.conj_symm_conj]
  conj_vertexOp i hi := by
    rw [Iso.symm_vertexEquiv, ← M.conj_vertexOp i hi, ← Finsupp.domLCongr_symm,
      LinearEquiv.conj_symm_conj]

@[simp] theorem symm_toIso (M : F.Matching F') : M.symm.toIso = M.toIso.symm :=
  (rfl)

@[simp] theorem symm_exceptional (M : F.Matching F') : M.symm.exceptional = M.exceptional :=
  (rfl)

/-- The composite of two matchings, whose exceptional indices are the union of theirs. -/
def trans (M : F.Matching F') (N : F'.Matching F'') : F.Matching F'' where
  toIso := M.toIso.trans N.toIso
  exceptional := M.exceptional ∪ N.exceptional
  finite_exceptional := M.finite_exceptional.union N.finite_exceptional
  subset_exceptional_left := M.subset_exceptional_left.trans Set.subset_union_left
  subset_exceptional_right := N.subset_exceptional_right.trans Set.subset_union_right
  conj_edgeOp i hi := by
    rw [Set.mem_union, not_or] at hi
    rw [Iso.trans_edgeEquiv, ← Finsupp.domLCongr_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply, M.conj_edgeOp i hi.1, N.conj_edgeOp i hi.2]
  conj_vertexOp i hi := by
    rw [Set.mem_union, not_or] at hi
    rw [Iso.trans_vertexEquiv, ← Finsupp.domLCongr_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply, M.conj_vertexOp i hi.1, N.conj_vertexOp i hi.2]

@[simp] theorem trans_toIso (M : F.Matching F') (N : F'.Matching F'') :
    (M.trans N).toIso = M.toIso.trans N.toIso :=
  (rfl)

@[simp] theorem trans_exceptional (M : F.Matching F') (N : F'.Matching F'') :
    (M.trans N).exceptional = M.exceptional ∪ N.exceptional :=
  (rfl)

/-- Away from its exceptional indices, the isometry of first homologies induced by a matching
intertwines the operators induced on `H1`. -/
theorem H1Equiv_comp_H1Op (M : F.Matching F') {i : ι} (hi : i ∉ M.exceptional)
    (h : ∀ c ∈ G.H1, F.edgeOp i c ∈ G.H1) (h' : ∀ c ∈ G'.H1, F'.edgeOp i c ∈ G'.H1) :
    M.H1Equiv.toLinearMap ∘ₗ F.H1Op i h = F'.H1Op i h' ∘ₗ M.H1Equiv.toLinearMap := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Iso.coe_H1Equiv_apply,
    coe_H1Op_apply]
  rw [← M.conj_edgeOp i hi, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- Away from its exceptional indices, the isomorphism of discriminant groups induced by a
matching intertwines the maps induced by the operators on `H1`. The action on the discriminant
group of an operator is induced by a Gram adjoint of it, so this applies to a matching of the
adjoint families: it intertwines the actions on the component groups. -/
theorem componentGroupEquiv_comp_componentGroupMap (M : F.Matching F') {i : ι}
    (hi : i ∉ M.exceptional) (h : ∀ c ∈ G.H1, F.edgeOp i c ∈ G.H1)
    (h' : ∀ c ∈ G'.H1, F'.edgeOp i c ∈ G'.H1)
    (hr : LinearMap.range G.gram ≤ (LinearMap.range G.gram).comap (F.H1Op i h).dualMap)
    (hr' : LinearMap.range G'.gram ≤ (LinearMap.range G'.gram).comap (F'.H1Op i h').dualMap) :
    M.componentGroupEquiv.toLinearMap ∘ₗ LatticePairing.componentGroupMap (F.H1Op i h) hr =
      LatticePairing.componentGroupMap (F'.H1Op i h') hr' ∘ₗ
        M.componentGroupEquiv.toLinearMap :=
  M.toIso.componentGroupEquiv_comp_componentGroupMap hr hr' (M.H1Equiv_comp_H1Op hi h h')

end Matching

end HeckeFamily

namespace BipartiteHeckeFamily

variable {V' V'' : Type*} {E' E'' : Type*} {G : WeightedGraph V E} {G' : WeightedGraph V' E'}
  {G'' : WeightedGraph V'' E''}

/-- A matching of Hecke families in bipartite presentations of `G` and `G'`: an isomorphism of the
weighted graphs together with a finite set of indices, containing the exceptional indices of both
families, away from which conjugating by the relabellings turns the edge, source and target
operators of `F` into those of `F'`. Each labelled family of vertices is carried to the
corresponding one. -/
@[ext]
structure Matching (F : G.BipartiteHeckeFamily ι) (F' : G'.BipartiteHeckeFamily ι)
    extends G.Iso G' where
  /-- The indices at which no intertwining is required. -/
  exceptional : Set ι
  /-- There are finitely many such indices. -/
  finite_exceptional : exceptional.Finite
  /-- The exceptional indices of the first family are exceptional for the matching. -/
  subset_exceptional_left : F.exceptional ⊆ exceptional
  /-- The exceptional indices of the second family are exceptional for the matching. -/
  subset_exceptional_right : F'.exceptional ⊆ exceptional
  /-- Away from the exceptional indices, relabelling the edges intertwines the edge operators. -/
  conj_edgeOp (i : ι) (hi : i ∉ exceptional) :
    (Finsupp.domLCongr edgeEquiv).conj (F.edgeOp i) = F'.edgeOp i
  /-- Away from the exceptional indices, relabelling the vertices intertwines the source
  operators. -/
  conj_srcOp (i : ι) (hi : i ∉ exceptional) :
    (Finsupp.domLCongr vertexEquiv).conj (F.srcOp i) = F'.srcOp i
  /-- Away from the exceptional indices, relabelling the vertices intertwines the target
  operators. -/
  conj_tgtOp (i : ι) (hi : i ∉ exceptional) :
    (Finsupp.domLCongr vertexEquiv).conj (F.tgtOp i) = F'.tgtOp i

namespace Matching

/-- The identity matching of a Hecke family in a bipartite presentation, with its exceptional
indices. -/
def refl (F : G.BipartiteHeckeFamily ι) : F.Matching F where
  toIso := Iso.refl G
  exceptional := F.exceptional
  finite_exceptional := F.finite_exceptional
  subset_exceptional_left := subset_rfl
  subset_exceptional_right := subset_rfl
  conj_edgeOp i _ := by
    rw [Iso.refl_edgeEquiv, Finsupp.domLCongr_refl, LinearEquiv.conj_refl]
  conj_srcOp i _ := by
    rw [Iso.refl_vertexEquiv, Finsupp.domLCongr_refl, LinearEquiv.conj_refl]
  conj_tgtOp i _ := by
    rw [Iso.refl_vertexEquiv, Finsupp.domLCongr_refl, LinearEquiv.conj_refl]

@[simp] theorem refl_toIso (F : G.BipartiteHeckeFamily ι) : (refl F).toIso = Iso.refl G :=
  (rfl)

@[simp] theorem refl_exceptional (F : G.BipartiteHeckeFamily ι) :
    (refl F).exceptional = F.exceptional :=
  (rfl)

variable {F : G.BipartiteHeckeFamily ι} {F' : G'.BipartiteHeckeFamily ι}
  {F'' : G''.BipartiteHeckeFamily ι}

/-- The inverse of a matching of Hecke families in bipartite presentations, with the same
exceptional indices. -/
def symm (M : F.Matching F') : F'.Matching F where
  toIso := M.toIso.symm
  exceptional := M.exceptional
  finite_exceptional := M.finite_exceptional
  subset_exceptional_left := M.subset_exceptional_right
  subset_exceptional_right := M.subset_exceptional_left
  conj_edgeOp i hi := by
    rw [Iso.symm_edgeEquiv, ← M.conj_edgeOp i hi, ← Finsupp.domLCongr_symm,
      LinearEquiv.conj_symm_conj]
  conj_srcOp i hi := by
    rw [Iso.symm_vertexEquiv, ← M.conj_srcOp i hi, ← Finsupp.domLCongr_symm,
      LinearEquiv.conj_symm_conj]
  conj_tgtOp i hi := by
    rw [Iso.symm_vertexEquiv, ← M.conj_tgtOp i hi, ← Finsupp.domLCongr_symm,
      LinearEquiv.conj_symm_conj]

@[simp] theorem symm_toIso (M : F.Matching F') : M.symm.toIso = M.toIso.symm :=
  (rfl)

@[simp] theorem symm_exceptional (M : F.Matching F') : M.symm.exceptional = M.exceptional :=
  (rfl)

/-- The composite of two matchings of Hecke families in bipartite presentations, whose
exceptional indices are the union of theirs. -/
def trans (M : F.Matching F') (N : F'.Matching F'') : F.Matching F'' where
  toIso := M.toIso.trans N.toIso
  exceptional := M.exceptional ∪ N.exceptional
  finite_exceptional := M.finite_exceptional.union N.finite_exceptional
  subset_exceptional_left := M.subset_exceptional_left.trans Set.subset_union_left
  subset_exceptional_right := N.subset_exceptional_right.trans Set.subset_union_right
  conj_edgeOp i hi := by
    rw [Set.mem_union, not_or] at hi
    rw [Iso.trans_edgeEquiv, ← Finsupp.domLCongr_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply, M.conj_edgeOp i hi.1, N.conj_edgeOp i hi.2]
  conj_srcOp i hi := by
    rw [Set.mem_union, not_or] at hi
    rw [Iso.trans_vertexEquiv, ← Finsupp.domLCongr_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply, M.conj_srcOp i hi.1, N.conj_srcOp i hi.2]
  conj_tgtOp i hi := by
    rw [Set.mem_union, not_or] at hi
    rw [Iso.trans_vertexEquiv, ← Finsupp.domLCongr_trans, ← LinearEquiv.conj_trans,
      LinearEquiv.trans_apply, M.conj_tgtOp i hi.1, N.conj_tgtOp i hi.2]

@[simp] theorem trans_toIso (M : F.Matching F') (N : F'.Matching F'') :
    (M.trans N).toIso = M.toIso.trans N.toIso :=
  (rfl)

@[simp] theorem trans_exceptional (M : F.Matching F') (N : F'.Matching F'') :
    (M.trans N).exceptional = M.exceptional ∪ N.exceptional :=
  (rfl)

end Matching

variable {F : G.BipartiteHeckeFamily ι} {F' : G'.BipartiteHeckeFamily ι}
  {F'' : G''.BipartiteHeckeFamily ι}

/-- A matching of Hecke families in bipartite presentations is a matching of the associated Hecke
families on the bipartite doubles, through the isomorphism of the doubles acting by the same
bijection on both copies of the vertices. -/
def Matching.toHeckeFamily (M : F.Matching F') : F.toHeckeFamily.Matching F'.toHeckeFamily where
  toIso := M.toIso.bipartiteDouble
  exceptional := M.exceptional
  finite_exceptional := M.finite_exceptional
  subset_exceptional_left := M.subset_exceptional_left
  subset_exceptional_right := M.subset_exceptional_right
  conj_edgeOp i hi := by simpa using M.conj_edgeOp i hi
  conj_vertexOp i hi := by
    rw [Iso.bipartiteDouble_vertexEquiv, toHeckeFamily_vertexOp, toHeckeFamily_vertexOp,
      Finsupp.conj_sumMapEnd, M.conj_srcOp i hi, M.conj_tgtOp i hi]

@[simp] theorem Matching.toHeckeFamily_toIso (M : F.Matching F') :
    M.toHeckeFamily.toIso = M.toIso.bipartiteDouble :=
  (rfl)

@[simp] theorem Matching.toHeckeFamily_exceptional (M : F.Matching F') :
    M.toHeckeFamily.exceptional = M.exceptional :=
  (rfl)

@[simp] theorem Matching.toHeckeFamily_refl (F : G.BipartiteHeckeFamily ι) :
    (Matching.refl F).toHeckeFamily = HeckeFamily.Matching.refl F.toHeckeFamily :=
  HeckeFamily.Matching.ext_iff.2 ⟨by simp, by simp, rfl⟩

@[simp] theorem Matching.toHeckeFamily_symm (M : F.Matching F') :
    M.symm.toHeckeFamily = M.toHeckeFamily.symm :=
  HeckeFamily.Matching.ext_iff.2 ⟨by simp, by simp, rfl⟩

@[simp] theorem Matching.toHeckeFamily_trans (M : F.Matching F') (N : F'.Matching F'') :
    (M.trans N).toHeckeFamily = M.toHeckeFamily.trans N.toHeckeFamily :=
  HeckeFamily.Matching.ext_iff.2 ⟨by simp, by simp, rfl⟩

end BipartiteHeckeFamily

end WeightedGraph

end TauCeti
