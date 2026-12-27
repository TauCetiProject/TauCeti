/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.FieldExtension
public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Iso
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# The dual graph of a pointed prestable curve

Over a separably closed field `K`, the dual graph `AlgebraicGeometry.Scheme.dualGraph` of a
prestable curve records the irreducible components of its normalization, their genera and the
branches over the nodes, and places markings at given points of the smooth locus. For a pointed
prestable curve over `K`, the markings are the values of its sections at the point of `Spec K`
(`TauCeti.AlgebraicGeometry.PointedPrestableFamily.markingPoint`).

## Main definitions

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraph`: the dual graph of a pointed
  prestable curve over a separably closed field, with its markings.
* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphIsoOfIso`: the isomorphism of dual
  graphs induced by an isomorphism of pointed prestable curves.
* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraphPullbackIso`: the isomorphism of the
  dual graphs of a pointed prestable curve over an algebraically closed field and of its extension
  of scalars to a separably closed field.

## Main results

* `TauCeti.AlgebraicGeometry.PointedPrestableFamily.dualGraph_reindex`: reindexing the markings
  of the curve reindexes the markings of its dual graph.

In the namespace `TauCeti.AlgebraicGeometry.PointedPrestableFamily`:

* `coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv`: the isomorphism of dual graphs
  carries a component of the blowup to its image under the induced isomorphism of blowups.
* `image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv`: it therefore matches the images of
  the components in the curves.
* `dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv`: the isomorphism of dual graphs carries a node
  to its image under the map of total spaces.
* `dualGraphIsoOfIso_refl`, `dualGraphIsoOfIso_symm` and `dualGraphIsoOfIso_trans`: the
  construction is compatible with identities, inverses and composites.
* `dualGraphPullbackIso_vertexEquiv_coe` and `dualGraphPullbackIso_edgeEquiv_apply`: under
  extension of scalars, components correspond by preimage under the induced map of blowups and
  nodes by image.
* `arithmeticGenus_dualGraph_pullback`: over any field, the dual graph of the extension of scalars
  to an algebraically closed field has the arithmetic genus `dim H¹` of the curve.
* `forall_dualGraph_pullback_iff_of_iso`, `forall_dualGraph_pullback_pullback`,
  `forall_dualGraph_pullback_of_surjective` and `forall_dualGraph_pullback_iff_of_isAlgClosed`:
  a condition on marked dual graphs that is invariant under isomorphism of graphs, asked of the
  dual graph of every geometric fibre of a pointed prestable family, is invariant under
  isomorphism of families, is preserved by base change, descends along surjective base change,
  and over an algebraically closed field is the condition on the dual graph of the curve.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace PointedPrestableFamily

variable {K : Type u} [Field K] {m n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n)

/-- The **dual graph** of a pointed prestable curve over a separably closed field: the dual graph
`AlgebraicGeometry.Scheme.dualGraph` of its total space, with the `i`th marking at the point of
the `i`th section. -/
abbrev dualGraph [IsSepClosed K] : DualGraph.{u} (Fin n) :=
  P.total.dualGraph P.markingPoint

/-- The dual graph of a reindexed pointed prestable curve is the dual graph with reindexed
markings. -/
@[simp]
theorem dualGraph_reindex [IsSepClosed K] (e : Fin m ↪ Fin n) :
    (P.reindex e).dualGraph = P.dualGraph.reindex e := by
  rw [dualGraph, show (P.reindex e).markingPoint = P.markingPoint ∘ e from
    funext (P.markingPoint_reindex e)]
  exact P.total.dualGraph_comp P.markingPoint e

/-- An isomorphism of pointed prestable curves over a separably closed field induces an
isomorphism of their dual graphs: the isomorphism `AlgebraicGeometry.Scheme.dualGraphIsoOfIso`
induced by the isomorphism of total spaces, which lies over `Spec K` and matches the markings. -/
def dualGraphIsoOfIso [IsSepClosed K] {P Q : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) : P.dualGraph.Iso Q.dualGraph :=
  Scheme.dualGraphIsoOfIso (K := K) (X := P.total) (Y := Q.total)
    ((Over.forget _).mapIso (toOver.mapIso e)) (Over.w (toOver.map e.hom)) _ _
    e.hom.hom_markingPoint

/-- The isomorphism of dual graphs carries a component of the blowup of the total space of `P`
to its image under the induced isomorphism of blowups. -/
@[simp]
theorem coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) (v : P.dualGraph.Vertex) :
    (Q.total.dualGraphVertexEquiv Q.markingPoint ((dualGraphIsoOfIso e).vertexEquiv v) :
        Set (Q.total.singularLocus K).blowup) =
      (Scheme.singularLocusBlowupIso (R := K) (X := P.total) (Y := Q.total)
          ((Over.forget _).mapIso (toOver.mapIso e)) (Over.w (toOver.map e.hom))).hom ''
        (P.total.dualGraphVertexEquiv P.markingPoint v) :=
  Scheme.coe_dualGraphVertexEquiv_dualGraphIsoOfIso_vertexEquiv ..

/-- The image of the component of the blowup of the total space of `Q` corresponding to a vertex
`v`, under the blowup morphism followed by a morphism `f` out of the total space, is the image of
the component `v` of the blowup of the total space of `P` under the blowup morphism followed by
the map of total spaces `e.hom.hom` and `f`. -/
theorem image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) {Z : Scheme.{u}}
    (f : Q.total ⟶ Z) (v : P.dualGraph.Vertex) :
    ((Q.total.singularLocus K).blowupToBase ≫ f) ''
        (Q.total.dualGraphVertexEquiv Q.markingPoint ((dualGraphIsoOfIso e).vertexEquiv v) :
          Set (Q.total.singularLocus K).blowup) =
      ((P.total.singularLocus K).blowupToBase ≫ e.hom.hom ≫ f) ''
        (P.total.dualGraphVertexEquiv P.markingPoint v : Set (P.total.singularLocus K).blowup) :=
  Scheme.image_blowupToBase_comp_dualGraphIsoOfIso_vertexEquiv ..

/-- The isomorphism of dual graphs carries a node of the total space of `P` to its image under the
map of total spaces `e.hom.hom`. -/
@[simp]
theorem dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv [IsSepClosed K]
    {P Q : PointedPrestableFamily (Spec (.of K)) n} (e : P ≅ Q) (x : P.dualGraph.Edge) :
    (Q.total.dualGraphEdgeEquiv Q.markingPoint ((dualGraphIsoOfIso e).edgeEquiv x) : Q.total) =
      e.hom.hom (P.total.dualGraphEdgeEquiv P.markingPoint x) :=
  Scheme.dualGraphEdgeEquiv_dualGraphIsoOfIso_edgeEquiv ..

/-- The isomorphism of dual graphs induced by the identity is the identity. -/
@[simp]
theorem dualGraphIsoOfIso_refl [IsSepClosed K] :
    dualGraphIsoOfIso (Iso.refl P) = DualGraph.Iso.refl _ :=
  Scheme.dualGraphIsoOfIso_refl ..

/-- The isomorphism of dual graphs induced by the inverse isomorphism is the inverse. -/
theorem dualGraphIsoOfIso_symm [IsSepClosed K] {P Q : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) : dualGraphIsoOfIso e.symm = (dualGraphIsoOfIso e).symm :=
  Scheme.dualGraphIsoOfIso_symm (K := K) (X := P.total) (Y := Q.total)
    ((Over.forget _).mapIso (toOver.mapIso e))
    (Over.w (toOver.map e.hom)) _ _ e.hom.hom_markingPoint

/-- The isomorphism of dual graphs induced by a composite of isomorphisms is the composite. -/
theorem dualGraphIsoOfIso_trans [IsSepClosed K] {P Q R : PointedPrestableFamily (Spec (.of K)) n}
    (e : P ≅ Q) (e' : Q ≅ R) :
    dualGraphIsoOfIso (e ≪≫ e') = (dualGraphIsoOfIso e).trans (dualGraphIsoOfIso e') :=
  Scheme.dualGraphIsoOfIso_trans (K := K) (X := P.total) (Y := Q.total) (Z := R.total)
    ((Over.forget _).mapIso (toOver.mapIso e))
    (Over.w (toOver.map e.hom)) _ _ e.hom.hom_markingPoint
    ((Over.forget _).mapIso (toOver.mapIso e')) (Over.w (toOver.map e'.hom)) _
    e'.hom.hom_markingPoint

section FieldExtension

variable [IsAlgClosed K] (L : Type u) [Field L] [Algebra K L] [IsSepClosed L]

/-- **The marked dual graph is invariant under extension of an algebraically closed field.** The
base change of a pointed prestable curve over an algebraically closed field `K` to a separably
closed field `L` has the same marked dual graph: components correspond by preimage under the
induced map of blowups, nodes by image, and the markings by image. -/
def dualGraphPullbackIso :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Iso P.dualGraph :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking _ _ fun i ↦
    P.pullback_fst_markingPoint L i

/-- The vertex map of `dualGraphPullbackIso` identifies components of the blowups by preimage
under the induced map of blowups. -/
@[simp]
theorem dualGraphPullbackIso_vertexEquiv_coe
    (w : (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Vertex) :
    ((P.total.singularLocus K).blowupMapOfEq
        (Scheme.singularLocus_eq_comap_of_isPullback (P.isPullback_pullback_scalarMap L))) ⁻¹'
      (P.total.dualGraphVertexEquiv P.markingPoint
        ((P.dualGraphPullbackIso L).vertexEquiv w)).val =
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total.dualGraphVertexEquiv
          (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint w).val :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking_vertexEquiv_coe _ _ _ w

/-- The edge map of `dualGraphPullbackIso` sends a node to its image under the first projection
of the base change. -/
@[simp]
theorem dualGraphPullbackIso_edgeEquiv_apply
    (y : (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.Edge) :
    (P.total.dualGraphEdgeEquiv P.markingPoint ((P.dualGraphPullbackIso L).edgeEquiv y) :
        P.total) =
      Limits.pullback.fst P.toBase (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        ((P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).total.dualGraphEdgeEquiv
          (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).markingPoint y).val :=
  (P.isPullback_pullback_scalarMap L).dualGraphIsoOfMarking_edgeEquiv_apply _ _ _ y

end FieldExtension

/-- For a pointed prestable curve `P` over a field `K` and an algebraically closed extension `L` of
`K`, the dual graph of the base change of `P` to `L` has arithmetic genus `dim_K H¹` of the
structure sheaf of `P`. -/
theorem arithmeticGenus_dualGraph_pullback (L : Type u) [Field L] [IsAlgClosed L] [Algebra K L] :
    (P.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).dualGraph.arithmeticGenus =
      Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P.total).obj 1) := by
  rw [← Scheme.genus_eq_arithmeticGenus_dualGraph, Scheme.genus_def,
    finrank_cohomology_trivial_eq_of_isPullback (P.isPullback_pullback_scalarMap L)]

/-! ### Conditions on the dual graphs of the geometric fibres

A geometric fibre of a pointed prestable family `P` over `S` is its base change `P.pullback x`
along a morphism `x : Spec Ω ⟶ S`, for an algebraically closed field `Ω`. The results of this
section hold for every condition `C` on marked dual graphs that is invariant under isomorphism of
graphs. They give the invariance, base change and descent of `PointedPrestableFamily.IsStable` and
`PointedPrestableFamily.IsSemistable` in `TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Stable`.
The graph isomorphisms `dualGraphIsoOfIso` and `dualGraphPullbackIso` carry `C` between fibres;
descent lifts points as in `TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap.of_pullback`. -/

section GraphCondition

variable (C : DualGraph.{u} (Fin n) → Prop)
  (hC : ∀ {G H : DualGraph.{u} (Fin n)}, G.Iso H → (C G ↔ C H))

section Family

variable {S T : Scheme.{u}} {P Q : PointedPrestableFamily S n}

include hC in
/-- Let `C` be a condition on marked dual graphs that is invariant under isomorphism of graphs.
For isomorphic pointed prestable families `P` and `Q`, the condition `C` holds for the dual graph
of every geometric fibre of `P` exactly when it holds for the dual graph of every geometric fibre
of `Q`. -/
theorem forall_dualGraph_pullback_iff_of_iso (e : P ≅ Q) :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
        C (P.pullback x).dualGraph) ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
        C (Q.pullback x).dualGraph :=
  -- `(pullbackFunctor x).obj P` is the fibre `P.pullback x` by definition (`pullbackFunctor_obj`).
  forall₄_congr fun _ _ _ x ↦ hC (dualGraphIsoOfIso (P := P.pullback x) (Q := Q.pullback x)
    ((pullbackFunctor x).mapIso e))

include hC in
/-- Let `C` be a condition on marked dual graphs that is invariant under isomorphism of graphs.
If `C` holds for the dual graph of every geometric fibre of a pointed prestable family `P`, then
it holds for the dual graph of every geometric fibre of the base change of `P` along any morphism
`b : T ⟶ S`. -/
theorem forall_dualGraph_pullback_pullback
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      C (P.pullback x).dualGraph)
    (b : T ⟶ S) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ T) :
    C ((P.pullback b).pullback y).dualGraph :=
  -- The fibre of the base change along `b` at a geometric point `y` is the fibre at `y ≫ b`.
  (hC (dualGraphIsoOfIso (P.pullbackCompIso b y))).mpr (h Ω (y ≫ b))

include hC in
/-- Let `C` be a condition on marked dual graphs that is invariant under isomorphism of graphs,
and let `b : T ⟶ S` be a surjective morphism. If `C` holds for the dual graph of every geometric
fibre of the base change along `b` of a pointed prestable family `P`, then it holds for the dual
graph of every geometric fibre of `P`. -/
theorem forall_dualGraph_pullback_of_surjective (b : T ⟶ S) [Surjective b]
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ T),
      C ((P.pullback b).pullback y).dualGraph)
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) :
    C (P.pullback x).dualGraph := by
  -- After an extension `Ω'` of `Ω`, `x` lifts along `b` to a geometric point `y` of `T`. The fibre
  -- of the base change at `y` is the extension to `Ω'` of that at `x`, with the same dual graph.
  obtain ⟨Ω', _, _, _, y, hy⟩ := b.exists_comp_eq_specMap_comp_of_surjective x
  have h₁ := (hC (dualGraphIsoOfIso (P.pullbackCompIso b y))).mp (h Ω' y)
  rw [hy] at h₁
  exact (hC ((P.pullback x).dualGraphPullbackIso Ω')).mp
    ((hC (dualGraphIsoOfIso (P.pullbackCompIso x _))).mpr h₁)

end Family

include hC in
/-- Let `C` be a condition on marked dual graphs that is invariant under isomorphism of graphs.
For a pointed prestable curve `P` over an algebraically closed field `K`, the condition `C` holds
for the dual graph of every geometric fibre of `P` exactly when it holds for the dual graph of
`P`. -/
theorem forall_dualGraph_pullback_iff_of_isAlgClosed [IsAlgClosed K] :
    (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of K)),
        C (P.pullback x).dualGraph) ↔ C P.dualGraph := by
  refine ⟨fun h ↦ (hC (dualGraphIsoOfIso P.pullbackIdIso)).mp (h K (𝟙 _)), fun h Ω _ _ x ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  -- For the algebra structure `φ.hom.toAlgebra`, `algebraMap K Ω` is `φ.hom` by definition, so
  -- the fibre at `Spec.map φ` is the extension of scalars of `P` to `Ω`, with the same dual graph.
  let : Algebra K Ω := φ.hom.toAlgebra
  exact (hC (P.dualGraphPullbackIso Ω)).mpr h

end GraphCondition

end PointedPrestableFamily

end TauCeti.AlgebraicGeometry
