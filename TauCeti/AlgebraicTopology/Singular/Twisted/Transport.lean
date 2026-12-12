/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.TopologicalSimplex

/-!
# Simplex transport in the fundamental groupoid

Twisted singular chains and cochains attach to each singular simplex `σ` the fibre of a local
coefficient system at its initial vertex `initialVertex σ`. Reindexing `σ` along a morphism
`α : m ⟶ n` in `SimplexCategoryᵒᵖ` moves its initial vertex inside the topological simplex, and
because the topological simplex is simply connected there is a canonical path class
`vertexTransport α σ` in the fundamental groupoid joining the old initial vertex to the new one.

This file develops the transport morphisms `pathTransport` (between arbitrary points of a singular
simplex) and `vertexTransport` (between initial vertices under simplicial reindexing), together
with their functoriality and compatibility with continuous maps. Both twisted singular chains
(`TauCeti.AlgebraicTopology.Singular.Twisted.Basic`) and direct twisted singular cochains
(`TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic`) build on these identities.

## Main declarations

* `TauCeti.LocalCoefficientSystem.initialVertex`: the initial vertex of a singular simplex as an
  object of the fundamental groupoid.
* `TauCeti.LocalCoefficientSystem.pathTransport`: the canonical path class in the fundamental
  groupoid obtained by running a singular simplex between two points of its domain simplex.
* `TauCeti.LocalCoefficientSystem.vertexTransport`: the transport from the initial vertex of a
  singular simplex to the initial vertex of its reindexing.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H.
-/

public section

noncomputable section

open CategoryTheory SimplexCategory

open scoped Simplicial

universe v

namespace TauCeti

namespace LocalCoefficientSystem

variable {X Y : TopCat.{v}} {m n p : SimplexCategoryᵒᵖ}

/-- The initial vertex of a singular simplex, as an object of the fundamental groupoid. -/
-- This is an `abbrev` so that the coefficient module attached to a simplex stays transparent to
-- unification.
abbrev initialVertex (σ : (TopCat.toSSet.obj X).obj n) : FundamentalGroupoid X :=
  ⟨TopCat.simplexMap σ (toTopInitialVertex n.unop)⟩

/-- The initial vertex is evaluation at the first vertex of the standard simplex. -/
lemma initialVertex_eq (σ : (TopCat.toSSet.obj X).obj n) :
    initialVertex σ = FundamentalGroupoid.mk
      (X.toSSetObjEquiv n σ (Convexity.StdSimplex.single 0)) := by
  apply congrArg FundamentalGroupoid.mk
  exact congrArg (X.toSSetObjEquiv n σ) (toTopInitialVertex_down n.unop)

/-- The initial vertex of a singular zero-simplex is its underlying point. -/
@[simp]
lemma initialVertex_zero (σ : (TopCat.toSSet.obj X) _⦋0⦌) :
    initialVertex σ = FundamentalGroupoid.mk (TopCat.toSSetObj₀Equiv σ) := by
  apply congrArg FundamentalGroupoid.mk
  exact congrArg (TopCat.simplexMap σ) (Subsingleton.elim _ _)

/-- The morphism of the fundamental groupoid of `X` obtained by running a singular simplex along
the unique path class between two points of its simplex. -/
def pathTransport (σ : (TopCat.toSSet.obj X).obj n) (z w : toTop.{v}.obj n.unop) :
    (⟨TopCat.simplexMap σ z⟩ : FundamentalGroupoid X) ⟶ ⟨TopCat.simplexMap σ w⟩ :=
  (TopCat.simplexMap σ).pathClass z w

/-- Transport inside a simplex is the path class inside the image of the simplex, from the image
of one point to the image of the other. -/
lemma pathTransport_eq_pathClass (σ : (TopCat.toSSet.obj X).obj n) (z w : toTop.{v}.obj n.unop) :
    pathTransport σ z w = (TopCat.simplexMap σ).pathClass z w := (rfl)

/-- Transport inside a simplex is represented by the image of any path joining its endpoints. -/
lemma pathTransport_eq_mk (σ : (TopCat.toSSet.obj X).obj n)
    {z w : toTop.{v}.obj n.unop} (q : Path z w) :
    pathTransport σ z w = Path.Homotopic.Quotient.mk
      (q.map (TopCat.simplexMap σ).continuous) := (TopCat.simplexMap σ).pathClass_eq_mk q

/-- Transport inside a simplex is the image of the unique path class of the topological simplex
under the map of fundamental groupoids induced by the simplex. -/
lemma pathTransport_def (σ : (TopCat.toSSet.obj X).obj n) (z w : toTop.{v}.obj n.unop) :
    pathTransport σ z w = (FundamentalGroupoid.map (TopCat.simplexMap σ)).map
      (default : (⟨z⟩ : FundamentalGroupoid (toTop.{v}.obj n.unop)) ⟶ ⟨w⟩) := by
  obtain ⟨q⟩ := PathConnectedSpace.joined z w
  rw [pathTransport_eq_mk σ q, Subsingleton.elim
    (default : (⟨z⟩ : FundamentalGroupoid (toTop.{v}.obj n.unop)) ⟶ ⟨w⟩)
    (Path.Homotopic.Quotient.mk q)]
  exact Path.Homotopic.Quotient.mk_map q (TopCat.simplexMap σ)

/-- Transport inside a simplex from a point to itself is the identity. -/
@[simp]
lemma pathTransport_self (σ : (TopCat.toSSet.obj X).obj n) (z : toTop.{v}.obj n.unop) :
    pathTransport σ z z = 𝟙 _ := (TopCat.simplexMap σ).pathClass_self z

/-- Transports inside a simplex compose: running from `z` to `w` and then from `w` to `y` is
running from `z` to `y`. -/
@[reassoc (attr := simp)]
lemma pathTransport_comp (σ : (TopCat.toSSet.obj X).obj n)
    (z w y : toTop.{v}.obj n.unop) :
    pathTransport σ z w ≫ pathTransport σ w y = pathTransport σ z y :=
  (TopCat.simplexMap σ).pathClass_comp_pathClass z w y

/-- Transport inside a simplex may be moved along an equality of its target point. -/
@[reassoc]
lemma pathTransport_eqToHom (σ : (TopCat.toSSet.obj X).obj n) (z : toTop.{v}.obj n.unop)
    {w w' : toTop.{v}.obj n.unop} (h : w = w') :
    pathTransport σ z w ≫
        eqToHom (congrArg (fun y ↦ (⟨TopCat.simplexMap σ y⟩ : FundamentalGroupoid X)) h) =
      pathTransport σ z w' := by
  subst h
  simp

/-- Transport inside a reindexed simplex is transport inside the original simplex, between the
images of the two points under the reindexing. -/
lemma pathTransport_map (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m)
    (z w : toTop.{v}.obj n.unop) :
    pathTransport ((TopCat.toSSet.obj X).map α σ) z w =
      pathTransport σ (toTop.map α.unop z) (toTop.map α.unop w) :=
  -- The simplex `(TopCat.toSSet.obj X).map α σ` is definitionally `σ` precomposed with the
  -- reindexing map of topological simplices.
  (TopCat.simplexMap σ).pathClass_comp (toTop.map α.unop).hom z w

/-- Pushing a singular simplex forward along a continuous map carries transport inside it to
transport inside the image simplex. -/
lemma map_pathTransport (f : X ⟶ Y) (σ : (TopCat.toSSet.obj X).obj n)
    (z w : toTop.{v}.obj n.unop) :
    (FundamentalGroupoid.map f.hom).map (pathTransport σ z w) =
      pathTransport ((TopCat.toSSet.map f).app n σ) z w :=
  ContinuousMap.map_pathClass f.hom (TopCat.simplexMap σ) z w

/-- Transport inside equal simplices between equal points agrees up to the identification of the
endpoints. -/
lemma pathTransport_heq {σ σ' : (TopCat.toSSet.obj X).obj n} {z z' w w' : toTop.{v}.obj n.unop}
    (hσ : σ = σ') (hz : z = z') (hw : w = w') :
    pathTransport σ z w ≍ pathTransport σ' z' w' := by
  subst hσ hz hw
  rfl

/-- The transport from the initial vertex of a singular `m`-simplex `σ` to the initial vertex of
the singular `n`-simplex obtained from `σ` by reindexing along `α`. -/
def vertexTransport (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    initialVertex σ ⟶ initialVertex ((TopCat.toSSet.obj X).map α σ) :=
  pathTransport σ (toTopInitialVertex m.unop) (toTop.map α.unop (toTopInitialVertex n.unop))

/-- Vertex transport is transport inside the simplex between the two initial vertices. -/
lemma vertexTransport_def (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    vertexTransport α σ = pathTransport σ (toTopInitialVertex m.unop)
      (toTop.map α.unop (toTopInitialVertex n.unop)) := (rfl)

/-- Pushing a simplex forward carries vertex transport to vertex transport in its image. -/
lemma map_vertexTransport (f : X ⟶ Y) (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    (FundamentalGroupoid.map f.hom).map (vertexTransport α σ) =
      vertexTransport α ((TopCat.toSSet.map f).app m σ) := by
  simp only [vertexTransport_def]
  exact map_pathTransport f σ _ _

/-- Inverse vertex transport runs inside the original simplex from the reindexed initial
vertex back to the original initial vertex. -/
lemma inv_vertexTransport (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    inv (vertexTransport α σ) =
      pathTransport σ (toTop.map α.unop (toTopInitialVertex n.unop))
        (toTopInitialVertex m.unop) := by
  apply IsIso.inv_eq_of_hom_inv_id
  simp only [vertexTransport_def]
  exact (pathTransport_comp σ _ _ _).trans (pathTransport_self σ _)

/-- Vertex transport is represented by the image of any path to the reindexed initial vertex. -/
lemma vertexTransport_eq_mk (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m)
    (q : Path (toTopInitialVertex m.unop)
      (toTop.map α.unop (toTopInitialVertex n.unop))) :
    vertexTransport α σ = Path.Homotopic.Quotient.mk
      (q.map (TopCat.simplexMap σ).continuous) := by
  rw [vertexTransport, pathTransport_eq_mk σ q]

/-- Vertex transport is the path class inside the simplex between the two vertices. -/
lemma vertexTransport_eq_pathClass (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m) :
    vertexTransport α σ = (TopCat.simplexMap σ).pathClass (toTopInitialVertex m.unop)
      (toTop.map α.unop (toTopInitialVertex n.unop)) := (rfl)

/-- Reindexing along an identity does not move the initial vertex, so the transport it induces is
the `eqToHom` between the two (equal) initial vertices. -/
lemma vertexTransport_id (σ : (TopCat.toSSet.obj X).obj n) :
    vertexTransport (𝟙 n) σ = eqToHom (by simp) := by
  have hz : toTopInitialVertex n.unop =
      toTop.{v}.map (𝟙 n).unop (toTopInitialVertex n.unop) := by
    rw [unop_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [vertexTransport, ← pathTransport_eqToHom σ (toTopInitialVertex n.unop) hz,
    pathTransport_self, Category.id_comp]
  -- Both sides are now `eqToHom` between the same two objects; proof irrelevance finishes.
  rfl

/-- Reindexing along a composite induces the composite of the two vertex transports, up to the
canonical identification of the two resulting simplices. -/
lemma vertexTransport_comp (α : m ⟶ n) (β : n ⟶ p)
    (σ : (TopCat.toSSet.obj X).obj m) :
    vertexTransport α σ ≫ vertexTransport β ((TopCat.toSSet.obj X).map α σ) =
      vertexTransport (α ≫ β) σ ≫ eqToHom (by simp) := by
  have hz : toTop.{v}.map (α ≫ β).unop (toTopInitialVertex p.unop) =
      toTop.{v}.map α.unop (toTop.{v}.map β.unop (toTopInitialVertex p.unop)) := by
    rw [unop_comp, CategoryTheory.Functor.map_comp]
    rfl
  simp only [vertexTransport, pathTransport_map]
  exact (pathTransport_comp σ _ _ _).trans
    (pathTransport_eqToHom σ (toTopInitialVertex m.unop) hz).symm

/-- Reindexing along a morphism which fixes `0` does not move the initial vertex. -/
lemma initialVertex_eq_initialVertex_map (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m)
    (hα : α.unop.toOrderHom 0 = 0) :
    initialVertex σ = initialVertex ((TopCat.toSSet.obj X).map α σ) :=
  congrArg (fun z ↦ (⟨TopCat.simplexMap σ z⟩ : FundamentalGroupoid X))
    (toTop_map_toTopInitialVertex _ hα).symm

/-- Transport between initial vertices along a reindexing which fixes `0` is an identity. -/
lemma vertexTransport_eq_eqToHom (α : m ⟶ n) (σ : (TopCat.toSSet.obj X).obj m)
    (hα : α.unop.toOrderHom 0 = 0) :
    vertexTransport α σ = eqToHom (initialVertex_eq_initialVertex_map α σ hα) := by
  refine eq_of_heq ((pathTransport_heq rfl rfl (toTop_map_toTopInitialVertex _ hα)).trans ?_)
  rw [pathTransport_self]
  exact (eqToHom_heq_id_dom _ _ _).symm

/-- Transport between initial vertices along the zeroth face is transport along the first edge of
the simplex. -/
lemma vertexTransport_δ_zero_heq {k : ℕ} (τ : (TopCat.toSSet.obj X) _⦋k + 1⦌) :
    vertexTransport (δ 0).op τ ≍
      pathTransport ((TopCat.toSSet.obj X).map (mkOfLe 0 1 (by simp)).op τ)
        (toTopInitialVertex ⦋1⦌) (toTop.map (δ 0) (toTopInitialVertex ⦋0⦌)) := by
  rw [vertexTransport, pathTransport_map]
  exact pathTransport_heq rfl (toTop_map_mkOfLe_toTopInitialVertex k).symm
    (toTop_map_mkOfLe_toTop_map_δ_zero k).symm

end LocalCoefficientSystem

end TauCeti
