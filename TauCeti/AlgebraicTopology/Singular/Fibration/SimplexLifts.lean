/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.MappingSpace.Lifts

/-!
# The simplicial space of lifts of singular simplices

Let `p : E ⟶ B` be a continuous map. A singular simplex `w : Δⁿ → E` is a lift of the singular
simplex `p ∘ w` of `B`, so the singular `n`-simplices of `E` are the disjoint union, over the
singular `n`-simplices `σ` of `B`, of the lifts of `σ` along `p`. Topologizing each summand as a
subspace of the mapping space `C(Δⁿ, E)`, and the union as a disjoint union, gives a space

`⨆_σ {w : Δⁿ → E | p ∘ w = σ}`,

and reindexing simplices makes these spaces into a simplicial space `TopCat.Hom.simplexLifts p`.
The topology remembers how a lift moves inside the fibres of `p` but not how `σ` moves in `B`:
Dress obtains the Serre spectral sequence of a fibration from the bisimplicial set of singular
simplices of this simplicial space.

## Main definitions

* `TopCat.Hom.simplexLifts`: the simplicial space of lifts of singular simplices.
* `TopCat.Hom.simplexLiftsι`: the inclusion of the space of lifts of one singular simplex.
* `TopCat.Hom.constLift`: a singular simplex of `E`, as a singular `0`-simplex of the simplicial
  space of lifts.

## Main results

* `TopCat.Hom.simplexLifts_ext`: a point of the simplicial space is determined by its underlying
  map `Δⁿ → E`.
* `TopCat.Hom.simplexLiftsι_comp_map`: on the lifts of `σ`, a simplicial structure map is the
  restriction of lifts along the reindexing map of topological simplices.

## References

* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178.
-/

public section

noncomputable section

open CategoryTheory TauCeti Opposite

open scoped Simplicial

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B)

/-- The space of lifts along `p : E ⟶ B` of a singular simplex `σ` of `B`, a subspace of the mapping
space `C(Δⁿ, E)`. -/
abbrev liftsOfSimplex {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) : TopCat.{u} :=
  ((mappingSpace (SimplexCategory.toTop.{u}.obj n.unop)).map p).fiber (TopCat.simplexMap σ)

/-- The space of all lifts along `p : E ⟶ B` of singular `n`-simplices of `B`: the disjoint union,
over the singular simplices `σ`, of the spaces of lifts of `σ`. -/
abbrev simplexLiftsObj (n : SimplexCategoryᵒᵖ) : TopCat.{u} :=
  TopCat.of (Σ σ : (TopCat.toSSet.obj B).obj n, p.liftsOfSimplex σ)

variable {p} in
/-- A point of the space of lifts of singular simplices is determined by its underlying map
`Δⁿ → E`, since the simplex it lifts is the composite of this map with `p`. -/
lemma simplexLifts_ext {n : SimplexCategoryᵒᵖ} {x y : p.simplexLiftsObj n}
    (h : (x.2.val : C(SimplexCategory.toTop.{u}.obj n.unop, E)) = y.2.val) : x = y := by
  obtain ⟨σ, w, hw⟩ := x
  obtain ⟨τ, w', hw'⟩ := y
  obtain rfl : w = w' := h
  obtain rfl : σ = τ := TopCat.simplexMap_injective (hw.symm.trans hw')
  rfl

/-- The map of spaces of lifts induced by a reindexing `α` of simplices: it sends a lift `w` of `σ`
to the lift `w ∘ α` of the reindexed simplex. -/
def simplexLiftsMap {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) :
    p.simplexLiftsObj m ⟶ p.simplexLiftsObj n :=
  TopCat.ofHom ⟨fun x ↦ ⟨(TopCat.toSSet.obj B).map α x.1,
      p.liftPrecomp (SimplexCategory.toTop.map α.unop) (TopCat.simplexMap x.1)
        (TopCat.simplexMap_map α x.1).symm x.2⟩,
    continuous_sigma fun σ ↦ (continuous_sigmaMk (σ := fun τ ↦ p.liftsOfSimplex (n := n) τ)).comp
      (p.liftPrecomp (SimplexCategory.toTop.map α.unop) (TopCat.simplexMap σ)
        (TopCat.simplexMap_map α σ).symm).hom.continuous⟩

/-- A reindexed lift is a lift of the reindexed simplex. -/
@[simp]
lemma fst_simplexLiftsMap_apply {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) (x : p.simplexLiftsObj m) :
    (p.simplexLiftsMap α x).1 = (TopCat.toSSet.obj B).map α x.1 :=
  (rfl)

/-- The map underlying a reindexed lift is the composite of the lift with the reindexing map of
topological simplices. -/
@[simp]
lemma coe_simplexLiftsMap_apply {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) (x : p.simplexLiftsObj m) :
    (p.simplexLiftsMap α x).2.val = ContinuousMap.comp
      (x.2.val : C(SimplexCategory.toTop.{u}.obj m.unop, E))
      (SimplexCategory.toTop.map α.unop).hom :=
  p.coe_liftPrecomp_apply (SimplexCategory.toTop.map α.unop) (TopCat.simplexMap x.1)
    (TopCat.simplexMap_map α x.1).symm x.2

/-- **The simplicial space of lifts of singular simplices** along `p : E ⟶ B`. In degree `n` it is
the disjoint union, over the singular `n`-simplices `σ` of `B`, of the spaces of lifts `Δⁿ → E` of
`σ` along `p`. -/
@[expose, simps]
def simplexLifts : SimplicialObject TopCat.{u} where
  obj := p.simplexLiftsObj
  map := p.simplexLiftsMap
  map_id n := TopCat.ext fun x ↦ simplexLifts_ext <| by
    rw [coe_simplexLiftsMap_apply]
    simp only [unop_id, CategoryTheory.Functor.map_id, TopCat.hom_id, ContinuousMap.id_apply]
    exact ContinuousMap.comp_id _
  map_comp {l m _} α β := TopCat.ext fun x ↦ simplexLifts_ext <| by
    rw [ConcreteCategory.comp_apply, coe_simplexLiftsMap_apply, coe_simplexLiftsMap_apply,
      coe_simplexLiftsMap_apply]
    simp only [unop_comp, CategoryTheory.Functor.map_comp, TopCat.hom_comp]
    exact (ContinuousMap.comp_assoc _ _ _).symm

/-- The inclusion of the space of lifts of a singular simplex `σ` into the simplicial space of lifts
of singular simplices. -/
abbrev simplexLiftsι {n : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj B).obj n) :
    p.liftsOfSimplex σ ⟶ p.simplexLifts.obj n :=
  sigmaι (fun τ : (TopCat.toSSet.obj B).obj n ↦ p.liftsOfSimplex τ) σ

/-- On the lifts of a singular simplex `σ`, the simplicial structure map of a reindexing `α` is the
restriction of lifts along the map of topological simplices induced by `α`. -/
@[reassoc]
lemma simplexLiftsι_comp_map {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n)
    (σ : (TopCat.toSSet.obj B).obj m) :
    p.simplexLiftsι σ ≫ p.simplexLifts.map α =
      p.liftPrecomp (SimplexCategory.toTop.map α.unop) (TopCat.simplexMap σ)
        (TopCat.simplexMap_map α σ).symm ≫ p.simplexLiftsι ((TopCat.toSSet.obj B).map α σ) :=
  (rfl)

/-- A singular simplex `σ` of `E` is a lift of the singular simplex `p ∘ σ` of `B`, that is, a point
of the simplicial space of lifts. This is the corresponding singular `0`-simplex. -/
@[expose]
def constLift {s : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj E).obj s) :
    (TopCat.toSSet.obj (p.simplexLifts.obj s)).obj (op ⦋0⦌) :=
  TopCat.toSSetObj₀Equiv.symm ⟨(TopCat.toSSet.map p).app s σ, ⟨TopCat.simplexMap σ, rfl⟩⟩

/-- At every point, the singular `0`-simplex `TopCat.Hom.constLift σ` is the lift `σ`. -/
@[simp]
lemma coe_simplexMap_constLift {s : SimplexCategoryᵒᵖ} (σ : (TopCat.toSSet.obj E).obj s)
    (x : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    dsimp% (TopCat.simplexMap (p.constLift σ) x).2.val = TopCat.simplexMap σ :=
  -- `rw` cannot rewrite under the dependent projection `.2`, so the projection is applied by hand
  congrArg (fun z : p.simplexLiftsObj s ↦ z.2.val)
    (TopCat.simplexMap_toSSetObj₀Equiv_symm_apply _ x)

end TopCat.Hom
