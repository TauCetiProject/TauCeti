/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision

/-!
# The cosimplicial quotient of barycentric subdivision for straightening

For a simplex, collapse the subcube of nonempty subsets containing a given vertex
by forgetting all coordinates strictly below that vertex. We construct the quotient
on chains of subsets, show that it is cosimplicial and factor the last-vertex map.
We write `Qⁿ` for the quotient of the subdivided standard `n`-simplex, following Lurie.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2.
-/

public section

universe u

open CategoryTheory Simplicial PartialOrder Opposite MonoidalCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

noncomputable section

namespace straighteningSimplex

variable {n m : SimplexCategory} {d e : SimplexCategoryᵒᵖ}

/-- Two chains are identified when there is a vertex present throughout both chains
above which their coordinates agree. -/
def Rel (x y : (sd.{u}.obj n).obj d) : Prop :=
  ∃ i : ULift.{u} (Fin (n.len + 1)), ∀ k : Fin (d.unop.len + 1),
    i ∈ (x.obj k).finset ∧ i ∈ (y.obj k).finset ∧
      ∀ j, i < j → (j ∈ (x.obj k).finset ↔ j ∈ (y.obj k).finset)

variable {x y z : (sd.{u}.obj n).obj d}

/-- A common vertex and agreement above it characterize the collapse relation. -/
lemma rel_iff (x y : (sd.{u}.obj n).obj d) :
    Rel x y ↔ ∃ i : ULift.{u} (Fin (n.len + 1)), ∀ k : Fin (d.unop.len + 1),
      i ∈ (x.obj k).finset ∧ i ∈ (y.obj k).finset ∧
        ∀ j, i < j → (j ∈ (x.obj k).finset ↔ j ∈ (y.obj k).finset) := Iff.rfl

/-- Every chain is related to itself. -/
theorem Rel.refl (x : (sd.{u}.obj n).obj d) : Rel x x := by
  obtain ⟨i, hi⟩ := (x.obj 0).nonempty
  refine ⟨i, fun k ↦ ?_⟩
  have h : x.obj 0 ≤ x.obj k := leOfHom (x.map (homOfLE (Fin.zero_le k)))
  exact ⟨h hi, h hi, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of the coordinate collapse. -/
theorem Rel.symm (h : Rel x y) : Rel y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun k ↦ ⟨(hi k).2.1, (hi k).1, fun j hj ↦ ((hi k).2.2 j hj).symm⟩⟩

/-- The collapse relation is transitive. -/
theorem Rel.trans (h : Rel x y) (h' : Rel y z) : Rel x z := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  obtain hij | rfl | hji := lt_trichotomy i j
  · exact ⟨j, fun k ↦ ⟨((hi k).2.2 j hij).mpr (hj k).1, (hj k).2.1, fun l hl ↦
      ((hi k).2.2 l (hij.trans hl)).trans ((hj k).2.2 l hl)⟩⟩
  · exact ⟨i, fun k ↦ ⟨(hi k).1, (hj k).2.1, fun l hl ↦
      ((hi k).2.2 l hl).trans ((hj k).2.2 l hl)⟩⟩
  · exact ⟨i, fun k ↦ ⟨(hi k).1, ((hj k).2.2 i hji).mp (hi k).2.1, fun l hl ↦
      ((hi k).2.2 l hl).trans ((hj k).2.2 l (hji.trans hl))⟩⟩

/-- Restricting or repeating entries in a chain preserves each identification. -/
theorem Rel.reindex (h : Rel x y) (f : d ⟶ e) :
    Rel ((sd.obj n).map f x) ((sd.obj n).map f y) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun k ↦ hi (f.unop k)⟩

/-- Images of subsets under a monotone map preserve the collapse, including when
several vertices are identified. -/
theorem Rel.map (h : Rel x y) (f : n ⟶ m) :
    Rel ((sd.map f).app d x) ((sd.map f).app d y) := by
  let g := (toPartOrd.{u}.map f).hom
  obtain ⟨i, hi⟩ := h
  refine ⟨g i, fun k ↦ ?_⟩
  obtain ⟨hx, hy, he⟩ := hi k
  refine ⟨(NonemptyFiniteChains.mem_map_iff (x.obj k) g _).2 ⟨i, hx, rfl⟩,
    (NonemptyFiniteChains.mem_map_iff (y.obj k) g _).2 ⟨i, hy, rfl⟩, ?_⟩
  intro j hj
  have agree (l) (hl : g l = j) : l ∈ (x.obj k).finset ↔ l ∈ (y.obj k).finset := by
    refine he l (lt_of_not_ge fun h ↦ hj.not_ge ?_)
    exact hl ▸ g.monotone h
  refine (NonemptyFiniteChains.mem_map_iff (x.obj k) g j).trans
    (Iff.trans ?_ (NonemptyFiniteChains.mem_map_iff (y.obj k) g j).symm)
  exact exists_congr fun l ↦
    ⟨fun ⟨hl, e⟩ ↦ ⟨(agree l e).mp hl, e⟩, fun ⟨hl, e⟩ ↦ ⟨(agree l e).mpr hl, e⟩⟩

/-- The quotient relation in each bidegree. -/
def setoid (n : SimplexCategory) (d : SimplexCategoryᵒᵖ) : Setoid ((sd.{u}.obj n).obj d) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

/-- The quotient of the nerve of nonempty subsets of a simplex by the coordinate
collapses on subcubes containing a given vertex. -/
def quotientObj (n : SimplexCategory) : SSet.{u} where
  obj d := Quotient (setoid n d)
  map f := TypeCat.ofHom (Quotient.map ((sd.obj n).map f) (fun _ _ h ↦ Rel.reindex h f))
  map_id d := by
    ext x
    induction x using Quotient.inductionOn with
    | _ s => exact congrArg (Quotient.mk (setoid n d)) (by simp)
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn with
    | _ s => exact congrArg (Quotient.mk _) (by simp)

/-- The quotient projection from the subdivided simplex. -/
private def quotientProj (n : SimplexCategory) : sd.{u}.obj n ⟶ quotientObj n where
  app d := TypeCat.ofHom (Quotient.mk (setoid n d))
  naturality _ _ _ := rfl

private instance (n : SimplexCategory) : Epi (quotientProj.{u} n) := by
  have h (d : SimplexCategoryᵒᵖ) : Epi ((quotientProj.{u} n).app d) :=
    (CategoryTheory.epi_iff_surjective _).2 (fun x ↦ Quotient.mk_surjective x)
  exact NatTrans.epi_of_epi_app _

/-- A monotone map of indexing simplices acts on each chain by taking images. -/
def quotientMap (f : n ⟶ m) : quotientObj.{u} n ⟶ quotientObj m where
  app d := TypeCat.ofHom (Quotient.map ((sd.map f).app d) (fun _ _ h ↦ Rel.map h f))
  naturality d e g := by
    ext x
    induction x using Quotient.inductionOn with
    | _ s =>
      exact congrArg (Quotient.mk (setoid m e))
        (ConcreteCategory.congr_hom ((sd.map f).naturality g) s)

@[reassoc (attr := simp)]
private lemma quotientProj_map (f : n ⟶ m) :
    quotientProj.{u} n ≫ quotientMap f = sd.map f ≫ quotientProj m := (rfl)

end straighteningSimplex

/-- The cosimplicial simplicial set of coordinate collapses used in straightening. -/
def straighteningSimplex : SimplexCategory ⥤ SSet.{u} where
  obj := straighteningSimplex.quotientObj
  map := straighteningSimplex.quotientMap
  map_id n := by
    rw [← cancel_epi (straighteningSimplex.quotientProj n)]
    simp
  map_comp f g := by
    rw [← cancel_epi (straighteningSimplex.quotientProj _)]
    simp

/-- The object of the cosimplicial quotient in degree `n`. -/
@[simp]
lemma straighteningSimplex_obj (n : SimplexCategory) :
    (straighteningSimplex.{u}).obj n = straighteningSimplex.quotientObj n := (rfl)

/-- The action of the cosimplicial quotient in the quotient coordinates. -/
lemma straighteningSimplex_map {n m : SimplexCategory} (f : n ⟶ m) :
    (straighteningSimplex.{u}).map f = eqToHom (straighteningSimplex_obj n) ≫
      straighteningSimplex.quotientMap f ≫ eqToHom (straighteningSimplex_obj m).symm := by
  exact ((Category.id_comp _).trans (Category.comp_id (straighteningSimplex.quotientMap f))).symm

namespace straighteningSimplex

variable {n : SimplexCategory} {d : SimplexCategoryᵒᵖ}

/-- The quotient projection in degree `n`. -/
def proj (n : SimplexCategory) : sd.{u}.obj n ⟶ straighteningSimplex.obj n :=
  quotientProj n

@[reassoc (attr := simp)]
lemma proj_map {m : SimplexCategory} (f : n ⟶ m) :
    proj.{u} n ≫ straighteningSimplex.map f = sd.map f ≫ proj m := (rfl)

/-- Simplices of the quotient are classes of chains under coordinate collapse. -/
def objEquiv (n : SimplexCategory) (d : SimplexCategoryᵒᵖ) :
    (straighteningSimplex.{u}.obj n).obj d ≃ Quotient (setoid n d) :=
  Equiv.refl _

/-- The projection takes a chain to its quotient class. -/
@[simp]
lemma proj_app_apply (x : (sd.{u}.obj n).obj d) :
    objEquiv n d ((proj n).app d x) = Quotient.mk (setoid n d) x := (rfl)

instance (n : SimplexCategory) : Epi (proj.{u} n) :=
  inferInstanceAs (Epi (quotientProj n))

/-- The induced map takes a chain's class to the class of its image. -/
@[simp]
lemma map_app_proj_app {m : SimplexCategory} (f : n ⟶ m) (x : (sd.{u}.obj n).obj d) :
    (straighteningSimplex.map f).app d ((proj n).app d x) =
      (proj m).app d ((sd.map f).app d x) := (rfl)

/-- The projections assemble into a cosimplicial map out of subdivision. -/
def projection : sd.{u} ⟶ straighteningSimplex where
  app n := proj n
  naturality _ _ _ := rfl

/-- The component of the cosimplicial projection is the quotient projection. -/
@[simp]
lemma projection_app (n : SimplexCategory) : projection.{u}.app n = proj n := (rfl)

instance (n : SimplexCategory) : Epi (projection.{u}.app n) :=
  inferInstanceAs (Epi (proj n))

/-- A map on the subdivision constant on the collapsed coordinates factors through
the projection, simplicially in the chain variable. -/
def desc {X : SSet.{u}} (p : sd.obj n ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → p.app d x = p.app d y) :
    straighteningSimplex.obj n ⟶ X where
  app d := TypeCat.ofHom (Quotient.lift (p.app d) (h (d := d)))
  naturality d e f := by
    ext x
    induction x using Quotient.inductionOn with
    | _ s => exact ConcreteCategory.congr_hom (p.naturality f) s

@[reassoc (attr := simp)]
lemma proj_desc {X : SSet.{u}} (p : sd.obj n ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → p.app d x = p.app d y) :
    proj n ≫ desc p h = p := (rfl)

/-- The factorization on a representative of a quotient simplex. -/
@[simp]
lemma desc_app_proj_app {X : SSet.{u}} (p : sd.obj n ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → p.app d x = p.app d y)
    (x : (sd.obj n).obj d) : (desc p h).app d ((proj n).app d x) = p.app d x := (rfl)

/-- A family parametrized by `K` descends through the quotient if each parameter gives
the same value on related chains. -/
def descProd {K X : SSet.{u}} (p : sd.obj n ⊗ K ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → ∀ t : K.obj d,
      p.app d (x, t) = p.app d (y, t)) :
    (straighteningSimplex).obj n ⊗ K ⟶ X where
  app d := TypeCat.ofHom fun z ↦
    Quotient.lift (fun x ↦ p.app d (x, z.2)) (fun x y hxy ↦ h x y hxy z.2) z.1
  naturality d e f := by
    ext z
    obtain ⟨x, t⟩ := z
    induction x using Quotient.inductionOn with
    | _ s => exact ConcreteCategory.congr_hom (p.naturality f) ((s, t) : (sd.obj n ⊗ K).obj d)

/-- Precomposing a descended family by the projection recovers the original family. -/
@[reassoc (attr := simp)]
lemma whiskerRight_proj_descProd {K X : SSet.{u}} (p : sd.obj n ⊗ K ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → ∀ t : K.obj d,
      p.app d (x, t) = p.app d (y, t)) :
    proj n ▷ K ≫ descProd p h = p := by
  ext d z
  rfl

/-- Evaluate a descended family on a representative and a parameter. -/
@[simp↓]
lemma descProd_app_proj_app {K X : SSet.{u}} (p : sd.obj n ⊗ K ⟶ X)
    (h : ∀ ⦃d⦄ (x y : (sd.obj n).obj d), Rel x y → ∀ t : K.obj d,
      p.app d (x, t) = p.app d (y, t)) (x : (sd.obj n).obj d) (t : K.obj d) :
    (descProd p h).app d ((proj n).app d x, t) = p.app d (x, t) := (rfl)

/-- Identify exactly the chains in each fiber of the projection. -/
@[simp]
theorem proj_eq_iff (x y : (sd.{u}.obj n).obj d) :
    (proj n).app d x = (proj n).app d y ↔ Rel x y :=
  Quotient.eq

private theorem max_le_of_rel {x y : (sd.{u}.obj n).obj d} (h : Rel x y)
    (k : Fin (d.unop.len + 1)) :
    lastVertexOrderHom n (x.obj k) ≤ lastVertexOrderHom n (y.obj k) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨_, hy, he⟩ := hi k
  refine (lastVertexOrderHom_le_iff n (x.obj k) _).2 fun j hj ↦ ?_
  have hmax := (lastVertexOrderHom_le_iff n (y.obj k) _).1 le_rfl
  rcases le_or_gt j i with hji | hij
  · exact hji.trans (hmax _ hy)
  · exact hmax _ ((he j hij).mp hj)

/-- Related chains have identical pointwise maxima. -/
lemma Rel.lastVertexOrderHom_eq {x y : (sd.{u}.obj n).obj d} (h : Rel x y)
    (k : Fin (d.unop.len + 1)) :
    lastVertexOrderHom n (x.obj k) = lastVertexOrderHom n (y.obj k) :=
  le_antisymm (max_le_of_rel h k) (max_le_of_rel h.symm k)

/-- Collapsing coordinates below a common vertex never changes any last vertex. -/
theorem Rel.sdLastVertex_app_eq {x y : (sd.{u}.obj n).obj d} (h : Rel x y) :
    (sdLastVertex.app n).app d x = (sdLastVertex.app n).app d y := by
  induction n using SimplexCategory.rec with | _ n
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  apply SSet.stdSimplex.ext
  intro i
  rw [sdLastVertex_app_apply, sdLastVertex_app_apply]
  exact congrArg ULift.down (h.lastVertexOrderHom_eq i)

/-- The largest-element comparison from the quotient to the ordinary simplex. -/
def lastVertex : straighteningSimplex.{u} ⟶ SSet.stdSimplex where
  app n := desc (sdLastVertex.app n) fun _ _ _ h ↦ h.sdLastVertex_app_eq
  naturality n m f := by
    rw [← cancel_epi (proj n), proj_map_assoc, proj_desc, proj_desc_assoc]
    exact sdLastVertex.naturality f

/-- On representatives the quotient comparison is the original last-vertex map. -/
@[simp, reassoc]
lemma proj_lastVertex (n : SimplexCategory) :
    proj.{u} n ≫ lastVertex.app n = sdLastVertex.app n := (rfl)

/-- The subdivision comparison factors through the quotient. -/
@[reassoc (attr := simp)]
lemma projection_lastVertex : projection.{u} ≫ lastVertex = sdLastVertex := (rfl)

end straighteningSimplex

end

end TauCeti.SimplexCategory
