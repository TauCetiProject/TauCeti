/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision

/-!
# The cosimplicial quotient of barycentric subdivision for straightening

For a simplex, collapse the subcube of nonempty subsets containing a given vertex
by forgetting all coordinates strictly below that vertex. We construct the quotient
on chains of subsets, show that it is cosimplicial and factor the last-vertex map.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.2.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial PartialOrder Opposite SimplexCategory

open TauCeti.SimplexCategory

namespace SimplexCategory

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

/-- The first face is nonempty and contained in every face of the chain. -/
theorem Rel.refl (x : (sd.{u}.obj n).obj d) : Rel x x := by
  obtain ⟨i, hi⟩ := (x.obj 0).nonempty
  refine ⟨i, fun k ↦ ?_⟩
  have h : x.obj 0 ≤ x.obj k := leOfHom (x.map (homOfLE (Fin.zero_le k)))
  exact ⟨h hi, h hi, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of the coordinate collapse. -/
theorem Rel.symm (h : Rel x y) : Rel y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun k ↦ ⟨(hi k).2.1, (hi k).1, fun j hj ↦ ((hi k).2.2 j hj).symm⟩⟩

/-- In a composite of two collapses the larger common vertex witnesses the collapse. -/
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
  change j ∈ ((x.obj k).map g).finset ↔ j ∈ ((y.obj k).map g).finset
  erw [NonemptyFiniteChains.mem_map_iff, NonemptyFiniteChains.mem_map_iff]
  exact ⟨by
    rintro ⟨l, hl, rfl⟩
    exact ⟨l, (he l (lt_of_not_ge fun h ↦ hj.not_ge (g.monotone h))).mp hl, rfl⟩,
    by
    rintro ⟨l, hl, rfl⟩
    exact ⟨l, (he l (lt_of_not_ge fun h ↦ hj.not_ge (g.monotone h))).mpr hl, rfl⟩⟩

/-- The quotient relation in each bidegree. -/
def setoid (n : SimplexCategory) (d : SimplexCategoryᵒᵖ) : Setoid ((sd.{u}.obj n).obj d) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩

/-- The quotient of the nerve of nonempty subsets of a simplex by the coordinate
collapses on subcubes containing a given vertex. -/
def obj (n : SimplexCategory) : SSet.{u} where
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
def proj (n : SimplexCategory) : sd.{u}.obj n ⟶ obj n where
  app d := TypeCat.ofHom (Quotient.mk (setoid n d))
  naturality _ _ _ := rfl

instance (n : SimplexCategory) : Epi (proj.{u} n) := by
  have h (d : SimplexCategoryᵒᵖ) : Epi ((proj.{u} n).app d) :=
    (CategoryTheory.epi_iff_surjective _).2 (fun x ↦ Quotient.mk_surjective x)
  exact NatTrans.epi_of_epi_app _

/-- Identify exactly the chains in each fiber of the projection. -/
theorem proj_eq_iff (x y : (sd.{u}.obj n).obj d) :
    (proj n).app d x = (proj n).app d y ↔ Rel x y :=
  Quotient.eq

/-- A monotone map of indexing simplices acts on each chain by taking images. -/
def map (f : n ⟶ m) : obj.{u} n ⟶ obj m where
  app d := TypeCat.ofHom (Quotient.map ((sd.map f).app d) (fun _ _ h ↦ Rel.map h f))
  naturality d e g := by
    ext x
    induction x using Quotient.inductionOn with
    | _ s =>
      exact congrArg (Quotient.mk (setoid m e))
        (ConcreteCategory.congr_hom ((sd.map f).naturality g) s)

@[reassoc (attr := simp)]
lemma proj_map (f : n ⟶ m) : proj.{u} n ≫ map f = sd.map f ≫ proj m := rfl

end straighteningSimplex

/-- The cosimplicial simplicial set of coordinate collapses used in straightening. -/
def straighteningSimplex : SimplexCategory ⥤ SSet.{u} where
  obj := straighteningSimplex.obj
  map := straighteningSimplex.map
  map_id n := by
    rw [← cancel_epi (straighteningSimplex.proj n)]
    simp
  map_comp f g := by
    rw [← cancel_epi (straighteningSimplex.proj _)]
    simp

namespace straighteningSimplex

/-- The projections assemble into a cosimplicial map out of subdivision. -/
def projection : sd.{u} ⟶ straighteningSimplex where
  app n := proj n
  naturality _ _ _ := rfl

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
    proj n ≫ desc p h = p := rfl

private theorem max_le_of_rel {x y : (sd.{u}.obj n).obj d} (h : Rel x y)
    (k : Fin (d.unop.len + 1)) :
    lastVertexOrderHom n (x.obj k) ≤ lastVertexOrderHom n (y.obj k) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨_, hy, he⟩ := hi k
  erw [lastVertexOrderHom_apply, lastVertexOrderHom_apply]
  let : LinearOrder (toPartOrd.{u}.obj n) :=
    inferInstanceAs (LinearOrder (ULift.{u} (Fin (n.len + 1))))
  refine Finset.max'_le (x.obj k).finset (x.obj k).nonempty
    ((y.obj k).finset.max' (y.obj k).nonempty) fun j hj ↦ ?_
  rcases le_or_gt j i with hji | hij
  · exact hji.trans (Finset.le_max' (y.obj k).finset _ hy)
  · exact Finset.le_max' (y.obj k).finset _ ((he j hij).mp hj)

/-- Collapsing coordinates below a common vertex never changes any last vertex. -/
theorem Rel.lastVertex_eq {x y : (sd.{u}.obj n).obj d} (h : Rel x y) :
    (sdLastVertex.app n).app d x = (sdLastVertex.app n).app d y := by
  induction n using SimplexCategory.rec with | _ n
  induction d using Opposite.rec with | _ d
  induction d using SimplexCategory.rec with | _ d
  apply SSet.stdSimplex.ext
  intro i
  rw [sdLastVertex_app_apply, sdLastVertex_app_apply]
  exact congrArg ULift.down (le_antisymm (max_le_of_rel h i) (max_le_of_rel h.symm i))

/-- The largest-element comparison from the quotient to the ordinary simplex. -/
def lastVertex : straighteningSimplex.{u} ⟶ SSet.stdSimplex where
  app n := desc (sdLastVertex.app n) fun _ _ _ h ↦ h.lastVertex_eq
  naturality n m f := by
    erw [← cancel_epi (proj n)]
    change proj n ≫ map f ≫ _ = _
    erw [proj_map_assoc, proj_desc, ← Category.assoc, proj_desc, sdLastVertex.naturality]

/-- The subdivision comparison factors through the quotient. -/
@[reassoc (attr := simp)]
lemma projection_lastVertex : projection.{u} ≫ lastVertex = sdLastVertex := rfl

end straighteningSimplex

end

end SimplexCategory
