/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ReducedSuspension
public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.WedgeSum
public import TauCeti.Topology.Category.BasedTopologicalSpace.CWComplex

/-!
# The pointed homotopy category of pointed CW complexes

A based space is a **pointed CW complex** (`TauCeti.BasedTopologicalSpace.isPointedCW`) when it is
Hausdorff and carries a classical CW structure on the whole space in which its basepoint is a
`0`-cell. Only the existence of such a structure is recorded: morphisms are all based maps, so
the choice of cells plays no role in the homotopy category.

The full subcategory of the pointed homotopy category on these spaces is
`TauCeti.PointedCWHomotopyCat`. It is the domain of reduced cohomology theories, and it is closed
under the operations their axioms use:

* reduced suspension, giving the endofunctor `TauCeti.PointedCWHomotopyCat.reducedSuspension`;
* wedge sums of arbitrary families (`TauCeti.PointedCWHomotopyCat.wedge`), which are the
  coproducts of `TauCeti.PointedCWHomotopyCat` (`TauCeti.PointedCWHomotopyCat.wedgeIsColimit`);
* for a Hausdorff CW complex `X` based at a `0`-cell and a subcomplex `A` containing the
  basepoint, the subcomplex `A` and the quotient `X/A`, with the maps `A → X → X/A` of the
  cofiber sequence of the pair (`TauCeti.PointedCWHomotopyCat.ofSubcomplexι`,
  `TauCeti.PointedCWHomotopyCat.pairQuotientπ`), whose composite is the class of the
  basepoint-constant map (`TauCeti.PointedCWHomotopyCat.ofSubcomplexι_comp_pairQuotientπ`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (operations on
  CW complexes) and Section 4.E, p. 448 (reduced cohomology theories on pointed CW complexes).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace PointedHomotopyCat

/-- The objects of the pointed homotopy category that are pointed CW complexes. -/
@[expose] def isPointedCW : ObjectProperty PointedHomotopyCat.{u} := fun X ↦
  BasedTopologicalSpace.isPointedCW X.as

end PointedHomotopyCat

/-- The **pointed homotopy category of pointed CW complexes**: the full subcategory of the pointed
homotopy category on the Hausdorff CW complexes based at a `0`-cell. -/
abbrev PointedCWHomotopyCat : Type (u + 1) :=
  PointedHomotopyCat.isPointedCW.{u}.FullSubcategory

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

/-- A pointed CW complex, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev of (X : BasedTopologicalSpace.{u}) (hX : isPointedCW X) : PointedCWHomotopyCat.{u} :=
  ⟨PointedHomotopyCat.quotient.obj X, hX⟩

/-- The pointed homotopy class of a based map between pointed CW complexes. -/
abbrev homMk {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X} {hY : isPointedCW Y}
    (f : X ⟶ Y) : of X hX ⟶ of Y hY :=
  ObjectProperty.homMk (PointedHomotopyCat.quotient.map f)

/-- The class of the identity is the identity. The identity of `X` is written
`BasedTopologicalSpace.Hom.id X`, the simp normal form of `𝟙 X`. -/
@[simp]
lemma homMk_id {X : BasedTopologicalSpace.{u}} (hX : isPointedCW X) :
    homMk (hX := hX) (hY := hX) (BasedTopologicalSpace.Hom.id X) = 𝟙 (of X hX) :=
  ObjectProperty.hom_ext _ (PointedHomotopyCat.quotient.map_id X)

/-- The class of a composite is the composite of the classes. The composite `f ≫ g` is written
`BasedTopologicalSpace.Hom.comp g f`, its simp normal form. -/
@[simp]
lemma homMk_comp {X Y Z : BasedTopologicalSpace.{u}} {hX : isPointedCW X} {hY : isPointedCW Y}
    {hZ : isPointedCW Z} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homMk (hX := hX) (hY := hZ) (BasedTopologicalSpace.Hom.comp g f) =
      homMk (hY := hY) f ≫ homMk g :=
  ObjectProperty.hom_ext _ (PointedHomotopyCat.quotient.map_comp f g)

/-- Two based maps between pointed CW complexes have the same class exactly when they are
homotopic relative to the basepoint. -/
lemma homMk_eq_homMk_iff {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f g : X ⟶ Y) :
    homMk (hX := hX) (hY := hY) f = homMk g ↔
      f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint} :=
  ObjectProperty.hom_ext_iff.trans (PointedHomotopyCat.quotient_map_eq_iff f g)

/-- Every morphism of `TauCeti.PointedCWHomotopyCat` is the class of a based map. -/
lemma homMk_surjective {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f : of X hX ⟶ of Y hY) : ∃ g : X ⟶ Y, homMk g = f :=
  let ⟨g, hg⟩ := PointedHomotopyCat.quotient.map_surjective f.hom
  ⟨g, ObjectProperty.hom_ext _ hg⟩

/-! ### Reduced suspension -/

/-- The **reduced suspension** endofunctor of `TauCeti.PointedCWHomotopyCat`, restricting the
reduced suspension of the pointed homotopy category. -/
@[expose] def reducedSuspension : PointedCWHomotopyCat.{u} ⥤ PointedCWHomotopyCat.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ PointedHomotopyCat.reducedSuspension)
    fun X ↦ isPointedCW_reducedSuspension X.property

@[simp]
lemma reducedSuspension_obj_of (X : BasedTopologicalSpace.{u}) (hX : isPointedCW X) :
    reducedSuspension.obj (of X hX) =
      of (BasedTopologicalSpace.reducedSuspension.obj X) (isPointedCW_reducedSuspension hX) :=
  (rfl)

@[simp]
lemma reducedSuspension_map_homMk {X Y : BasedTopologicalSpace.{u}} {hX : isPointedCW X}
    {hY : isPointedCW Y} (f : X ⟶ Y) :
    reducedSuspension.map (homMk (hX := hX) (hY := hY) f) =
      homMk (BasedTopologicalSpace.reducedSuspension.map f) :=
  (rfl)

/-! ### Wedge sums -/

section Wedge

variable {ι : Type u} (X : ι → PointedCWHomotopyCat.{u})

/-- The **wedge sum** of a family of pointed CW complexes. -/
abbrev wedge : PointedCWHomotopyCat.{u} :=
  of (wedgeSum fun i ↦ (X i).obj.as) (isPointedCW_wedgeSum fun i ↦ (X i).property)

/-- The inclusion of a summand into the wedge sum. -/
abbrev wedgeι (i : ι) : X i ⟶ wedge X :=
  ObjectProperty.homMk (PointedHomotopyCat.quotient.map (wedgeSumι (fun i ↦ (X i).obj.as) i))

/-- **The wedge sum is the coproduct** in `TauCeti.PointedCWHomotopyCat`, with the classes of the
inclusions of the summands as coprojections. -/
def wedgeIsColimit : IsColimit (Cofan.mk (wedge X) (wedgeι X)) :=
  isColimitOfReflects (ObjectProperty.ι _)
    ((isColimitMapCoconeCofanMkEquiv _ _ _).symm
      (PointedHomotopyCat.wedgeSumCofanIsColimit fun i ↦ (X i).obj.as))

instance : HasCoproducts.{u} PointedCWHomotopyCat.{u} :=
  hasCoproducts_of_colimit_cofans _ fun X ↦ wedgeIsColimit X

end Wedge

/-! ### The cofiber sequence of a CW pair -/

section Pair

variable (X : BasedTopologicalSpace.{u}) [T2Space X.carrier] [CWComplex (univ : Set X.carrier)]
  [hX : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
  (A : CWComplex.Subcomplex (univ : Set X.carrier)) (hA : X.basepoint ∈ A)

/-- A Hausdorff CW complex based at a `0`-cell, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev ofCWComplex : PointedCWHomotopyCat.{u} :=
  of X (isPointedCW_of_cwComplex X hX.out)

/-- A subcomplex containing the basepoint, as an object of `TauCeti.PointedCWHomotopyCat`. -/
abbrev ofSubcomplex : PointedCWHomotopyCat.{u} :=
  of (ofSubset X A hA) (isPointedCW_ofSubset X hX.out A hA)

/-- The inclusion `A ⟶ X` of a subcomplex containing the basepoint. -/
abbrev ofSubcomplexι : ofSubcomplex X A hA ⟶ ofCWComplex X :=
  homMk (ofSubsetι X hA)

/-- The quotient `X/A` of a CW complex by a subcomplex, as an object of
`TauCeti.PointedCWHomotopyCat`. -/
abbrev pairQuotient : PointedCWHomotopyCat.{u} :=
  of (BasedTopologicalSpace.pairQuotient X A) (isPointedCW_pairQuotient X A)

/-- The collapse map `X ⟶ X/A` of a CW pair whose subcomplex contains the basepoint. -/
abbrev pairQuotientπ : ofCWComplex X ⟶ pairQuotient X A :=
  homMk (BasedTopologicalSpace.pairQuotientπ X hA)

/-- The composite `A ⟶ X ⟶ X/A` of the cofiber sequence of a CW pair is the class of the
basepoint-constant map. -/
@[reassoc]
lemma ofSubcomplexι_comp_pairQuotientπ :
    ofSubcomplexι X A hA ≫ pairQuotientπ X A hA =
      homMk ⟨ContinuousMap.const _ (BasedTopologicalSpace.pairQuotient X A).basepoint, rfl⟩ := by
  rw [← homMk_comp, ← comp_eq_hom_comp, ofSubsetι_comp_pairQuotientπ]

end Pair

end PointedCWHomotopyCat

end TauCeti
