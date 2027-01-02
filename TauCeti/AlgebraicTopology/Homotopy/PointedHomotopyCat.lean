/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Quotient
public import TauCeti.AlgebraicTopology.FundamentalGroup.Homeomorph.Basic
public import TauCeti.Topology.Category.BasedTopologicalSpace
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
public import TauCeti.Topology.Homotopy.Homotopic.Rel

/-!
# The pointed homotopy category

The pointed homotopy category `TauCeti.PointedHomotopyCat` has the based topological spaces as
objects, and as morphisms the pointed homotopy classes of base-point-preserving continuous maps:
two based maps are identified when they are homotopic relative to the base point of the source.
It is the quotient of the category `TauCeti.BasedTopologicalSpace` by the congruence
`TauCeti.BasedTopologicalSpace.homotopicRel`, built with Mathlib's `CategoryTheory.Quotient`, so a
functor into based spaces that is defined strictly descends to the pointed homotopy category by
composing with `TauCeti.PointedHomotopyCat.quotient`.

Pointed-homotopic maps induce the same homomorphism of fundamental groups, so the fundamental
group at the base point is a functor `TauCeti.PointedHomotopyCat.fundamentalGroupFunctor` on the
pointed homotopy category. It factors the fundamental-group functor
`TauCeti.BasedTopologicalSpace.fundamentalGroupFunctor` of based spaces through the quotient.

## Main definitions

* `TauCeti.BasedTopologicalSpace.homotopicRel`: pointed homotopy, as a congruence on based maps.
* `TauCeti.PointedHomotopyCat`: the pointed homotopy category.
* `TauCeti.PointedHomotopyCat.quotient`: the quotient functor from based spaces.
* `TauCeti.PointedHomotopyCat.mkHom`: the class of a based map between the spaces underlying two
  objects, with the rules for its composites.
* `TauCeti.BasedTopologicalSpace.fundamentalGroupFunctor`: the fundamental group at the base
  point, as a functor on based spaces.
* `TauCeti.PointedHomotopyCat.fundamentalGroupFunctor`: the induced functor on the pointed
  homotopy category.

## Main results

* `TauCeti.PointedHomotopyCat.quotient_map_eq_iff` and
  `TauCeti.PointedHomotopyCat.quotient_map_comp_eq_id_iff`: two based maps have the same class
  exactly when they are homotopic relative to the base point, and compose to the identity exactly
  when their composite is homotopic to the identity relative to the base point.
* `TauCeti.PointedHomotopyCat.quotient_comp_fundamentalGroupFunctor`: the fundamental group of
  based spaces factors through the pointed homotopy category.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 and Section 1.1.
-/

public section

noncomputable section

universe u

open CategoryTheory

namespace TauCeti

namespace BasedTopologicalSpace

/-- **Pointed homotopy** of based maps: two morphisms `f g : X ⟶ Y` of based spaces are related
when their underlying continuous maps are homotopic relative to the base point of `X`. -/
def homotopicRel : HomRel BasedTopologicalSpace.{u} := fun X _ f g ↦
  f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint}

theorem homotopicRel_iff {X Y : BasedTopologicalSpace.{u}} {f g : X ⟶ Y} :
    homotopicRel f g ↔ f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint} :=
  Iff.rfl

instance : Congruence homotopicRel.{u} where
  equivalence := ⟨fun f ↦ .refl f.toContinuousMap, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  comp_left f g g' h := by
    simp only [homotopicRel_iff, comp_eq_hom_comp, Hom.toContinuousMap_comp]
    -- Precomposing with `f` gives a homotopy relative to `f ⁻¹' {basepoint}`, which contains the
    -- base point of the source.
    exact (h.precomp f.toContinuousMap).mono (by simp)
  comp_right g h := by
    simp only [homotopicRel_iff, comp_eq_hom_comp, Hom.toContinuousMap_comp]
    exact h.comp_continuousMap g.toContinuousMap

/-- **The fundamental group at the base point**, as a functor from based spaces to groups. A based
map induces `FundamentalGroup.mapOfEq` along its base-point equation. -/
@[expose] def fundamentalGroupFunctor : BasedTopologicalSpace.{u} ⥤ GrpCat.{u} where
  obj X := GrpCat.of (FundamentalGroup X.carrier X.basepoint)
  map f := GrpCat.ofHom (FundamentalGroup.mapOfEq f.toContinuousMap f.map_basepoint)
  map_id X := by
    refine GrpCat.hom_ext (MonoidHom.ext fun a ↦ ?_)
    rw [GrpCat.hom_ofHom, GrpCat.hom_id, MonoidHom.id_apply]
    exact (FundamentalGroup.mapOfEq_congr (Hom.toContinuousMap_id X) _ rfl a).trans
      (FundamentalGroup.mapOfEq_id rfl a)
  map_comp f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun a ↦ ?_)
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_ofHom]
    exact (FundamentalGroup.mapOfEq_congr (Hom.toContinuousMap_comp g f) _ _ a).trans
      (FundamentalGroup.mapOfEq_comp _ _ _ _ a).symm

@[simp]
theorem fundamentalGroupFunctor_obj (X : BasedTopologicalSpace.{u}) :
    fundamentalGroupFunctor.obj X = GrpCat.of (FundamentalGroup X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem fundamentalGroupFunctor_map_hom {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    (fundamentalGroupFunctor.map f).hom =
      FundamentalGroup.mapOfEq f.toContinuousMap f.map_basepoint :=
  (rfl)

/-- Based maps inducing the same morphism of fundamental groups induce the same homomorphism
`FundamentalGroup.mapOfEq`. -/
theorem mapOfEq_eq_of_fundamentalGroupFunctor_map_eq {X Y : BasedTopologicalSpace.{u}}
    {f g : X ⟶ Y} (h : fundamentalGroupFunctor.map f = fundamentalGroupFunctor.map g) :
    FundamentalGroup.mapOfEq f.toContinuousMap f.map_basepoint =
      FundamentalGroup.mapOfEq g.toContinuousMap g.map_basepoint :=
  congrArg GrpCat.Hom.hom h

/-- Pointed-homotopic based maps induce the same homomorphism of fundamental groups. -/
theorem fundamentalGroupFunctor_map_eq_of_homotopicRel {X Y : BasedTopologicalSpace.{u}}
    {f g : X ⟶ Y} (h : homotopicRel f g) :
    fundamentalGroupFunctor.map f = fundamentalGroupFunctor.map g :=
  GrpCat.hom_ext (FundamentalGroup.mapOfEq_eq_of_homotopicRel _ _ rfl h)

end BasedTopologicalSpace

/-- **The pointed homotopy category.** Its objects are the based topological spaces, and its
morphisms are the classes of based maps up to homotopy relative to the base point. -/
@[expose] def PointedHomotopyCat : Type (u + 1) :=
  CategoryTheory.Quotient BasedTopologicalSpace.homotopicRel.{u}

namespace PointedHomotopyCat

instance : Category PointedHomotopyCat.{u} :=
  inferInstanceAs (Category (CategoryTheory.Quotient BasedTopologicalSpace.homotopicRel.{u}))

/-- The functor sending a based space to itself and a based map to its pointed homotopy class. -/
@[expose] def quotient : BasedTopologicalSpace.{u} ⥤ PointedHomotopyCat.{u} :=
  CategoryTheory.Quotient.functor _

instance : quotient.{u}.Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Full

instance : quotient.{u}.EssSurj :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).EssSurj

/-- **Two based maps have the same pointed homotopy class exactly when they are homotopic
relative to the base point.** -/
theorem quotient_map_eq_iff {X Y : BasedTopologicalSpace.{u}} (f g : X ⟶ Y) :
    quotient.map f = quotient.map g ↔
      f.toContinuousMap.HomotopicRel g.toContinuousMap {X.basepoint} :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

/-- The classes of two based maps compose to the identity in `PointedHomotopyCat` exactly when their
composite is homotopic to the identity relative to the base point. -/
theorem quotient_map_comp_eq_id_iff {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) (g : Y ⟶ X) :
    quotient.map f ≫ quotient.map g = 𝟙 (quotient.obj X) ↔
      (g.toContinuousMap.comp f.toContinuousMap).HomotopicRel (.id X.carrier) {X.basepoint} := by
  rw [← quotient.map_comp, ← quotient.map_id, quotient_map_eq_iff,
    BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.Hom.toContinuousMap_comp,
    BasedTopologicalSpace.id_eq_hom_id, BasedTopologicalSpace.Hom.toContinuousMap_id]

section MkHom

variable {K L M : PointedHomotopyCat.{u}}

/-- The pointed homotopy class of a based map between the spaces underlying two objects of the
pointed homotopy category. An object `K` is `quotient.obj K.as` only by eta for structures, so
equations between classes of maps cannot be rewritten when they are stated with `quotient.map`; this
definition and its lemmas contain all uses of that identification. -/
def mkHom (f : K.as ⟶ L.as) : K ⟶ L :=
  quotient.map f

/-- The class `mkHom f` is the image of `f` under the quotient functor. -/
theorem mkHom_def (f : K.as ⟶ L.as) : mkHom f = (quotient.map f : K ⟶ L) :=
  (rfl)

/-- Every morphism of the pointed homotopy category is the class of a based map. -/
theorem exists_mkHom_eq (φ : K ⟶ L) : ∃ f, mkHom f = φ :=
  quotient.map_surjective (X := K.as) (Y := L.as) φ

/-- Two based maps have the same class exactly when they are pointed homotopic. -/
theorem mkHom_eq_mkHom_iff {f g : K.as ⟶ L.as} :
    mkHom f = mkHom g ↔
      f.toContinuousMap.HomotopicRel g.toContinuousMap {K.as.basepoint} :=
  quotient_map_eq_iff f g

/-- The class of the identity is the identity. -/
@[simp]
theorem mkHom_id : mkHom (BasedTopologicalSpace.Hom.id K.as) = 𝟙 K :=
  quotient.map_id K.as

/-- The class of a composite is the composite of the classes. -/
theorem mkHom_comp (f : K.as ⟶ L.as) (g : L.as ⟶ M.as) :
    mkHom (K := K) (L := M) (f ≫ g) = mkHom f ≫ mkHom g :=
  quotient.map_comp f g

/-- The classes of `f` and `g` compose to the class of `h` exactly when `g ∘ f` is pointed homotopic
to `h`. -/
theorem mkHom_comp_mkHom_eq_iff {f : K.as ⟶ L.as} {g : L.as ⟶ M.as} {h : K.as ⟶ M.as} :
    mkHom f ≫ mkHom g = mkHom h ↔ (g.toContinuousMap.comp f.toContinuousMap).HomotopicRel
      h.toContinuousMap {K.as.basepoint} := by
  rw [← mkHom_comp, mkHom_eq_mkHom_iff, BasedTopologicalSpace.comp_eq_hom_comp,
    BasedTopologicalSpace.Hom.toContinuousMap_comp]

end MkHom

/-- **The fundamental group on the pointed homotopy category**, induced by the fundamental group of
based spaces: pointed-homotopic maps induce the same homomorphism. -/
@[expose] def fundamentalGroupFunctor : PointedHomotopyCat.{u} ⥤ GrpCat.{u} :=
  CategoryTheory.Quotient.lift _ BasedTopologicalSpace.fundamentalGroupFunctor
    fun _ _ _ _ h ↦ BasedTopologicalSpace.fundamentalGroupFunctor_map_eq_of_homotopicRel h

/-- The fundamental group of based spaces factors through the pointed homotopy category. -/
theorem quotient_comp_fundamentalGroupFunctor :
    quotient.{u} ⋙ fundamentalGroupFunctor = BasedTopologicalSpace.fundamentalGroupFunctor :=
  CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem fundamentalGroupFunctor_obj_quotient_obj (X : BasedTopologicalSpace.{u}) :
    fundamentalGroupFunctor.obj (quotient.obj X) =
      GrpCat.of (FundamentalGroup X.carrier X.basepoint) :=
  (rfl)

@[simp]
theorem fundamentalGroupFunctor_map_quotient_map {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    fundamentalGroupFunctor.map (quotient.map f) =
      BasedTopologicalSpace.fundamentalGroupFunctor.map f :=
  (rfl)

end PointedHomotopyCat

end TauCeti
