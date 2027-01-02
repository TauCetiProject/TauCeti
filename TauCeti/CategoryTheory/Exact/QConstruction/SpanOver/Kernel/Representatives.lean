/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.CategoryTheory.Exact.QConstruction.SpanOver.Kernel.Equivalence
public import TauCeti.CategoryTheory.Exact.QConstruction.SpanOver.Representatives
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.FilteredColimit

/-!
# Models of an object of the quotient by a Serre class

Let `L : A ⥤ D` be the quotient functor of an abelian category by a Serre class `P`, and `V` an
object of `D`. Every isomorphism `e : L N ≅ V` gives a functor from the category
`SpanOver (abelian A) P.isoModSerre N` of the isomorphisms modulo `P` with target `N` to the
isomorphic comma model of `V`, the category of the objects `X` of `Q(A)` with an isomorphism
`V ≅ L X` in `Q(D)`. We show that this functor induces a homotopy equivalence of classifying spaces.

The isomorphic comma model is the filtered colimit of the categories
`SpanOver (abelian A) P.isoModSerre N` over the representatives `N` of `V`, and the transition
functors induce homotopy equivalences, since they are compatible with the kernel functors to `Q(P)`
up to homotopy. This is the step of the proof of Quillen's localization theorem which reduces the
isomorphic comma model of `V` to the category `SpanOver (abelian A) P.isoModSerre N` of a single
representative.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.SpanOver.toIsoUnderHomotopyEquiv`: the homotopy equivalence.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Claim 5.1.7 and
  the end of the proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory
open ObjectProperty.SerreClassLocalization (inverseImage_isomorphisms isIso_map_iff)

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction.SpanOver

variable {A : Type (max u u' v v')} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D]
  [Abelian D] {L : A ⥤ D} [L.Additive] (hL : (abelian A).IsConflationExact (abelian D) L)
  (P : ObjectProperty A) [P.IsSerreClass] [L.IsLocalization P.isoModSerre] {N : A} {V : D}

/-- The homotopy equivalence exists: see `toIsoUnderHomotopyEquiv`. -/
private theorem exists_toIsoUnderHomotopyEquiv (e : L.obj N ≅ V) :
    ∃ h : ContinuousMap.HomotopyEquiv (classifyingSpace (SpanOver (abelian A) P.isoModSerre N))
        (classifyingSpace ((MorphismProperty.isomorphisms _).structuredArrowObj
          (QConstruction.map hL) (X := QConstruction.mk (abelian D) V)).FullSubcategory),
      h.toFun = (toIsoUnder hL (inverseImage_isomorphisms L P).ge e).classifyingSpaceMap.hom := by
  have := Functor.Representatives.isFiltered L V P.isoModSerre
  obtain ⟨hc⟩ := nonempty_isColimit_representativesCocone.{v, v', u, u'} hL
    (inverseImage_isomorphisms L P).symm V
  -- The classifying spaces of a filtered colimit are treated for index categories that are small in
  -- the universe of `A`.
  let J := AsSmall.{max u u' v v'} (L.Representatives V)
  have : (AsSmall.down : J ⥤ L.Representatives V).IsEquivalence :=
    (AsSmall.equiv (C := L.Representatives V)).isEquivalence_inverse
  have hc' :=
    (Functor.Final.isColimitWhiskerEquiv (AsSmall.down : J ⥤ L.Representatives V) _).symm hc
  rw [← Functor.Representatives.iso_mk N e]
  -- By definition, the diagram at `mk N e` is `SpanOver (abelian A) P.isoModSerre N`, its
  -- transition functors are those of `SpanOver.map`, and the component of the cocone is
  -- `toIsoUnder`.
  exact exists_homotopyEquiv_classifyingSpaceMap_ι_app hc' (j := ⟨.mk N e⟩) fun k f ↦
    ⟨mapHomotopyEquiv.{v, max u u' v v'} P f.down.hom.left
      ((isIso_map_iff L P _).1 (Functor.Representatives.isIso_map_hom_left f.down)),
      mapHomotopyEquiv_toFun P _ _⟩

/-- **The model of one representative suffices.** Let `L : A ⥤ D` be the quotient functor of an
abelian category by a Serre class `P`, and `e : L N ≅ V` an isomorphism. The functor from the
category of the isomorphisms modulo `P` with target `N` to the category of the objects `X` of `Q(A)`
with an isomorphism `V ≅ L X` in `Q(D)` induces a homotopy equivalence of classifying spaces. -/
noncomputable def toIsoUnderHomotopyEquiv (e : L.obj N ≅ V) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (SpanOver (abelian A) P.isoModSerre N))
      (classifyingSpace ((MorphismProperty.isomorphisms _).structuredArrowObj
        (QConstruction.map hL) (X := QConstruction.mk (abelian D) V)).FullSubcategory) :=
  (exists_toIsoUnderHomotopyEquiv.{v, v', u, u'} hL P e).choose

/-- The homotopy equivalence `toIsoUnderHomotopyEquiv` is the map induced by `toIsoUnder`. -/
@[simp]
theorem toIsoUnderHomotopyEquiv_toFun (e : L.obj N ≅ V) :
    (toIsoUnderHomotopyEquiv.{v, v', u, u'} hL P e).toFun =
      (toIsoUnder hL (inverseImage_isomorphisms L P).ge e).classifyingSpaceMap.hom :=
  (exists_toIsoUnderHomotopyEquiv.{v, v', u, u'} hL P e).choose_spec

end TauCeti.ExactStructure.QConstruction.SpanOver
