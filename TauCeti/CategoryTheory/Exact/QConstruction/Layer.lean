/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.Layer
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
public import TauCeti.CategoryTheory.Exact.QConstruction.Subquotient
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite

/-!
# Layers and the Q-construction of an abelian category

Let `F : B ⥤ A` be a fully faithful exact functor of abelian categories whose essential image is
closed under subobjects. For an object `M` of `A`, consider the category of the objects `Y` of
`Q(B)` with a Q-morphism `F Y ⟶ M`. The Q-morphisms into `M` are the presentations of subquotients
of `M`, and one factors through another exactly when its two subobjects lie between those of the
other one. So this category is equivalent to the partially ordered set of layers of `M` whose
quotient lies in the essential image of `F`. This is the category to which Quillen applies his
Theorem A in the proof of the dévissage theorem.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.costructuredArrowMapPresentation`: the presentation of
  `F Y` as a subquotient of `M` given by a Q-morphism `F Y ⟶ M`.
* `TauCeti.ExactStructure.QConstruction.costructuredArrowMapToLayer`: the functor from the
  Q-morphisms `F Y ⟶ M` to the layers of `M`.

## Main results

* `costructuredArrowMapToLayer` is an equivalence of categories, as an instance.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 4.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Devissage Theorem 4.1.
-/

public section

open CategoryTheory Limits ObjectProperty

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : B ⥤ A} [F.Additive] (hF : (abelian B).IsConflationExact (abelian A) F)

/-- The presentation of `F Y` as a subquotient of `M` given by a Q-morphism `F Y ⟶ M`.

The source of `Y.hom` is `(map hF).obj Y.left`, which is `mk (abelian A) (F.obj Y.left.obj)` only by
unfolding definitions. So the lemmas on `subquotientPresentationEquiv` cannot rewrite expressions in
`Y.hom`, and this definition and its lemmas, with `exists_comp_hom_eq_iff`, confine the
unfolding to one place. -/
noncomputable def costructuredArrowMapPresentation {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    SubquotientPresentation M (F.obj Y.left.obj) :=
  (subquotientPresentationEquiv M (F.obj Y.left.obj)).symm Y.hom

/-- The Q-morphism of the presentation attached to a Q-morphism `F Y ⟶ M` is that Q-morphism. -/
@[simp]
theorem ofSubquotientPresentation_costructuredArrowMapPresentation {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ofSubquotientPresentation (costructuredArrowMapPresentation hF Y) = Y.hom :=
  ofSubquotientPresentation_subquotientPresentationEquiv_symm Y.hom

/-- The presentation attached to a Q-morphism `f : F Z ⟶ M`, as a value of
`subquotientPresentationEquiv`. -/
@[simp]
theorem costructuredArrowMapPresentation_mk {M : A} {Z : B}
    (f : mk (abelian A) (F.obj Z) ⟶ mk (abelian A) M) :
    costructuredArrowMapPresentation hF (.mk (Y := mk (abelian B) Z) f) =
      (subquotientPresentationEquiv M (F.obj Z)).symm f :=
  (rfl)

/-- There is a morphism `F Y ⟶ F Y'` in `Q(A)` over `M` exactly when the subobjects of `M`
presenting `F Y` lie between those presenting `F Y'`. -/
private theorem exists_comp_hom_eq_iff {M : A}
    {Y Y' : CostructuredArrow (map hF) (mk (abelian A) M)} :
    (∃ h : (map hF).obj Y.left ⟶ (map hF).obj Y'.left, h ≫ Y'.hom = Y.hom) ↔
      (costructuredArrowMapPresentation hF Y').B ≤ (costructuredArrowMapPresentation hF Y).B ∧
        (costructuredArrowMapPresentation hF Y).Z ≤ (costructuredArrowMapPresentation hF Y').Z := by
  rw [← exists_comp_ofSubquotientPresentation_eq_iff,
    ofSubquotientPresentation_costructuredArrowMapPresentation,
    ofSubquotientPresentation_costructuredArrowMapPresentation]
  -- The two sides differ in the form of the objects `F Y` and `F Y'` of `Q(A)`: see the docstring
  -- of `costructuredArrowMapPresentation`.
  exact Iff.rfl

/-- The functor which sends a Q-morphism `F Y ⟶ M`, represented by a span `F Y ↞ Z ↣ M`, to the
layer `(B, Z)` of `M`, where `B` is the kernel of `Z ↠ F Y`. -/
noncomputable def costructuredArrowMapToLayer (M : A) :
    CostructuredArrow (map hF) (mk (abelian A) M) ⥤ F.essImage.Layer M where
  obj Y :=
    let S := costructuredArrowMapPresentation hF Y
    ⟨⟨(S.B, S.Z), S.le⟩, (prop_cokernel_ofLE_iff S S.le rfl rfl).2 (F.obj_mem_essImage _)⟩
  map g := homOfLE (Layer.le_iff.2 ((exists_comp_hom_eq_iff hF).1
    ⟨(map hF).map g.left, CostructuredArrow.w g⟩))

/-- The smaller subobject of the layer of a Q-morphism `F Y ⟶ M`. -/
@[simp]
theorem costructuredArrowMapToLayer_obj_fst {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ((costructuredArrowMapToLayer hF M).obj Y).val.fst =
      (costructuredArrowMapPresentation hF Y).B :=
  (rfl)

/-- The larger subobject of the layer of a Q-morphism `F Y ⟶ M`. -/
@[simp]
theorem costructuredArrowMapToLayer_obj_snd {M : A}
    (Y : CostructuredArrow (map hF) (mk (abelian A) M)) :
    ((costructuredArrowMapToLayer hF M).obj Y).val.snd =
      (costructuredArrowMapPresentation hF Y).Z :=
  (rfl)

/-- If `F` is fully faithful with essential image closed under subobjects, then the category of
Q-morphisms `F Y ⟶ M` is equivalent to the partially ordered set of layers of `M` whose quotient
lies in the essential image of `F`. -/
instance [F.Full] [F.Faithful] [F.essImage.IsClosedUnderSubobjects] (M : A) :
    (costructuredArrowMapToLayer hF M).IsEquivalence where
  -- Q-morphisms are monomorphisms, so there is at most one morphism over `M`.
  faithful := ⟨fun {_ _} g g' _ ↦ CostructuredArrow.hom_ext _ _ ((map hF).map_injective
    ((cancel_mono _).1 ((CostructuredArrow.w g).trans (CostructuredArrow.w g').symm)))⟩
  full := ⟨fun {Y Y'} l ↦ by
    have hl := Layer.le_iff.1 (leOfHom l)
    simp only [costructuredArrowMapToLayer_obj_fst, costructuredArrowMapToLayer_obj_snd] at hl
    obtain ⟨h, hh⟩ := (exists_comp_hom_eq_iff hF).2 hl
    exact ⟨CostructuredArrow.homMk ((map hF).preimage h) (by rwa [Functor.map_preimage]),
      Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun I ↦ by
    obtain ⟨Z, ⟨e⟩⟩ := I.property
    let S := (SubquotientPresentation.quotient _ _ I.val.fst_le_snd).mapIso e.symm
    let Y : CostructuredArrow (map hF) (mk (abelian A) M) :=
      .mk (Y := mk (abelian B) Z) (ofSubquotientPresentation S)
    have hS : costructuredArrowMapPresentation hF Y = S :=
      (costructuredArrowMapPresentation_mk hF _).trans
        (subquotientPresentationEquiv_symm_ofSubquotientPresentation S)
    refine ⟨Y, ⟨eqToIso (Layer.ext ?_ ?_)⟩⟩
    · rw [costructuredArrowMapToLayer_obj_fst, hS, SubquotientPresentation.mapIso_B,
        SubquotientPresentation.quotient_B]
    · rw [costructuredArrowMapToLayer_obj_snd, hS, SubquotientPresentation.mapIso_Z,
        SubquotientPresentation.quotient_Z]⟩

end TauCeti.ExactStructure.QConstruction
