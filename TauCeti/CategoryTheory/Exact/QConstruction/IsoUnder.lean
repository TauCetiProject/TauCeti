/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Exact.QConstruction.Subquotient
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Contractible
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA
import TauCeti.CategoryTheory.Exact.QConstruction.Opposite
import TauCeti.CategoryTheory.Localization.Subobject

/-!
# Isomorphisms in the comma categories of a Q-construction

Let `F : A ⥤ D` be an exact functor of abelian categories and `V` an object of `Q(D)`. The comma
category `StructuredArrow V (map hF)` consists of the objects `X` of `A` with a Q-morphism
`u : V ⟶ F X`. We study its full subcategory `IsoUnder hF V` of the pairs `(X, u)` for which `u` is
an isomorphism.

Suppose that every subobject of `F M` is the image of a subobject of `M`, for every object `M` of
`A`. This holds if `F` is the quotient functor of `A` by a Serre class `P`. Then the inclusion of
`IsoUnder hF V` in the comma category induces a homotopy equivalence of classifying spaces. If `V`
is zero and `P` is the class of the objects that `F` sends to zero, then `IsoUnder hF V` is
equivalent to `Q(P)`. So for the quotient functor `F : A ⥤ A / P` the comma category under zero has
the homotopy type of `BQ(P)`. In the proof of the localization theorem for the K-theory of `P`, `A`
and `A / P`, Quillen's Theorem B identifies this comma category with the homotopy fibre of
`BQ(A) → BQ(A / P)`.

The assumption on subobjects cannot be omitted. Let `F` be the restriction of scalars from complex
to real finite-dimensional vector spaces, and `V = 0`. An object of the comma category is a complex
vector space `M` with a real subspace `K`, and whether `K` is a complex subspace does not change
along the morphisms. Since `ℝ ⊆ ℂ` is not one, the comma category is not connected, but
`IsoUnder hF 0` is contractible.

## Outline of the proof

By Quillen's Theorem A it is enough to contract, for every `(M, u)` in the comma category, the
category of the objects of `IsoUnder hF V` over `(M, u)`. Such an object is a Q-morphism `X ⟶ M`
whose image under `F` differs from `u` by an isomorphism `V ≅ F X`. Equivalently, it is a pair of
subobjects `B ≤ Z` of `M` whose images under `F` are the two subobjects of `F M` given by `u`.
Morphisms correspond to inclusions of these intervals. The pairs exist by assumption, and two of
them, `(B, Z)` and `(B', Z')`, are both contained in `(B ⊓ B', Z ⊔ Z')`. So the category is
filtered, and its classifying space is contractible.

## Main definitions

* `TauCeti.ExactStructure.QConstruction.IsoUnder`: the category of objects `X` of `A` with an
  isomorphism `V ≅ F X` in `Q(D)`, and all Q-morphisms under `V`.
* `TauCeti.ExactStructure.QConstruction.IsoUnder.mk` and
  `TauCeti.ExactStructure.QConstruction.IsoUnder.ι`: the object given by an isomorphism, and the
  inclusion in the comma category.
* `TauCeti.ExactStructure.QConstruction.isoUnderHomotopyEquiv`: the inclusion in the comma category
  is a homotopy equivalence, if subobjects lift along `F`.
* `TauCeti.ExactStructure.QConstruction.isoUnderHomotopyEquivOfIsLocalization`: the case of the
  quotient functor of a Serre class.
* `TauCeti.ExactStructure.QConstruction.toIsoUnder`: the functor from `Q(P)` to `IsoUnder hF V`, for
  `V` zero and `P` the class of the objects that `F` sends to zero.
* `TauCeti.ExactStructure.QConstruction.structuredArrowZeroHomotopyEquiv`: the homotopy equivalence
  from `BQ(P)` to the classifying space of the comma category under zero, if subobjects lift along
  `F`.
* `TauCeti.ExactStructure.QConstruction.structuredArrowZeroHomotopyEquivOfIsLocalization`: the case
  of the quotient functor of a Serre class.

## Main results

* `TauCeti.ExactStructure.QConstruction.isFiltered_costructuredArrow_ι_isoUnder`: the category of
  objects of `IsoUnder hF V` over a given object of the comma category is filtered.
* `toIsoUnder` is an equivalence of categories, as an instance.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Section 5, Claims 5.1.2 and 5.1.3 in the proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory

universe v v' u u'

namespace TauCeti.ExactStructure.QConstruction

section IsoUnder

variable {A : Type u} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : A ⥤ D} [F.Additive] (hF : (abelian A).IsConflationExact (abelian D) F)
  (V : (abelian D).QConstruction)

/-- The full subcategory of the comma category `StructuredArrow V (map hF)` on the objects `X` of
`Q(A)` with a Q-morphism `V ⟶ F X` which is an isomorphism. By `isIso_iff_exists_iso`, this is an
isomorphism of `D`. -/
abbrev IsoUnder : Type _ :=
  ((MorphismProperty.isomorphisms _).structuredArrowObj (map hF) (X := V)).FullSubcategory

variable {V}

namespace IsoUnder

/-- The object of `IsoUnder hF V` given by an isomorphism `V ≅ F X` in `Q(D)`. -/
noncomputable def mk (X : (abelian A).QConstruction) (e : V ≅ (map hF).obj X) : IsoUnder hF V :=
  ⟨StructuredArrow.mk e.hom, (MorphismProperty.structuredArrowObj_iff _ _).2
    ((MorphismProperty.isomorphisms.iff _).2 e.isIso_hom)⟩

/-- The object of the comma category underlying `IsoUnder.mk hF X e` is given by `e.hom`. -/
@[simp]
theorem mk_obj (X : (abelian A).QConstruction) (e : V ≅ (map hF).obj X) :
    (mk hF X e).obj = StructuredArrow.mk e.hom :=
  (rfl)

/-- The Q-morphism `V ⟶ F X` of an object of `IsoUnder hF V` is an isomorphism. -/
instance (Y : IsoUnder hF V) : IsIso Y.obj.hom :=
  (MorphismProperty.isomorphisms.iff _).1 ((MorphismProperty.structuredArrowObj_iff _ _).1
    Y.property)

variable (V) in
/-- The inclusion of `IsoUnder hF V` in the comma category. -/
noncomputable abbrev ι : IsoUnder hF V ⥤ StructuredArrow V (map hF) :=
  ObjectProperty.ι _

end IsoUnder

variable {X : StructuredArrow V (map hF)}

/-- The presentation of `Y` as a subquotient of `X` given by a morphism `Y ⟶ X` under `V`.

Objects `Z` of `Q(A)` and `mk (abelian A) Z.obj` agree only by unfolding definitions, so rewriting
does not see through this. Here and in the lemmas below, identities between Q-morphisms are
therefore composed as terms. -/
private noncomputable def presentation (Y : CostructuredArrow (IsoUnder.ι hF V) X) :
    SubquotientPresentation X.right.obj Y.left.obj.right.obj :=
  (subquotientPresentationEquiv _ _).symm Y.hom.right

/-- The Q-morphism of `presentation hF Y` is that of `Y`. -/
private theorem ofSubquotientPresentation_presentation
    (Y : CostructuredArrow (IsoUnder.ι hF V) X) :
    ofSubquotientPresentation (presentation hF Y) = Y.hom.right :=
  ofSubquotientPresentation_subquotientPresentationEquiv_symm _

/-- The category of the objects of `IsoUnder hF V` over `X` is a preorder, because Q-morphisms are
monomorphisms. -/
private theorem isThin_costructuredArrow_ι_isoUnder :
    Quiver.IsThin (CostructuredArrow (IsoUnder.ι hF V) X) := fun Y Y' ↦ ⟨fun f g ↦ by
  have h := congr(($((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)).right)
  rw [StructuredArrow.comp_right, StructuredArrow.comp_right] at h
  exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (StructuredArrow.hom_ext _ _ ((cancel_mono Y'.hom.right).1 h)))⟩

/-- There is a morphism `Y ⟶ Y'` over `X` if the subobjects presenting `Y` lie between those
presenting `Y'`. -/
private theorem nonempty_hom_of_presentation_le {Y Y' : CostructuredArrow (IsoUnder.ι hF V) X}
    (hB : (presentation hF Y').B ≤ (presentation hF Y).B)
    (hZ : (presentation hF Y).Z ≤ (presentation hF Y').Z) : Nonempty (Y ⟶ Y') := by
  obtain ⟨h, hh⟩ := exists_comp_ofSubquotientPresentation_eq_iff.2 ⟨hB, hZ⟩
  rw [ofSubquotientPresentation_presentation, ofSubquotientPresentation_presentation] at hh
  have w : Y.left.obj.hom ≫ (map hF).map h = Y'.left.obj.hom :=
    (cancel_mono ((map hF).map Y'.hom.right)).1 <| (Category.assoc _ _ _).trans <|
      (congrArg (Y.left.obj.hom ≫ ·) (((map hF).map_comp _ _).symm.trans
        (congrArg (map hF).map hh))).trans <|
          (StructuredArrow.w Y.hom).trans (StructuredArrow.w Y'.hom).symm
  exact ⟨CostructuredArrow.homMk (ObjectProperty.homMk (StructuredArrow.homMk h w))
    (StructuredArrow.hom_ext _ _ hh)⟩

variable [F.PreservesMonomorphisms]

/-- The images under `F` of the subobjects presenting an object of `IsoUnder hF V` over `X` are the
subobjects given by the Q-morphism `V ⟶ F X`. -/
private theorem mapSubobject_presentation (Y : CostructuredArrow (IsoUnder.ι hF V) X) :
    F.mapSubobject _ (presentation hF Y).B =
        ((subquotientPresentationEquiv (F.obj X.right.obj) V.obj).symm X.hom).B ∧
      F.mapSubobject _ (presentation hF Y).Z =
        ((subquotientPresentationEquiv (F.obj X.right.obj) V.obj).symm X.hom).Z := by
  let e := asIso Y.left.obj.hom
  obtain ⟨hB, hZ⟩ := exists_iso_hom_comp_eq_iff.1 ⟨e, StructuredArrow.w Y.hom⟩
  exact ⟨(subquotientPresentationEquiv_symm_map_B hF Y.hom.right).symm.trans hB.symm,
    (subquotientPresentationEquiv_symm_map_Z hF Y.hom.right).symm.trans hZ.symm⟩

/-- Every pair of subobjects `B ≤ Z` of `X` whose images under `F` are the subobjects given by the
Q-morphism `V ⟶ F X` presents an object of `IsoUnder hF V` over `X`, namely `Z / B`. -/
private theorem exists_presentation_eq {B Z : Subobject X.right.obj} (h : B ≤ Z)
    (hB : F.mapSubobject _ B =
      ((subquotientPresentationEquiv (F.obj X.right.obj) V.obj).symm X.hom).B)
    (hZ : F.mapSubobject _ Z =
      ((subquotientPresentationEquiv (F.obj X.right.obj) V.obj).symm X.hom).Z) :
    ∃ Y : CostructuredArrow (IsoUnder.ι hF V) X,
      (presentation hF Y).B = B ∧ (presentation hF Y).Z = Z := by
  let S := SubquotientPresentation.quotient B Z h
  have hS := subquotientPresentationEquiv_symm_ofSubquotientPresentation S
  obtain ⟨e, he⟩ := exists_iso_hom_comp_eq_iff.2
    ⟨hB.symm.trans ((congrArg (F.mapSubobject _ ·.B) hS).symm.trans
      (subquotientPresentationEquiv_symm_map_B hF (ofSubquotientPresentation S)).symm),
    hZ.symm.trans ((congrArg (F.mapSubobject _ ·.Z) hS).symm.trans
      (subquotientPresentationEquiv_symm_map_Z hF (ofSubquotientPresentation S)).symm)⟩
  exact ⟨CostructuredArrow.mk (Y := IsoUnder.mk hF (QConstruction.mk (abelian A) _) e)
    (StructuredArrow.homMk (ofSubquotientPresentation S) he),
    congrArg SubquotientPresentation.B hS, congrArg SubquotientPresentation.Z hS⟩

/-- **The hypothesis of Theorem A for the inclusion of `IsoUnder hF V`.** Let `X` be an object of
the comma category of `V`, given by an object `M` of `A` and a Q-morphism `V ⟶ F M`. If every
subobject of `F M` is the image of a subobject of `M`, then the category of the objects of
`IsoUnder hF V` over `X` is filtered. -/
theorem isFiltered_costructuredArrow_ι_isoUnder
    (X : StructuredArrow V (map hF)) (hsub : Function.Surjective (F.mapSubobject X.right.obj)) :
    IsFiltered (CostructuredArrow (IsoUnder.ι hF V) X) := by
  obtain ⟨_, _⟩ := (isConflationExact_abelian_iff F).1 hF
  have := isThin_costructuredArrow_ι_isoUnder hF (X := X)
  let T := (subquotientPresentationEquiv (F.obj X.right.obj) V.obj).symm X.hom
  have : IsFilteredOrEmpty (CostructuredArrow (IsoUnder.ι hF V) X) :=
    ⟨fun Y Y' ↦ by
      obtain ⟨hB, hZ⟩ := mapSubobject_presentation hF Y
      obtain ⟨hB', hZ'⟩ := mapSubobject_presentation hF Y'
      obtain ⟨Y'', hB'', hZ''⟩ := exists_presentation_eq hF (X := X)
        (B := (presentation hF Y).B ⊓ (presentation hF Y').B)
        (Z := (presentation hF Y).Z ⊔ (presentation hF Y').Z)
        (inf_le_left.trans ((presentation hF Y).le.trans le_sup_left))
        (by rw [F.mapSubobject_inf, hB, hB', inf_idem])
        (by rw [F.mapSubobject_sup, hZ, hZ', sup_idem])
      obtain ⟨f⟩ := nonempty_hom_of_presentation_le hF
        (hB''.trans_le inf_le_left) (le_sup_left.trans_eq hZ''.symm)
      obtain ⟨f'⟩ := nonempty_hom_of_presentation_le hF
        (hB''.trans_le inf_le_right) (le_sup_right.trans_eq hZ''.symm)
      exact ⟨Y'', f, f', trivial⟩,
    fun _ Y' _ _ ↦ ⟨Y', 𝟙 _, Subsingleton.elim _ _⟩⟩
  obtain ⟨B, hB⟩ := hsub T.B
  obtain ⟨Z, hZ⟩ := hsub T.Z
  obtain ⟨Y, -⟩ := exists_presentation_eq hF (X := X) (B := B ⊓ Z) inf_le_right
    (by rw [F.mapSubobject_inf, hB, hZ, inf_eq_left.2 T.le]) hZ
  exact { nonempty := ⟨Y⟩ }

end IsoUnder

section Zero

variable {A : Type u} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : A ⥤ D} [F.Additive] (hF : (abelian A).IsConflationExact (abelian D) F)
  {P : ObjectProperty A} [P.IsSerreClass] (hP : ∀ X, IsZero (F.obj X) ↔ P X)
  {V : (abelian D).QConstruction} (hV : IsZero V.obj)

-- The body is exposed because the type of `toIsoUnder_map_hom_right` depends on the values on
-- objects.
/-- Let `P` be the class of the objects that `F` sends to zero, and `V` a zero object. The functor
from `Q(P)` to `IsoUnder hF V` which sends `X` to the isomorphism of zero objects `V ≅ F X`. -/
@[expose]
noncomputable def toIsoUnder : (abelian P.FullSubcategory).QConstruction ⥤ IsoUnder hF V :=
  ObjectProperty.lift _ ((map (isConflationExact_abelian P.ι)).toStructuredArrow V (map hF)
    (fun Y ↦ (ofIso (hV.iso ((hP _).2 Y.obj.property))).hom) fun {_ Z} _ ↦
      (subsingleton_hom_of_isZero _ ((hP _).2 Z.obj.property)).elim _ _)
    fun _ ↦ (MorphismProperty.structuredArrowObj_iff _ _).2
      ((MorphismProperty.isomorphisms.iff _).2 (ofIso _).isIso_hom)

/-- The functor `toIsoUnder` sends `X` to the isomorphism of zero objects `V ≅ F X`. -/
@[simp]
theorem toIsoUnder_obj (X : (abelian P.FullSubcategory).QConstruction) :
    (toIsoUnder hF hP hV).obj X = IsoUnder.mk hF ((map (isConflationExact_abelian P.ι)).obj X)
      (ofIso (hV.iso ((hP _).2 X.obj.property))) :=
  (rfl)

/-- On morphisms, the functor `toIsoUnder` is the inclusion of `Q(P)` in `Q(A)`. -/
@[simp]
theorem toIsoUnder_map_hom_right {X Y : (abelian P.FullSubcategory).QConstruction} (f : X ⟶ Y) :
    ((toIsoUnder hF hP hV).map f).hom.right = (map (isConflationExact_abelian P.ι)).map f :=
  (rfl)

/-- On the underlying objects of `Q(A)`, the functor `toIsoUnder` is the inclusion of `Q(P)`. -/
@[simp]
theorem toIsoUnder_comp_ι_comp_proj :
    toIsoUnder hF hP hV ⋙ IsoUnder.ι hF V ⋙ StructuredArrow.proj V (map hF) =
      map (isConflationExact_abelian P.ι) :=
  (rfl)

/-- The category `IsoUnder hF V` for a zero object `V` is equivalent to the Q-construction of the
class of the objects that `F` sends to zero. -/
instance : (toIsoUnder hF hP hV).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦
    (map (isConflationExact_abelian P.ι)).map_injective congr(($h).hom.right)⟩
  full := by
    have : P.ι.essImage.IsClosedUnderSubobjects := by
      rw [P.essImage_ι, P.isoClosure_eq_self]
      infer_instance
    exact ⟨fun {_ _} f ↦ by
      obtain ⟨g, hg⟩ := (map (isConflationExact_abelian P.ι)).map_surjective f.hom.right
      exact ⟨g, ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ hg)⟩⟩
  essSurj := ⟨fun X ↦ by
    have hX : IsZero (F.obj X.obj.right.obj) := isZero_of_hom_of_isZero hV (asIso X.obj.hom).inv
    exact ⟨mk _ ⟨X.obj.right.obj, (hP _).1 hX⟩, ⟨ObjectProperty.isoMk _
      (StructuredArrow.isoMk (Iso.refl _) ((subsingleton_hom_of_isZero _ hX).elim _ _))⟩⟩⟩

end Zero

section HomotopyEquiv

-- Theorem A needs the objects of `A` in a universe that contains the morphisms.
variable {A : Type (max u v)} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D]
  [Abelian D]

/-- **Isomorphic models suffice.** If every subobject of `F M` is the image of a subobject of `M`,
for every `M`, then the inclusion of `IsoUnder hF V` in the comma category of `V` induces a homotopy
equivalence of classifying spaces. -/
noncomputable def isoUnderHomotopyEquiv {F : A ⥤ D} [F.Additive]
    (hF : (abelian A).IsConflationExact (abelian D) F) [F.PreservesMonomorphisms]
    (hsub : ∀ M : A, Function.Surjective (F.mapSubobject M)) (V : (abelian D).QConstruction) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (IsoUnder hF V))
      (classifyingSpace (StructuredArrow V (map hF))) :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow.{max u v, max u' v'}
    (IsoUnder.ι hF V) fun X ↦
      have := isFiltered_costructuredArrow_ι_isoUnder hF X (hsub _)
      inferInstance

/-- The homotopy equivalence `isoUnderHomotopyEquiv` is the map induced by the inclusion. -/
@[simp]
theorem isoUnderHomotopyEquiv_toFun {F : A ⥤ D} [F.Additive]
    (hF : (abelian A).IsConflationExact (abelian D) F) [F.PreservesMonomorphisms]
    (hsub : ∀ M : A, Function.Surjective (F.mapSubobject M)) (V : (abelian D).QConstruction) :
    (isoUnderHomotopyEquiv.{v, v', u, u'} hF hsub V).toFun =
      (IsoUnder.ι hF V).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow_toFun.{max u v, max u' v'} _ _

section IsLocalization

variable {L : A ⥤ D} [L.Additive] (hL : (abelian A).IsConflationExact (abelian D) L)
  (P : ObjectProperty A) [P.IsSerreClass] [L.IsLocalization P.isoModSerre]

/-- **Isomorphic quotient models suffice.** Let `L : A ⥤ D` be the quotient functor by a Serre class
`P`, and `V` an object of `Q(D)`. The inclusion of the category of objects `X` of `A` with an
isomorphism `V ≅ L X` in the category of objects with a Q-morphism `V ⟶ L X` induces a homotopy
equivalence of classifying spaces. -/
noncomputable def isoUnderHomotopyEquivOfIsLocalization (V : (abelian D).QConstruction) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (IsoUnder hL V))
      (classifyingSpace (StructuredArrow V (map hL))) :=
  have := ((isConflationExact_abelian_iff L).1 hL).1
  have := ((isConflationExact_abelian_iff L).1 hL).2
  isoUnderHomotopyEquiv.{v, v', u, u'} hL
    (fun M ↦ L.mapSubobject_surjective_of_isLocalization M P.isoModSerre) V

/-- The homotopy equivalence `isoUnderHomotopyEquivOfIsLocalization` is the map induced by the
inclusion. -/
@[simp]
theorem isoUnderHomotopyEquivOfIsLocalization_toFun (V : (abelian D).QConstruction) :
    (isoUnderHomotopyEquivOfIsLocalization.{v, v', u, u'} hL P V).toFun =
      (IsoUnder.ι hL V).classifyingSpaceMap.hom :=
  have := ((isConflationExact_abelian_iff L).1 hL).1
  have := ((isConflationExact_abelian_iff L).1 hL).2
  isoUnderHomotopyEquiv_toFun.{v, v', u, u'} hL
    (fun M ↦ L.mapSubobject_surjective_of_isLocalization M P.isoModSerre) V

end IsLocalization

end HomotopyEquiv

section ZeroHomotopyEquiv

-- The classifying spaces of two categories are compared when their objects lie in one universe. So
-- the objects of `Q(P)` lie in the universe of the comma category, which contains those of `D`.
variable {A : Type (max u v u' v')} [Category.{v} A] [Abelian A] {D : Type u'} [Category.{v'} D]
  [Abelian D] {V : (abelian D).QConstruction}

/-- Let `P` be the class of the objects that `F` sends to zero, and `V` a zero object of `Q(D)`. If
every subobject of `F M` is the image of a subobject of `M`, for every `M`, then `BQ(P)` is homotopy
equivalent to the classifying space of the comma category of `V`. -/
noncomputable def structuredArrowZeroHomotopyEquiv {F : A ⥤ D} [F.Additive]
    (hF : (abelian A).IsConflationExact (abelian D) F) [F.PreservesMonomorphisms]
    (hsub : ∀ M : A, Function.Surjective (F.mapSubobject M)) {P : ObjectProperty A}
    [P.IsSerreClass] (hP : ∀ X, IsZero (F.obj X) ↔ P X) (hV : IsZero V.obj) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (abelian P.FullSubcategory).QConstruction)
      (classifyingSpace (StructuredArrow V (map hF))) :=
  (toIsoUnder hF hP hV).asEquivalence.classifyingSpaceHomotopyEquiv.trans
    (isoUnderHomotopyEquiv.{v, v', max u u' v', u'} hF hsub V)

/-- The homotopy equivalence `structuredArrowZeroHomotopyEquiv` is the map induced by the functor
`toIsoUnder`, followed by the inclusion in the comma category. -/
@[simp]
theorem structuredArrowZeroHomotopyEquiv_toFun {F : A ⥤ D} [F.Additive]
    (hF : (abelian A).IsConflationExact (abelian D) F) [F.PreservesMonomorphisms]
    (hsub : ∀ M : A, Function.Surjective (F.mapSubobject M)) {P : ObjectProperty A}
    [P.IsSerreClass] (hP : ∀ X, IsZero (F.obj X) ↔ P X) (hV : IsZero V.obj) :
    (structuredArrowZeroHomotopyEquiv.{v, v', u, u'} hF hsub hP hV).toFun =
      (toIsoUnder hF hP hV ⋙ IsoUnder.ι hF V).classifyingSpaceMap.hom := by
  rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp,
    ← isoUnderHomotopyEquiv_toFun.{v, v', max u u' v', u'} hF hsub V,
    structuredArrowZeroHomotopyEquiv]
  ext x
  rw [ContinuousMap.HomotopyEquiv.trans_apply, Equivalence.classifyingSpaceHomotopyEquiv_apply,
    Functor.asEquivalence_functor, ContinuousMap.comp_apply]

variable {L : A ⥤ D} [L.Additive] (hL : (abelian A).IsConflationExact (abelian D) L)
  (P : ObjectProperty A) [P.IsSerreClass] [L.IsLocalization P.isoModSerre] (hV : IsZero V.obj)

/-- Let `L : A ⥤ D` be the quotient functor by a Serre class `P`, and `V` a zero object of `Q(D)`.
Then `BQ(P)` is homotopy equivalent to the classifying space of the category of objects `X` of `A`
with a Q-morphism `V ⟶ L X`. -/
noncomputable def structuredArrowZeroHomotopyEquivOfIsLocalization :
    ContinuousMap.HomotopyEquiv (classifyingSpace (abelian P.FullSubcategory).QConstruction)
      (classifyingSpace (StructuredArrow V (map hL))) :=
  have := ((isConflationExact_abelian_iff L).1 hL).1
  have := ((isConflationExact_abelian_iff L).1 hL).2
  structuredArrowZeroHomotopyEquiv.{v, v', u, u'} hL
    (fun M ↦ L.mapSubobject_surjective_of_isLocalization M P.isoModSerre)
    (ObjectProperty.SerreClassLocalization.isZero_obj_iff L P) hV

/-- The homotopy equivalence `structuredArrowZeroHomotopyEquivOfIsLocalization` is the map induced
by the functor `toIsoUnder`, followed by the inclusion in the comma category. -/
@[simp]
theorem structuredArrowZeroHomotopyEquivOfIsLocalization_toFun :
    (structuredArrowZeroHomotopyEquivOfIsLocalization.{v, v', u, u'} hL P hV).toFun =
      (toIsoUnder hL (ObjectProperty.SerreClassLocalization.isZero_obj_iff L P) hV ⋙
        IsoUnder.ι hL V).classifyingSpaceMap.hom :=
  have := ((isConflationExact_abelian_iff L).1 hL).1
  have := ((isConflationExact_abelian_iff L).1 hL).2
  structuredArrowZeroHomotopyEquiv_toFun.{v, v', u, u'} hL
    (fun M ↦ L.mapSubobject_surjective_of_isLocalization M P.isoModSerre) _ hV

end ZeroHomotopyEquiv

end TauCeti.ExactStructure.QConstruction
