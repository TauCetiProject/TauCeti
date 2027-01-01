/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import Mathlib.CategoryTheory.Quotient
public import TauCeti.CategoryTheory.Presentable.AdjointFunctorTheorems

import TauCeti.CategoryTheory.Functor.Basic

/-!
# Exact functorial cylinders and their homotopy categories

A functorial cylinder before imposing cofibration conditions is precisely Mathlib's
`Precylinder (𝟭 C)` in the endofunctor category. Evaluation gives an ordinary precylinder,
so we can use `Precylinder.LeftHomotopy` even before constructing a model structure.

* `Precylinder.IsExact` imposes the boundary, colimit and Leibniz conditions relative to
  a morphism property. The Leibniz maps are Mathlib's `Functor.PushoutObjObj.ι` for the
  identity bifunctor on endofunctors, i.e. evaluation.
* `Precylinder.homotopyRel` need not be symmetric or transitive. The homs of
  `CategoryTheory.Quotient P.homotopyRel` are the homotopy classes. They detect
  `Precylinder.homotopyEquivalences` by composition on either side.

## References

* Hoang Kim Nguyen, [Covariant & Contravariant Homotopy Theories](https://arxiv.org/abs/1908.06879v1),
  Definitions 2.2, 2.4, 2.7 and 2.14, Notation 2.5 and Remark 2.15.
* Denis-Charles Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.4.14
  and Proposition 2.4.15.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits

/-- The boundary of a cylinder consists of two copies of the input object. -/
@[simps]
noncomputable abbrev TauCeti.boundaryFunctor (C : Type u) [Category.{v} C] [HasBinaryCoproducts C] :
    C ⥤ C where
  obj X := X ⨿ X
  map f := coprod.map f f

namespace HomotopicalAlgebra.Precylinder

variable {C : Type u} [Category.{v} C] (P : Precylinder (𝟭 C))

/-- The precylinder obtained by evaluation at `X`. -/
@[simps!]
abbrev app (X : C) : Precylinder X :=
  P.map ((evaluation C C).obj X)

@[reassoc (attr := simp)]
theorem i₀_app_π_app (X : C) : P.i₀.app X ≫ P.π.app X = 𝟙 X :=
  (P.app X).i₀_π

@[reassoc (attr := simp)]
theorem i₁_app_π_app (X : C) : P.i₁.app X ≫ P.π.app X = 𝟙 X :=
  (P.app X).i₁_π

section Exact

variable [HasBinaryCoproducts C]

/-- The two endpoints together as a natural transformation. -/
noncomputable def boundary : TauCeti.boundaryFunctor C ⟶ P.I where
  app X := (P.app X).i
  naturality X Y f := by
    apply coprod.hom_ext
    · simpa using P.i₀.naturality f
    · simpa using P.i₁.naturality f

@[simp]
theorem boundary_app (X : C) : P.boundary.app X = (P.app X).i := (rfl)

variable [HasPushouts C]

/-- Exactness for cofibrations `L`. The cylinder boundary is a cofibration on every
object, and forming the Leibniz pushout with either endpoint or with the boundary
takes cofibrations to cofibrations. The universe `w` specifies the size of colimits
the cylinder must preserve. -/
structure IsExact (L : MorphismProperty C) : Prop where
  /-- The cylinder condition on the two endpoints together. -/
  mem_boundary (X : C) : L (P.app X).i
  /-- Cocontinuity of the cylinder. -/
  preservesColimits : PreservesColimitsOfSize.{w, w} P.I
  /-- Stability under the Leibniz pushout with the boundary. -/
  boundary ⦃X Y : C⦄ (f : X ⟶ Y) (hf : L f) :
    L (Functor.PushoutObjObj.ofHasPushout (𝟭 (C ⥤ C)) P.boundary f).ι
  /-- Stability under the Leibniz pushout with the first endpoint. -/
  i₀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : L f) :
    L (Functor.PushoutObjObj.ofHasPushout (𝟭 (C ⥤ C)) P.i₀ f).ι
  /-- Stability under the Leibniz pushout with the second endpoint. -/
  i₁ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : L f) :
    L (Functor.PushoutObjObj.ofHasPushout (𝟭 (C ⥤ C)) P.i₁ f).ι

/-- An exact cylinder on a locally presentable category admits a right adjoint. -/
theorem IsExact.isLeftAdjoint {P : Precylinder (𝟭 C)} {L : MorphismProperty C}
    (h : P.IsExact.{w} L) [IsLocallyPresentable.{w} C] : P.I.IsLeftAdjoint :=
  (P.I.isLeftAdjoint_iff_preservesColimits.{w}).2 h.preservesColimits

end Exact

/-- Directed homotopy using the fixed cylinder, before taking equivalence closure. -/
def homotopyRel : HomRel C :=
  fun X _ f g => Nonempty ((P.app X).LeftHomotopy f g)

variable {X Y : C}

theorem homotopyRel_iff (f g : X ⟶ Y) :
    P.homotopyRel f g ↔ Nonempty ((P.app X).LeftHomotopy f g) := Iff.rfl

@[simp]
theorem homotopyRel_refl (f : X ⟶ Y) : P.homotopyRel f f :=
  (P.homotopyRel_iff f f).2 ⟨LeftHomotopy.refl (P.app X) f⟩

instance : P.homotopyRel.IsStableUnderPostcomp where
  comp_right k h := h.map fun H => H.postcomp k

instance : P.homotopyRel.IsStableUnderPrecomp where
  comp_left {A B D} k {f g} h := by
    obtain ⟨H⟩ := h
    refine ⟨⟨P.I.map k ≫ H.h, ?_, ?_⟩⟩
    · exact (P.i₀.naturality_assoc k H.h).symm.trans (congrArg (k ≫ ·) H.h₀)
    · exact (P.i₁.naturality_assoc k H.h).symm.trans (congrArg (k ≫ ·) H.h₁)

/-- Equality of classes is exactly the equivalence relation generated by directed homotopy. -/
theorem homotopyClass_eq_iff (f g : X ⟶ Y) :
    (Quotient.functor P.homotopyRel).map f = (Quotient.functor P.homotopyRel).map g ↔
      Relation.EqvGen (fun a b : X ⟶ Y => P.homotopyRel a b) f g := by
  rw [← Functor.homRel_iff, Quotient.functor_homRel_eq_compClosure_eqvGen,
    HomRel.compClosure_eq_self]

/-- Maps that become invertible in the homotopy category of the cylinder. -/
abbrev homotopyEquivalences : MorphismProperty C :=
  (MorphismProperty.isomorphisms _).inverseImage (Quotient.functor P.homotopyRel)

theorem homotopyEquivalences_iff (f : X ⟶ Y) :
    P.homotopyEquivalences f ↔ IsIso ((Quotient.functor P.homotopyRel).map f) := Iff.rfl

local notation "Q" => Quotient.functor P.homotopyRel

/-- A homotopy inverse can be represented by an actual map. Its two inverse laws
hold up to zigzags of directed homotopies, without any fibrancy hypothesis. -/
theorem homotopyEquivalences_iff_exists_inverse (f : X ⟶ Y) :
    P.homotopyEquivalences f ↔ ∃ g : Y ⟶ X,
      Relation.EqvGen (fun a b : X ⟶ X => P.homotopyRel a b) (f ≫ g) (𝟙 X) ∧
      Relation.EqvGen (fun a b : Y ⟶ Y => P.homotopyRel a b) (g ≫ f) (𝟙 Y) := by
  simp only [homotopyEquivalences_iff, Functor.isIso_map_iff_exists_inverse, homotopyClass_eq_iff]

-- A quotient object is the single-field wrapper around its underlying object.
-- Thus applying the quotient functor to W.as recovers W by structure eta.
/-- Homotopy equivalences are detected by precomposition on classes into all objects. -/
theorem homotopyEquivalences_iff_precomp_bijective (f : X ⟶ Y) :
    P.homotopyEquivalences f ↔
      ∀ W : C, Function.Bijective (fun g : (Q).obj Y ⟶ (Q).obj W => (Q).map f ≫ g) := by
  rw [homotopyEquivalences_iff, isIso_iff_coyoneda_map_bijective]
  exact ⟨fun h W => h ((Q).obj W), fun h W => h W.as⟩

/-- Homotopy equivalences are detected by postcomposition on classes out of all objects. -/
theorem homotopyEquivalences_iff_postcomp_bijective (f : X ⟶ Y) :
    P.homotopyEquivalences f ↔
      ∀ K : C, Function.Bijective (fun g : (Q).obj K ⟶ (Q).obj X => g ≫ (Q).map f) := by
  rw [homotopyEquivalences_iff, isIso_iff_yoneda_map_bijective]
  exact ⟨fun h K => h ((Q).obj K), fun h K => h K.as⟩

end HomotopicalAlgebra.Precylinder
