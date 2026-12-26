/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

/-!
# Finitely presented sheaves on schemes

This file packages Mathlib's finite-presentation condition for sheaves of modules as a full
subcategory on an arbitrary scheme. On a locally Noetherian scheme this supplies the objects used
in the standard coherent-sheaf notion.

The main declarations are:

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf X`, the full subcategory of finitely
  presented objects in `X.Modules`;
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.toModules`, the fully faithful inclusion of
  finitely presented sheaves into `X.Modules`;
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.toFinitelyPresented`, the fully faithful inclusion
  of invertible sheaves into finitely presented sheaves.

The inclusion uses the site-level theorem that an invertible sheaf is finitely presented: its
rank-one local trivializations give finite generators and have no relations. Thus every
invertible sheaf can be viewed as a finitely presented sheaf.

No formalization is vendored. The definition reuses Mathlib's
`SheafOfModules.IsFinitePresentation` and `ObjectProperty.FullSubcategory`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

/-- The full category of finitely presented sheaves of modules on a scheme. -/
abbrev FinitelyPresentedSheaf (X : Scheme.{u}) : Type _ :=
  ObjectProperty.FullSubcategory
    (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf)

namespace FinitelyPresentedSheaf

variable {X : Scheme.{u}}

/-- The underlying sheaf of a finitely presented sheaf is finitely presented. -/
instance (F : FinitelyPresentedSheaf X) : F.obj.IsFinitePresentation :=
  F.property

/-- The finitely presented sheaves on `X` form a category in `Type (u + 1)`, so it is essentially
small one universe up. This is what its Grothendieck groups need. -/
instance : EssentiallySmall.{u + 1} (FinitelyPresentedSheaf X) :=
  essentiallySmallSelf.{u + 1, u, u + 1} _

variable (X) in
/-- The inclusion of finitely presented sheaves into the category `X.Modules` of all sheaves of
modules on the scheme `X`. Its values are the underlying sheaves, as objects of `X.Modules`, to
which the constructions for sheaves of modules on schemes apply. -/
-- `@[expose]` is forced by dependent typing: without `(toModules X).obj F` reducing definitionally
-- to the underlying sheaf of `F`, `toModules_map` does not typecheck.
@[expose]
def toModules : FinitelyPresentedSheaf X ⥤ X.Modules :=
  (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).ι

-- `toModules_obj` and `toModules_map` are not simp lemmas: their right-hand sides live in
-- `SheafOfModules X.ringCatSheaf`, and simp lemmas about `X.Modules` do not apply to them.
/-- The value of `toModules` on an object is the underlying sheaf. -/
lemma toModules_obj (F : FinitelyPresentedSheaf X) : (toModules X).obj F = F.obj :=
  (rfl)

/-- The value of `toModules` on a morphism is the underlying morphism of sheaves of modules. -/
lemma toModules_map {F G : FinitelyPresentedSheaf X} (f : F ⟶ G) : (toModules X).map f = f.hom :=
  (rfl)

instance : (toModules X).Full :=
  inferInstanceAs (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Full

instance : (toModules X).Faithful :=
  inferInstanceAs (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Faithful

instance : (toModules X).Additive :=
  inferInstanceAs (_root_.SheafOfModules.isFinitePresentation X.ringCatSheaf).ι.Additive

/-- The underlying sheaf of a finitely presented sheaf, as an object of `X.Modules`, is finitely
presented. -/
instance (F : FinitelyPresentedSheaf X) : ((toModules X).obj F).IsFinitePresentation :=
  F.property

end FinitelyPresentedSheaf

namespace InvertibleSheaf

variable {X : Scheme.{u}}

/-- The fully faithful inclusion of invertible sheaves into finitely presented sheaves. -/
abbrev toFinitelyPresented (X : Scheme.{u}) :
    InvertibleSheaf X ⥤ FinitelyPresentedSheaf X :=
  ObjectProperty.ιOfLE fun M hM ↦ by
    let : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := hM
    exact TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M)

/-- The underlying sheaf of a line bundle `L`, viewed as a finitely presented sheaf, is that of
`L`. -/
@[simp]
lemma toModules_obj_toFinitelyPresented_obj (L : InvertibleSheaf X) :
    (FinitelyPresentedSheaf.toModules X).obj ((toFinitelyPresented X).obj L) = L.obj :=
  (rfl)

/-- The underlying morphism of a morphism `f` of line bundles, viewed as a morphism of finitely
presented sheaves, is that of `f`. -/
@[simp]
lemma toModules_map_toFinitelyPresented_map {L M : InvertibleSheaf X} (f : L ⟶ M) :
    (FinitelyPresentedSheaf.toModules X).map ((toFinitelyPresented X).map f) = f.hom :=
  (rfl)

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
