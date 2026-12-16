/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import TauCeti.CategoryTheory.Preadditive.Telescope
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Telescope
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-!
# Sequential colimits of complexes of modules in the derived category

For a sequential diagram `D` of complexes of modules and a colimit cocone `c` over `D`, the
telescope short complex `CategoryTheory.Functor.telescopeShortComplex` is short exact, because it
is so in each degree (`CategoryTheory.Functor.shortExact_telescopeShortComplex_homologicalComplex`).
Its distinguished triangle in the derived category shows that a property of the derived category
which is closed under isomorphisms, countable coproducts and the third object of distinguished
triangles contains the colimit point as soon as it contains every stage
(`CategoryTheory.ObjectProperty.prop_Q_obj_of_isColimit_nat`). This is the step of Stacks,
Lemma 13.33.7 (Tag 0949) used to show that localizing subcategories contain sequential
colimits.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits DerivedCategory HomologicalComplex

universe w u

/-- The telescope short complex of a colimit cocone over a sequential diagram of complexes of
modules is short exact, since evaluation in each degree sends it to a short exact sequence. -/
theorem Functor.shortExact_telescopeShortComplex_homologicalComplex {R : Type*} [Ring R]
    {ι : Type*} {c' : ComplexShape ι} (D : ℕ ⥤ HomologicalComplex (ModuleCat.{w} R) c')
    {c : Cocone D} (hc : IsColimit c) : (D.telescopeShortComplex c).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun i ↦
    D.shortExact_map_telescopeShortComplex hc (eval _ _ i)

/-- A property of the derived category of modules which is closed under isomorphisms, under
countable coproducts and under the third object of distinguished triangles contains the image
of the colimit of a sequential diagram of complexes once it contains the image of every
stage. -/
theorem ObjectProperty.prop_Q_obj_of_isColimit_nat {R : Type u} [Ring R]
    [HasDerivedCategory.{u} (ModuleCat.{u} R)] (P : ObjectProperty (DerivedCategory (ModuleCat R)))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₃]
    [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{u} ℕ))]
    {D : ℕ ⥤ CochainComplex (ModuleCat R) ℤ} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ k, P (Q.obj (D.obj k))) : P (Q.obj c.pt) := by
  have hs := D.shortExact_telescopeShortComplex_homologicalComplex hc
  have h' := P.prop_of_isColimit (isColimitOfPreserves Q
      (Cofan.isColimitEquivOfEquiv (Equiv.ulift : ULift.{u} ℕ ≃ ℕ) _ (coproductIsCoproduct D.obj)))
    (fun k ↦ h k.as.down)
  have h₃ := P.ext_of_isTriangulatedClosed₃ (triangleOfSES hs) (triangleOfSES_distinguished hs)
    (P.prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₁ c).symm)) h')
    (P.prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₂ c).symm)) h')
  exact P.prop_of_iso (Q.mapIso (eqToIso (D.telescopeShortComplex_X₃ c))) h₃

end CategoryTheory
