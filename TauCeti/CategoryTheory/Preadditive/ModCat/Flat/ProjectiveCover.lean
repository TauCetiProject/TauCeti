/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Pure

/-!
# Projective covers of flat modules

A projective cover of a flat module over an essentially small preadditive category is an
isomorphism, so the cover identifies the flat module with its projective source. The cover is
a pure epimorphism (`TauCeti.ModCat.Flat.isPureEpi`), and pure projective covers are isomorphisms
(`TauCeti.ModCat.IsPureEpi.isIso_of_isEssentialEpi`).

See D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
Fund. Math. 96 (1977), Theorem 5.4, implication (9′) ⇒ (1′), applied to the opposite category,
and R. Wisbauer, *Foundations of Module and Ring Theory*, §§36.3–36.4.
-/

public section

open CategoryTheory

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]

/-- Every projective cover of a flat module over an essentially small preadditive category
is an isomorphism, since epimorphisms onto flat modules are pure. -/
theorem Flat.isIso_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : IsIso q :=
  have := hq.epi
  IsPureEpi.isIso_of_isEssentialEpi hq

/-- A flat module admitting a projective cover over an essentially small preadditive category
is projective. -/
theorem Flat.projective_of_isEssentialEpi {P F : ModCat.{v} C} [Projective P] [F.Flat]
    {q : P ⟶ F} (hq : IsEssentialEpi q) : Projective F := by
  have := Flat.isIso_of_isEssentialEpi hq
  exact Projective.of_iso (asIso q) inferInstance

end TauCeti.ModCat
