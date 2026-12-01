/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic

/-!
# Yoneda extensions of the abelian exact structure

In an abelian category, the conflations of the canonical exact structure are the short exact
short complexes. A short exact short complex `S` therefore carries an extension of `S.X₃` by
`S.X₁` for this exact structure, with underlying short complex `S`.

## Main definitions

* `CategoryTheory.ShortComplex.toExtensionOfShortExact`: the extension carried by a short exact
  short complex, a special case of `CategoryTheory.ShortComplex.toExtensionOfConflation`.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory

variable {D : Type*} [Category* D] [Abelian D]

/-- The extension of the abelian exact structure carried by a short exact short complex. -/
noncomputable def _root_.CategoryTheory.ShortComplex.toExtensionOfShortExact (S : ShortComplex D)
    (hS : S.ShortExact) : (ExactStructure.abelian D).Extension S.X₃ S.X₁ :=
  S.toExtensionOfConflation ((abelian_conflation S).mpr hS)

/-- The middle term of `S.toExtensionOfShortExact hS` is that of `S`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.toExtensionOfShortExact_obj (S : ShortComplex D)
    (hS : S.ShortExact) : (S.toExtensionOfShortExact hS).obj = S.X₂ :=
  S.toExtensionOfConflation_obj _

/-- The short complex underlying `S.toExtensionOfShortExact hS` is `S`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.toExtensionOfShortExact_shortComplex
    (S : ShortComplex D) (hS : S.ShortExact) : (S.toExtensionOfShortExact hS).shortComplex = S :=
  S.toExtensionOfConflation_shortComplex _

/-- The inflation of `S.toExtensionOfShortExact hS` is `S.f`, after transport along
`toExtensionOfShortExact_obj`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.toExtensionOfShortExact_f_comp_eqToHom
    (S : ShortComplex D) (hS : S.ShortExact) :
    (S.toExtensionOfShortExact hS).f ≫ eqToHom (S.toExtensionOfShortExact_obj hS) = S.f :=
  S.toExtensionOfConflation_f_comp_eqToHom _

/-- The deflation of `S.toExtensionOfShortExact hS` is `S.g`, after transport along
`toExtensionOfShortExact_obj`. -/
@[simp]
theorem _root_.CategoryTheory.ShortComplex.eqToHom_comp_toExtensionOfShortExact_g
    (S : ShortComplex D) (hS : S.ShortExact) :
    eqToHom (S.toExtensionOfShortExact_obj hS).symm ≫ (S.toExtensionOfShortExact hS).g = S.g :=
  S.eqToHom_comp_toExtensionOfConflation_g _

/-- Rebuilding an abelian extension from its own short exact complex gives it back. -/
@[simp]
theorem Extension.toExtensionOfShortExact_shortComplex_shortExact {Z X : D}
    (e : (ExactStructure.abelian D).Extension Z X) :
    e.shortComplex.toExtensionOfShortExact e.shortExact = e :=
  e.toExtensionOfConflation_shortComplex_conflation

end TauCeti.ExactStructure
