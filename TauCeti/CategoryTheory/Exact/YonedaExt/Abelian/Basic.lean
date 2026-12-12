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

* `TauCeti.ExactStructure.Extension.ofShortExact`: the extension carried by a short exact short
  complex, a special case of `TauCeti.ExactStructure.Extension.ofConflation`.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory

variable {D : Type*} [Category* D] [Abelian D]

/-- The extension of the abelian exact structure carried by a short exact short complex. -/
noncomputable def Extension.ofShortExact (S : ShortComplex D) (hS : S.ShortExact) :
    (ExactStructure.abelian D).Extension S.X₃ S.X₁ :=
  Extension.ofConflation S ((abelian_conflation S).mpr hS)

/-- The middle term of `Extension.ofShortExact S hS` is that of `S`. -/
@[simp]
theorem Extension.ofShortExact_obj (S : ShortComplex D) (hS : S.ShortExact) :
    (Extension.ofShortExact S hS).obj = S.X₂ :=
  Extension.ofConflation_obj S _

/-- The short complex underlying `Extension.ofShortExact S hS` is `S`. -/
@[simp]
theorem Extension.ofShortExact_shortComplex (S : ShortComplex D) (hS : S.ShortExact) :
    (Extension.ofShortExact S hS).shortComplex = S :=
  Extension.ofConflation_shortComplex S _

/-- Rebuilding an abelian extension from its own short exact complex gives it back. -/
@[simp]
theorem Extension.ofShortExact_shortComplex_shortExact {Z X : D}
    (e : (ExactStructure.abelian D).Extension Z X) :
    Extension.ofShortExact e.shortComplex e.shortExact = e :=
  Extension.ofConflation_shortComplex_conflation e

end TauCeti.ExactStructure
