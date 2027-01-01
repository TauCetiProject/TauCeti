/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB

/-!
# Exact products and coproducts of abelian groups indexed by small types

Mathlib shows that products and coproducts of abelian groups are exact when the index type lives in
the universe of the groups. We record this for index types in any universe that embeds in the
universe of the groups. It is needed for sheaves of abelian groups on a large site, whose values
live in a larger universe than the morphisms of the site. The case of modules is in
`TauCeti.Algebra.Category.ModuleCat.AB`.
-/

public section

open CategoryTheory Limits

universe w v

namespace TauCeti

/-- Coproducts of abelian groups indexed by a small type are exact. -/
instance addCommGrpCat_hasExactColimitsOfShape_discrete (ι : Type w) [Small.{v} ι] :
    HasExactColimitsOfShape (Discrete ι) AddCommGrpCat.{v} :=
  HasExactColimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{v} ι)).symm

/-- Products of abelian groups indexed by a small type are exact. -/
instance addCommGrpCat_hasExactLimitsOfShape_discrete (ι : Type w) [Small.{v} ι] :
    HasExactLimitsOfShape (Discrete ι) AddCommGrpCat.{v} :=
  HasExactLimitsOfShape.of_domain_equivalence _ (Discrete.equivalence (equivShrink.{v} ι)).symm

/-- Coproducts of abelian groups indexed by types in a universe that embeds in the universe of the
groups are exact. -/
instance addCommGrpCat_ab4OfSize [UnivLE.{w, v}] : AB4OfSize.{w} AddCommGrpCat.{v} where
  ofShape _ := inferInstance

/-- Products of abelian groups indexed by types in a universe that embeds in the universe of the
groups are exact. -/
instance addCommGrpCat_ab4StarOfSize [UnivLE.{w, v}] : AB4StarOfSize.{w} AddCommGrpCat.{v} where
  ofShape _ := inferInstance

end TauCeti
