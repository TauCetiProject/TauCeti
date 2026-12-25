/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import TauCeti.AlgebraicGeometry.Descent.Fppf
import TauCeti.AlgebraicGeometry.Descent.Immersion
import TauCeti.AlgebraicGeometry.Descent.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Descent along étale surjections

Closed immersions, immersions and quasi-compact morphisms descend along étale surjections: a
morphism of schemes has one of these properties if its base change along some surjective étale
morphism does. Étale morphisms are flat and locally of finite presentation, so this is a case of
fppf descent (`CategoryTheory.MorphismProperty.descendsAlong_surjective_inf_etale`). Composites of
étale surjections are étale surjections.

## Main results

* `AlgebraicGeometry.IsClosedImmersion.descendsAlong_surjective_inf_etale`,
  `AlgebraicGeometry.IsImmersion.descendsAlong_surjective_inf_etale` and
  `AlgebraicGeometry.QuasiCompact.descendsAlong_surjective_inf_etale`.
* `AlgebraicGeometry.isStableUnderComposition_surjective_inf_etale`.
-/

public section

open CategoryTheory MorphismProperty

namespace AlgebraicGeometry

universe u

/-- Étale surjections are stable under composition. -/
instance isStableUnderComposition_surjective_inf_etale :
    (@Surjective ⊓ @Etale : MorphismProperty Scheme.{u}).IsStableUnderComposition :=
  -- Instance search does not find these parents of the `IsMultiplicative` instances of surjective
  -- and étale morphisms.
  have : IsStableUnderComposition @Surjective.{u} := IsMultiplicative.toIsStableUnderComposition
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  IsStableUnderComposition.inf

/-- **Closed immersions descend along étale surjections.** -/
instance IsClosedImmersion.descendsAlong_surjective_inf_etale :
    DescendsAlong @IsClosedImmersion.{u} (@Surjective ⊓ @Etale) :=
  have := IsClosedImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  MorphismProperty.descendsAlong_surjective_inf_etale _

/-- **Immersions descend along étale surjections.** -/
instance IsImmersion.descendsAlong_surjective_inf_etale :
    DescendsAlong @IsImmersion.{u} (@Surjective ⊓ @Etale) :=
  have := IsImmersion.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.{u}
  MorphismProperty.descendsAlong_surjective_inf_etale _

/-- **Quasi-compact morphisms descend along étale surjections.** -/
instance QuasiCompact.descendsAlong_surjective_inf_etale :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @Etale) :=
  have := descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation @QuasiCompact.{u}
  MorphismProperty.descendsAlong_surjective_inf_etale _

end AlgebraicGeometry
