/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ResidualGerbe.OnePoint
public import TauCeti.Examples.AlgebraicGeometry.Morphisms.RegularImmersion
public import TauCeti.Examples.AlgebraicGeometry.Stack.SmoothLocalProperty
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.Algebra.DualNumber.Basic

/-!
# Examples of one-point stacks

The spectrum of a field `K` is a reduced Noetherian singleton. The spectrum of the dual numbers
`K[ε]` has exactly one point but is not reduced, and correspondingly its residue point
`Spec K ⟶ Spec K[ε]` is surjective but not flat.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open StackInGroupoids SchPseudofunctor

universe u

variable (K : Type u) [Field K]

/-- The spectrum of a field is a reduced Noetherian singleton. -/
example : IsReducedNoetherianSingleton (ofScheme (Spec (.of K))).toSchPseudofunctor :=
  isReducedNoetherianSingleton_ofScheme_Spec K

/-- The stack of `Spec K[ε]` has at most one point. -/
theorem subsingleton_pointSet_ofScheme_dualNumber :
    Subsingleton (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor.pointSet :=
  have : Subsingleton (Spec (.of (DualNumber K))) :=
    Ring.KrullDimLE.subsingleton_primeSpectrum (DualNumber K)
  (schemeEquivPointSet _).symm.subsingleton

/-- The stack of `Spec K[ε]` has a point. -/
theorem nonempty_pointSet_ofScheme_dualNumber :
    Nonempty (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor.pointSet :=
  (schemeEquivPointSet _).symm.nonempty

/-- The stack of `Spec K[ε]` is not a reduced singleton, as it is not reduced. -/
theorem not_isReducedSingleton_ofScheme_dualNumber :
    ¬ IsReducedSingleton (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor :=
  fun h ↦ not_isReducedStack_ofScheme_dualNumber K h.isReducedStack

/-- The residue point `Spec K ⟶ Spec K[ε]` is surjective. -/
theorem surjectiveOnPoints_ofSheafMap_residuePoint :
    RepresentableProperty Spaces.SurjectiveOnPoints
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (RegularImmersionExample.residuePoint K))) :=
  have := subsingleton_pointSet_ofScheme_dualNumber K
  IsRepresentableBySpaces.surjectiveOnPoints_of_subsingleton
    (Z := (ofScheme (Spec (.of (DualNumber K)))).toSchPseudofunctor)
    (.ofSheafMap (.yoneda_obj _) (.yoneda_obj _) _)

/-- The residue point `Spec K ⟶ Spec K[ε]` is not flat: otherwise `Spec K[ε]` would be reduced. -/
theorem not_flatSpace_ofSheafMap_residuePoint :
    ¬ RepresentableProperty Spaces.FlatSpace
      (ofSheafMap (Scheme.fppfTopology.yoneda.map (RegularImmersionExample.residuePoint K))) :=
  fun h ↦ not_isReducedSingleton_ofScheme_dualNumber K <|
    .of_flat (IsAlgebraicStack.ofScheme _).atlas
      (representableProperty_inf_iff.2 ⟨h, surjectiveOnPoints_ofSheafMap_residuePoint K⟩)

end TauCeti.AlgebraicGeometry
