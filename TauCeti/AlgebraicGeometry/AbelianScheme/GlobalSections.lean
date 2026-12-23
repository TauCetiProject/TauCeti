/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Global functions on abelian schemes

Over a Noetherian ring `B`, every global function on an abelian scheme over `Spec B` comes from a
unique element of `B`: an abelian scheme is proper, flat, geometrically reduced and geometrically
connected, so the corresponding result for such schemes over a Noetherian ring applies
(`AlgebraicGeometry.Scheme`,
`baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected`).

## Provenance

Written for AbelianSchemesWithThetaStructures 6.4 in the ShortGRH roadmap (global functions on the
pull-backs of a geometric fibre are constant on the fibres), in place of the hypothesis
`New.HasConstFunctions` of `src/Lib/Shimura/AbelianScheme/Basic.lean` and its proofs for pull-backs
of geometric fibres in `src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open Scheme in
/-- **Global functions on an abelian scheme are constant.** Over a noetherian ring `B`, the global
functions on an abelian scheme over `Spec B` are the elements of `B`. -/
theorem bijective_baseRingToGlobalSections {B : Type} [CommRing B] [IsNoetherianRing B]
    (A : AbelianScheme (Spec (.of B))) :
    letI : A.toOver.left.Over (Spec (.of B)) := ⟨A.toOver.hom⟩
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections B A.toOver.left) := by
  let : A.toOver.left.Over (Spec (.of B)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toOver.left ↘ Spec (.of B)) := A.isProper
  have : Smooth (A.toOver.left ↘ Spec (.of B)) := A.smooth
  have : GeometricallyConnected (A.toOver.left ↘ Spec (.of B)) := A.geometricallyConnected
  exact
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
      ..

end TauCeti.AlgebraicGeometry.AbelianScheme
