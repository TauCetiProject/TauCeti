/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced

/-!
# Global functions on abelian schemes

Over a Noetherian ring `B`, every global function on an abelian scheme over `Spec B` comes from a
unique element of `B`: an abelian scheme is proper, flat, geometrically reduced and geometrically
connected, so the corresponding result for such schemes over a Noetherian ring applies
(`AlgebraicGeometry.Scheme`,
`baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected`).
More generally, over a locally Noetherian base `S` the structure morphism `π` of an abelian scheme
satisfies `𝒪_S ≅ π_*𝒪_A` (`AbelianScheme.isIso_app`).

## Provenance

In place of the hypothesis `New.HasConstFunctions` of `src/Lib/Shimura/AbelianScheme/Basic.lean`
and its proofs for pull-backs of geometric fibres in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open Scheme in
/-- **Global functions on an abelian scheme are constant.** Over a Noetherian ring `B`, the global
functions on an abelian scheme over `Spec B` are the elements of `B`. -/
theorem baseRingToGlobalSections_bijective {B : Type u} [CommRing B] [IsNoetherianRing B]
    (A : AbelianScheme (Spec (.of B))) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections B A.toScheme) := by
  have : IsProper (A.toScheme ↘ Spec (.of B)) := A.isProper
  have : Smooth (A.toScheme ↘ Spec (.of B)) := A.smooth
  have : GeometricallyConnected (A.toScheme ↘ Spec (.of B)) := A.geometricallyConnected
  exact
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
      ..

/-- **Regular functions on an abelian scheme come from the base.** Over a locally Noetherian base
`S`, the structure morphism `π` of an abelian scheme induces isomorphisms
`Γ(S, V) ≅ Γ(A, π⁻¹ V)` for all opens `V` of `S`, that is, `𝒪_S ≅ π_*𝒪_A`. -/
theorem isIso_app {S : Scheme.{u}} [IsLocallyNoetherian S] (A : AbelianScheme S) (V : S.Opens) :
    IsIso (A.toOver.hom.app V) :=
  A.toOver.hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V

end TauCeti.AlgebraicGeometry.AbelianScheme
