/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.VectorField.Tangent
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation

/-!
# Finiteness of global vector fields on proper schemes

The global vector fields of a proper scheme over a Noetherian ring form a finite module.
This makes the finite-dimensional restricted Lie algebra criterion applicable to proper
schemes over algebraically closed fields of positive characteristic.
-/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.VectorField

/-- The global vector fields on a proper scheme over a Noetherian ring form a finite module
over the base ring. -/
instance {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] :
    Module.Finite R (X.VectorField R) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  have := finite_cohomology_of_isProper R (X.relativeTangentSheaf R) 0
  exact Module.Finite.equiv
    ((cohomologyZeroBaseLinearEquiv R X (X.relativeTangentSheaf R)).trans sectionsDualLinearEquiv)

end AlgebraicGeometry.Scheme.VectorField
