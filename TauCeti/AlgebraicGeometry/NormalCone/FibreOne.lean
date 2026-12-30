/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.FibreOne
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The fibre at one of the affine deformation to the normal cone

The evaluation map on the extended Rees algebra exhibits the original affine scheme
as the fibre of the deformation over the unit section of the affine line.

Adapted from Paul-Lez/GromovWitten (Apache-2.0), revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`,
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpaceGeometry.lean`, lines 248–255.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace Ideal.extendedReesAlgebra

universe u

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The fibre over the unit section of the affine parameter line is canonically
the original affine scheme, via evaluation at one. -/
theorem isPullback_evalOne :
    IsPullback (Spec.map (CommRingCat.ofHom (evalOne I).toRingHom))
      (𝟙 (Spec (.of R))) (Spec.map (CommRingCat.ofHom (aevalTInv I).toRingHom))
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : R)))) := by
  simpa using isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_evalOne I)

end Ideal.extendedReesAlgebra
