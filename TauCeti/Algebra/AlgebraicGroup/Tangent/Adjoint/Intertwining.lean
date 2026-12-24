/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# The differential as an intertwining map for the adjoint action

For a homomorphism of affine groups, conjugation preserves the kernel of the
differential. In particular for a parabolic and its projection to a Levi factor
one can use this kernel as a representation of the parabolic to compute the
determinant on the Lie algebra of the unipotent radical.
-/

public noncomputable section

namespace BialgHom

open TauCeti WithConv Derivation

attribute [local instance] adjointComodule

universe u

variable {R H K : Type u} [CommRing R] [CommRing H] [CommRing K]
  [HopfAlgebra R H] [HopfAlgebra R K]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R K)]
  [Module.Projective R (Bialgebra.CotangentSpace R K)]
  (φ : H →ₐc[R] K)

/-- The differential intertwines the action of the base points of the source group
with the adjoint action through their images in the target. -/
def dualCotangentIntertwiner :
    Representation.IntertwiningMap
      (Comodule.basePointsRepresentation (H := K) (Module.Dual R (Bialgebra.CotangentSpace R K)))
      ((Comodule.basePointsRepresentation (H := H)
        (Module.Dual R (Bialgebra.CotangentSpace R H))).comp (mapDomain φ)) where
  toLinearMap := dualCotangentMap φ
  isIntertwining' g := LinearMap.ext (φ.dualCotangentMap_basePointsRepresentation g)

@[simp]
theorem toLinearMap_dualCotangentIntertwiner :
    φ.dualCotangentIntertwiner.toLinearMap = dualCotangentMap φ :=
  (rfl)

@[simp]
theorem dualCotangentIntertwiner_apply (x : Module.Dual R (Bialgebra.CotangentSpace R K)) :
    φ.dualCotangentIntertwiner x = dualCotangentMap φ x :=
  (rfl)

/-- Conjugation by an arbitrary base point preserves the tangent space of the kernel. -/
theorem ker_dualCotangentMap_le_comap (g : WithConv (K →ₐ[R] R)) :
    LinearMap.ker (dualCotangentMap φ) ≤ (LinearMap.ker (dualCotangentMap φ)).comap
      (Comodule.basePointsRepresentation (H := K) _ g) := by
  intro x hx
  exact φ.dualCotangentIntertwiner.ker.apply_mem_toSubmodule g hx

end BialgHom
