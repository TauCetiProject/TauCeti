/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Torsion
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Cotangent

/-!
# The order of a finite locally free group kills its conormal module

Over a local ring `R`, the coordinate Hopf algebra of a finite locally free commutative affine
group scheme `G` is free, and its rank, the order of `G`, kills the conormal module `ω_G`
(`Bialgebra.finrank_smul_cotangentSpace_eq_zero`). So `ω_G` is a torsion module as soon as the
order is a non-zero-divisor of `R`.

## Main results

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isTorsion_cotangentSpaceFunctor_obj`: over a
  local ring, `ω_G` is torsion when the order of `G` is a non-zero-divisor.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

/-- Over a local ring, the conormal module of a group scheme whose order is a non-zero-divisor
of `R` is torsion: the order kills it. -/
theorem isTorsion_cotangentSpaceFunctor_obj {R : Type*} [CommRing R] [IsLocalRing R]
    (G : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R))
    (hG : (Module.finrank R (coordinateHopfAlgebra R G) : R) ∈ nonZeroDivisors R) :
    Module.IsTorsion R ((cotangentSpaceFunctor R).obj (op G)) := by
  have : Module.Free R (coordinateHopfAlgebra R G) := Module.free_of_flat_of_isLocalRing
  intro x
  exact ⟨⟨_, hG⟩, Bialgebra.finrank_smul_cotangentSpace_eq_zero (A := coordinateHopfAlgebra R G) x⟩

end TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat
