/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent

/-!
# The tangent space of a split maximal torus

Let `T` be a split maximal torus of rank `r` of an affine group `G` of finite type over a
commutative ring. The differential of the closed immersion `T → G` is injective, and its image in
the tangent space of `G` at the identity is free of rank `r`, in every characteristic.

## Main results

* `TauCeti.SplitMaximalTorus.free_range_dualCotangentMap_coordinateMap` and
  `TauCeti.SplitMaximalTorus.finite_range_dualCotangentMap_coordinateMap`: `Lie T` is finite free.
* `TauCeti.SplitMaximalTorus.finrank_range_dualCotangentMap_coordinateMap`: `Lie T` has rank `r`.
-/

public section

universe u

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  (T : SplitMaximalTorus R H r)

/-- Coordinates on the Lie algebra of a split maximal torus. -/
private noncomputable def rangeEquiv :
    (ULift.{u} (Fin r) → R) ≃ₗ[R]
      LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom) :=
  (SplitTorus.tangentLinearEquiv (R := R) (B := R)).symm ≪≫ₗ
    (Derivation.cotangentLinearEquiv (R := R) (B := R)).symm ≪≫ₗ
      LinearEquiv.ofInjective _
        (T.coordinateMap.hom.dualCotangentMap_injective_of_surjective T.surjective)

/-- The Lie algebra of a split maximal torus is a free module. -/
instance free_range_dualCotangentMap_coordinateMap :
    Module.Free R (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)) :=
  .of_equiv T.rangeEquiv

/-- The Lie algebra of a split maximal torus is a finite module. -/
instance finite_range_dualCotangentMap_coordinateMap :
    Module.Finite R (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)) :=
  .equiv T.rangeEquiv

/-- **The Lie algebra of a split maximal torus of rank `r` has rank `r`.** -/
theorem finrank_range_dualCotangentMap_coordinateMap [Nontrivial R] :
    Module.finrank R (LinearMap.range (Derivation.dualCotangentMap T.coordinateMap.hom)) = r := by
  rw [← T.rangeEquiv.finrank_eq, Module.finrank_pi, Fintype.card_ulift, Fintype.card_fin]

end TauCeti.SplitMaximalTorus
