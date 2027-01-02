/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.RepresentationTheory.Langlands.LGroup.UnitGroup

/-!
# Checks for the L-group of a unit group

Let `B` be the quaternion algebra `(a, b)` over a field `k` in which `2` is invertible.

* The unit group of `B` is an inner twist of `GL₂`.
* The L-group of the unit group of `B` is `GL₂(K) × W`, whether or not `B` is split.
-/

namespace TauCeti.Langlands.LGroup.UnitGroupChecks

open CategoryTheory GaloisPoints SemidirectProduct
open scoped Quaternion

universe u

variable {k : Type u} [Field k] [Invertible (2 : k)] (a b : kˣ)

/-- The unit group of a quaternion algebra is an inner twist of `GL₂`. -/
example : ∃ e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
      (UnitGroup.coordinateHopfAlgebra k ℍ[k,(a : k),(b : k)]) ≅
    CommHopfAlgCat.baseChange (K := AlgebraicClosure k) (GeneralLinear.coordinateHopfAlgebra k 2),
    IsInnerTwist e :=
  UnitGroup.exists_isInnerTwist_generalLinear Algebra.deg_quaternionAlgebra

/-- The L-group of the unit group of a quaternion algebra is that of `GL₂`, through the pinned
isomorphism of the dual groups for an inner twist `ψ`. -/
example {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {R : Type u} [Field R] [CharZero R]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H]
    {p : Pinning R H 2} {W : Type*} [Group W] [TopologicalSpace W]
    {φ : W →* Field.absoluteGaloisGroup k}
    {D : AbsoluteRootData (.of k (UnitGroup.coordinateHopfAlgebra k ℍ[k,(a : k),(b : k)])) ι X Y}
    {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp φ))
    (K : Type*) [CommRing K] [Algebra R K] [TopologicalSpace K] [IsTopologicalRing K] :
    ∃ (ψ : CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (UnitGroup.coordinateHopfAlgebra k ℍ[k,(a : k),(b : k)]) ≅
        CommHopfAlgCat.baseChange (K := AlgebraicClosure k)
          (GeneralLinear.coordinateHopfAlgebra k 2))
      (e : H ≅ GeneralLinear.coordinateHopfAlgebra R 2)
      (E : LGroup L.coordinate K ≃ₜ* Matrix.GeneralLinearGroup (Fin 2) K × W),
      IsInnerTwist ψ ∧
        N.IsPinnedIso (GeneralLinear.dualRootModel R 1)
          ((GeneralLinear.absoluteRootData k 1).comparison D ψ).flip e ∧
        ∀ x, E x =
          (GeneralLinear.pointsMulEquiv 2 (BialgHom.mapDomain e.inv.hom x.left), x.right) :=
  exists_continuousMulEquiv_generalLinear_of_deg_eq Algebra.deg_quaternionAlgebra L K

end TauCeti.Langlands.LGroup.UnitGroupChecks
