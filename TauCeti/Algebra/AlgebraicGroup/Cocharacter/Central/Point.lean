/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Testing centrality of a cocharacter on its values

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a commutative ring `R`, and
let `A` be a domain containing `R` with infinitely many units. If the coordinate algebra `H` is a
torsion-free `R`-module, for instance if it is flat or if `R` is a field, then `λ` is central
exactly when its values `λ(z)` at the units `z` of `A` are central. Here a point is central if it
commutes with the points over every algebra (`TauCeti.HopfAlgebra.IsCentralPoint`).

One direction holds over every commutative ring, and for values in every algebra.

## Main results

* `TauCeti.HopfAlgebra.IsCentralPoint.pointsHom`: the values of a central cocharacter are central.
* `BialgHom.isCentralPoint_iff_forall_isCentralPoint_pointsHom`: a cocharacter of an affine group
  over `R` with torsion-free coordinate algebra is central exactly when all its values in a domain
  containing `R` with infinitely many units are.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- The values of a central cocharacter are central, over every algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom {A : Type*} [CommRing A] [Algebra R A]
    {l : H →ₐc[R] LaurentPolynomial R} (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))
    (z : Aˣ) : HopfAlgebra.IsCentralPoint (Cocharacter.pointsHom A l z) :=
  pointsHom_eq_mapValue_laurentEval l z ▸ hl.mapValue _

/-- **A cocharacter is central exactly when its values are central**, if the values are taken in a
domain `A` which contains the base ring and has infinitely many units, and the coordinate algebra is
a torsion-free module over the base ring, for instance a flat one. Over an infinite field one can
take `A` to be the field itself. Here a central point commutes with the points over every algebra.
-/
theorem isCentralPoint_iff_forall_isCentralPoint_pointsHom {A : Type*} [CommRing A]
    [NoZeroDivisors A] [Infinite Aˣ] [Algebra R A] [Module.IsTorsionFree R H]
    (hA : Function.Injective (algebraMap R A)) {l : H →ₐc[R] LaurentPolynomial R} :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) ↔
      ∀ z : Aˣ, HopfAlgebra.IsCentralPoint (pointsHom A l z) := by
  refine ⟨fun h ↦ h.pointsHom, fun h ↦ ?_⟩
  rw [HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq]
  refine fun x ↦ eq_of_forall_rTensor_laurentEval_eq hA fun z ↦ ?_
  have hz := (HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq _).mp (h z) x
  simpa only [pointsHom_eq_mapValue_laurentEval, AlgHom.mapValue_apply, ofConv_toConv,
    ← AlgHom.rTensor_toLinearMap_apply, AlgHom.comp_toLinearMap,
    LinearMap.rTensor_comp_apply] using hz

end BialgHom
