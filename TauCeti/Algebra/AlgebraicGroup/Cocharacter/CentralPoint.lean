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

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group `G = Spec H` over a domain `R` with infinitely
many units. If the coordinate algebra `H` is a free `R`-module, for instance if `R` is a field, then
`λ` is central exactly when its values `λ(z)` at the units `z` of `R` are central. Here a point is
central if it commutes with the points over every algebra
(`TauCeti.HopfAlgebra.IsCentralPoint`).

One direction holds over every commutative ring, and for values in every algebra.

## Main results

* `TauCeti.HopfAlgebra.IsCentralPoint.pointsHom`: the values of a central cocharacter are central.
* `BialgHom.isCentralPoint_iff_forall_isCentralPoint_pointsHom`: a cocharacter of an affine group
  with free coordinate algebra, over a domain with infinitely many units, is central exactly when
  all its values are.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter
open scoped TensorProduct

namespace BialgHom

variable {R H : Type*} [CommRing R] [CommRing H] [Bialgebra R H]

/-- The value of a cocharacter at a unit `z` is the image of the cocharacter, as a point with values
in `R[T;T⁻¹]`, under the evaluation at `z`. -/
private theorem pointsHom_eq_mapValue_laurentEval {A : Type*} [CommRing A] [Algebra R A]
    (l : H →ₐc[R] LaurentPolynomial R) (z : Aˣ) :
    pointsHom A l z = AlgHom.mapValue (laurentEval (R := R) z) (toConv l.toAlgHom) := by
  rw [pointsHom_apply, mapDomain_apply, AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv]

/-- The values of a central cocharacter are central, over every algebra. -/
theorem _root_.TauCeti.HopfAlgebra.IsCentralPoint.pointsHom {A : Type*} [CommRing A] [Algebra R A]
    {l : H →ₐc[R] LaurentPolynomial R} (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))
    (z : Aˣ) : HopfAlgebra.IsCentralPoint (Cocharacter.pointsHom A l z) :=
  pointsHom_eq_mapValue_laurentEval l z ▸ hl.mapValue _

/-- **A cocharacter is central exactly when its values are central**, if the base ring is a domain
with infinitely many units and the coordinate algebra is a free module over it, for instance over an
infinite field. Here a central point commutes with the points over every algebra. -/
theorem isCentralPoint_iff_forall_isCentralPoint_pointsHom [NoZeroDivisors R] [Infinite Rˣ]
    [Module.Free R H] {l : H →ₐc[R] LaurentPolynomial R} :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) ↔
      ∀ z : Rˣ, HopfAlgebra.IsCentralPoint (pointsHom R l z) := by
  refine ⟨fun h ↦ h.pointsHom, fun h ↦ ?_⟩
  rw [HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq]
  refine fun x ↦ eq_of_forall_rTensor_laurentEval_eq fun z ↦ ?_
  have hz := (HopfAlgebra.isCentralPoint_iff_forall_map_comul_eq _).mp (h z) x
  simpa only [pointsHom_eq_mapValue_laurentEval, AlgHom.mapValue_apply, ofConv_toConv,
    ← AlgHom.rTensor_toLinearMap_apply, AlgHom.comp_toLinearMap,
    LinearMap.rTensor_comp_apply] using hz

end BialgHom
