/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Group
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The unit group of a commutative algebra is a Weil restriction

Let `B` be a commutative algebra over a commutative ring `R` which is finite and free as a
module. The unit group of `B` and the Weil restriction `Res_{B/R} 𝔾ₘ` both represent the functor
`S ↦ (B ⊗[R] S)ˣ` on commutative `R`-algebras. This file gives the isomorphism of their coordinate
Hopf algebras.

## Main definitions

* `TauCeti.UnitGroup.coordinateHopfAlgebraIsoWeilRestriction`: the isomorphism.

## Main results

* `TauCeti.UnitGroup.pointsMulEquiv_comp_coordinateHopfAlgebraIsoWeilRestriction_hom` and
  `TauCeti.UnitGroup.multiplicativeGroupPoints_comp_coordinateHopfAlgebraIsoWeilRestriction_inv`:
  corresponding points have the same unit of `B ⊗[R] S`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

noncomputable section

open CategoryTheory TauCeti.Algebra.WeilRestriction WithConv
open scoped LaurentPolynomial TensorProduct

namespace TauCeti.UnitGroup

universe u

variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] [Module.Finite R B]
  [Module.Free R B]

private theorem points_naturality {S T : CommAlgCat.{u} R} (g : S ⟶ T)
    (x : WithConv (Algebra.WeilRestriction R B B[T;T⁻¹] →ₐ[R] S))
    (y : WithConv (coordinateHopfAlgebra R B →ₐ[R] S))
    (h : multiplicativeGroupPoints R B S x = pointsMulEquiv R B S y) :
    multiplicativeGroupPoints R B T (AlgHom.mapValue g.hom x) =
      pointsMulEquiv R B T (AlgHom.mapValue g.hom y) := by
  rw [AlgHom.mapValue_apply, multiplicativeGroupPoints_naturality, h, pointsMulEquiv_mapValue]
  exact Units.ext (Algebra.TensorProduct.map_id_left_restrictScalars_apply B _ _)

/-- **The unit group of a commutative algebra `B` is the Weil restriction `Res_{B/R} 𝔾ₘ`.** The
isomorphism matches the points with the same unit of `B ⊗[R] S`. -/
def coordinateHopfAlgebraIsoWeilRestriction :
    coordinateHopfAlgebra R B ≅ .of R (Algebra.WeilRestriction R B B[T;T⁻¹]) :=
  CommHopfAlgCat.isoOfPoints (fun S ↦ (B ⊗[R] S)ˣ) (fun S ↦ multiplicativeGroupPoints R B S)
    (fun S ↦ pointsMulEquiv R B S) fun g x y ↦ points_naturality R B g x y

variable {R B} {S : Type u} [CommRing S] [Algebra R S]

/-- Precomposition with `coordinateHopfAlgebraIsoWeilRestriction` preserves the unit of a point. -/
@[simp]
theorem pointsMulEquiv_comp_coordinateHopfAlgebraIsoWeilRestriction_hom
    (x : WithConv (Algebra.WeilRestriction R B B[T;T⁻¹] →ₐ[R] S)) :
    pointsMulEquiv R B S (toConv (x.ofConv.comp
      (coordinateHopfAlgebraIsoWeilRestriction R B).hom.hom.toAlgHom)) =
        multiplicativeGroupPoints R B S x := by
  rw [coordinateHopfAlgebraIsoWeilRestriction]
  -- `exact` unfolds the bundled algebra `CommAlgCat.of R S` to `S` with its algebra structure.
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom_self
    (H := .of R (Algebra.WeilRestriction R B B[T;T⁻¹])) (fun S ↦ (B ⊗[R] S)ˣ)
    (fun S ↦ multiplicativeGroupPoints R B S) (fun S ↦ pointsMulEquiv R B S)
    (fun g x y ↦ points_naturality R B g x y) (.of R S) x

/-- Precomposition with the inverse of `coordinateHopfAlgebraIsoWeilRestriction` preserves the unit
of a point. -/
@[simp]
theorem multiplicativeGroupPoints_comp_coordinateHopfAlgebraIsoWeilRestriction_inv
    (y : WithConv (coordinateHopfAlgebra R B →ₐ[R] S)) :
    multiplicativeGroupPoints R B S (toConv (y.ofConv.comp
      (coordinateHopfAlgebraIsoWeilRestriction R B).inv.hom.toAlgHom)) =
        pointsMulEquiv R B S y := by
  rw [coordinateHopfAlgebraIsoWeilRestriction]
  -- `exact` unfolds the bundled algebra `CommAlgCat.of R S` to `S` with its algebra structure.
  exact CommHopfAlgCat.apply_comp_isoOfPoints_inv_self
    (H := .of R (Algebra.WeilRestriction R B B[T;T⁻¹])) (fun S ↦ (B ⊗[R] S)ˣ)
    (fun S ↦ multiplicativeGroupPoints R B S) (fun S ↦ pointsMulEquiv R B S)
    (fun g x y ↦ points_naturality R B g x y) (.of R S) y

end TauCeti.UnitGroup
