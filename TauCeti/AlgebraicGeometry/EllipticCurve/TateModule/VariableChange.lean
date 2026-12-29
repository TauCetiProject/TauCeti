/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois

/-!
# The Tate module under a change of variables

Let `W` be a Weierstrass curve over a commutative ring `F`, let `K` be a field over `F` and let `C`
be a change of variables over `F`. The isomorphism `(C • W)(K) ≃ W(K)` induced by `C`
(`WeierstrassCurve.pointEquivVariableChange`) gives an isomorphism of Tate modules
`T_ℓ (C • W) ≃ T_ℓ W`. Let now `F` be a field. As `C` has its coefficients in `F`, this isomorphism
commutes with `Gal(K/F)`. So the `ℓ`-adic Galois representation depends only on the isomorphism
class of the curve over `F`, and in particular may be computed on a minimal equation.

The formal model for this file is
`TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.TateModule`, which gives the same
construction for the isomorphism of points of a quadratic twist.

## Main definitions

* `WeierstrassCurve.tateModuleVariableChangeEquiv`: the isomorphism `T_ℓ (C • W) ≃ T_ℓ W`.
* `WeierstrassCurve.tateModuleVariableChangeRepresentationEquiv`: the same isomorphism, as an
  equivalence of `ℓ`-adic Galois representations.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and III.7.
-/

public section

noncomputable section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

section BaseRing

variable {F : Type*} (K : Type*) [CommRing F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) (C : VariableChange F) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The isomorphism `T_ℓ (C • W) ≃ T_ℓ W` of Tate modules over `K` induced by a change of
variables `C` over `F`. -/
def tateModuleVariableChangeEquiv :
    TateModule ℓ ((C • W)⁄K).toAffine.Point ≃ₗ[ℤ_[ℓ]] TateModule ℓ (W⁄K).toAffine.Point :=
  TateModule.mapLinearEquiv (W.pointEquivVariableChange K C)

/-- On each torsion level, `tateModuleVariableChangeEquiv` is the change of variables on
points. -/
@[simp]
theorem coe_proj_tateModuleVariableChangeEquiv
    (x : TateModule ℓ ((C • W)⁄K).toAffine.Point) (n : ℕ) :
    (TateModule.proj n (W.tateModuleVariableChangeEquiv K C ℓ x) : (W⁄K).toAffine.Point) =
      W.pointEquivVariableChange K C (TateModule.proj n x) := by
  simp [tateModuleVariableChangeEquiv]

/-- On each torsion level, the inverse of `tateModuleVariableChangeEquiv` is the inverse change
of variables on points. -/
@[simp]
theorem coe_proj_tateModuleVariableChangeEquiv_symm
    (x : TateModule ℓ (W⁄K).toAffine.Point) (n : ℕ) :
    (TateModule.proj n ((W.tateModuleVariableChangeEquiv K C ℓ).symm x) :
      ((C • W)⁄K).toAffine.Point) =
        (W.pointEquivVariableChange K C).symm (TateModule.proj n x) := by
  simp [tateModuleVariableChangeEquiv]

end BaseRing

section Representation

variable {F : Type*} (K : Type*) [Field F] [Field K] [DecidableEq K] [Algebra F K]
  (W : WeierstrassCurve F) (C : VariableChange F) (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The `ℓ`-adic Galois representation is invariant under a change of variables over the base
field.** -/
def tateModuleVariableChangeRepresentationEquiv :
    Representation.Equiv ((C • W).tateModuleGaloisRepresentation (K := K) ℓ)
      (W.tateModuleGaloisRepresentation ℓ) :=
  .mk (W.tateModuleVariableChangeEquiv K C ℓ) fun σ ↦ LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tateModuleVariableChangeEquiv,
      TateModule.mapLinearEquiv_apply, tateModuleGaloisRepresentation_apply]
    exact TateModule.map_commSq (fun P ↦ (W.map_pointEquivVariableChange K C σ.toAlgHom P).symm) x

/-- The equivalence of representations has `tateModuleVariableChangeEquiv` as its underlying
map. -/
@[simp]
theorem tateModuleVariableChangeRepresentationEquiv_apply
    (x : TateModule ℓ ((C • W)⁄K).toAffine.Point) :
    W.tateModuleVariableChangeRepresentationEquiv K C ℓ x =
      W.tateModuleVariableChangeEquiv K C ℓ x :=
  (rfl)

end Representation

end WeierstrassCurve
