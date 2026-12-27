/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.FixedField
public import TauCeti.FieldTheory.FunctionField.TameKernel.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Finrank
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Genus
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent for the tame kernel of an elliptic curve

Let `W` be a Weierstrass curve over a field `k` and let `k' / k` be a finite Galois extension with
group `G`. The group `G` acts on the function field `k'(W)` through the coefficients, hence on
`K₂ᴹ(k'(W))`, and this action preserves the tame kernel of `k'(W) / k'`. After inverting
`|G| = [k' : k]`, restriction identifies the tame kernel of `k(W) / k` with the invariants of `G` in
the tame kernel of `k'(W) / k'`. For an elliptic curve the same holds modulo torsion and the image
of `K₂ᴹ` of the constants.

In particular an invariant class of the tame kernel of `k'(W) / k'`, for instance one constructed
from torsion points of `W` that are not defined over `k`, comes from the tame kernel of `k(W) / k`
after tensoring with a ring in which `[k' : k]` is invertible, such as `ℚ`. Integrally, `[k' : k]`
times the class does (`TauCeti.tameKernel.finrank_nsmul_mem_range_restriction`).

Both statements are the specialization to `k'(W) = k(W) · k'` of the descent theorems for constant
extensions of function fields in `TauCeti.FieldTheory.FunctionField.TameKernel.GaloisDescent`.
There the inverse isomorphisms are also described: they are the transfer divided by the degree
(`TauCeti.tameKernel.finrank_nsmul_galoisDescent_symm_apply`,
`TauCeti.tameKernel.finrank_nsmul_quotientGaloisDescent_symm_apply`).

## Main definitions

* `WeierstrassCurve.tameKernelGaloisRepresentation`,
  `WeierstrassCurve.tameKernelQuotientGaloisRepresentation`: the action of `Gal(k'/k)` on the tame
  kernel of `k'(W) / k'`, and on its quotient by constants and torsion.
* `WeierstrassCurve.tameKernelGaloisDescent`,
  `WeierstrassCurve.tameKernelQuotientGaloisDescent`: the descent isomorphisms.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise IV.6.13, for descent up to `|G|`-torsion by transfer.
* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Remark 4.14, for rational descent of tame kernels.
* S. Bloch, *Algebraic K-theory and zeta functions of elliptic curves*, Proceedings of the
  International Congress of Mathematicians, Helsinki, 1978, vol. 2, 511–515, for the classes over
  the field of definition of the torsion points.
-/

public section

open TauCeti Module

open scoped TensorProduct WeierstrassCurve

universe u

namespace WeierstrassCurve

attribute [local instance] functionFieldBaseChangeAlgebra
  isScalarTower_functionFieldBaseChangeAlgebra finiteDimensional_functionFieldBaseChange
  isGalois_functionFieldBaseChange

variable {k : Type u} (k' : Type u) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
  [IsGalois k k'] (W : WeierstrassCurve k)

/-- **The Galois action on the tame kernel of `k'(W) / k'`** through the coefficients. -/
noncomputable def tameKernelGaloisRepresentation :
    Representation ℤ (k' ≃ₐ[k] k') (tameKernel k' (W⁄k').toAffine.FunctionField) :=
  (tameKernel.galoisRepresentation k k' W.toAffine.FunctionField
    (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom

/-- **The Galois action on the tame kernel of `k'(W) / k'` modulo constants and torsion.** -/
noncomputable def tameKernelQuotientGaloisRepresentation :
    Representation ℤ (k' ≃ₐ[k] k') (tameKernel k' (W⁄k').toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) :=
  (tameKernel.quotientGaloisRepresentation k k' W.toAffine.FunctionField
    (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom

variable {k'} in
/-- An element of `Gal(k'/k)` acts on the tame kernel through its action on the coefficients of
functions. -/
@[simp]
theorem coe_tameKernelGaloisRepresentation_apply (σ : k' ≃ₐ[k] k')
    (x : tameKernel k' (W⁄k').toAffine.FunctionField) :
    (tameKernelGaloisRepresentation k' W σ x : MilnorK.degree (W⁄k').toAffine.FunctionField 2) =
      MilnorK.degreeMap (functionFieldGaloisAction W σ :
        (W⁄k').toAffine.FunctionField →+* (W⁄k').toAffine.FunctionField) 2 x :=
  (tameKernel.coe_galoisRepresentation_apply k k' (functionFieldGaloisEquiv W σ) x).trans <|
    congrArg (MilnorK.degreeMap · 2 x.val) <|
      RingHom.ext fun z ↦ functionFieldGaloisEquiv_apply W σ z

variable {k'} in
/-- The action modulo constants and torsion is induced by the action on the tame kernel. -/
@[simp]
theorem tameKernelQuotientGaloisRepresentation_mk (σ : k' ≃ₐ[k] k')
    (x : tameKernel k' (W⁄k').toAffine.FunctionField) :
    tameKernelQuotientGaloisRepresentation k' W σ (x : tameKernel k' (W⁄k').toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) =
        (tameKernelGaloisRepresentation k' W σ x : tameKernel k' (W⁄k').toAffine.FunctionField ⧸
          tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) :=
  tameKernel.quotientGaloisRepresentation_mk k k' (functionFieldGaloisEquiv W σ) x

variable (R : Type*) [CommRing R] (hR : IsUnit (finrank k k' : R))

/-- **Galois descent for the tame kernel of a Weierstrass curve.** Let `k' / k` be a finite Galois
extension and let `R` be a ring in which `[k' : k]` is invertible. Then restriction is an
isomorphism from `R ⊗ tameKernel k k(W)` onto the Galois invariants of
`R ⊗ tameKernel k' k'(W)`. -/
noncomputable def tameKernelGaloisDescent :
    R ⊗[ℤ] tameKernel k W.toAffine.FunctionField ≃ₗ[R]
      ((tameKernelGaloisRepresentation k' W).baseChange R).invariants :=
  (tameKernel.galoisDescent k k' W.toAffine.FunctionField (W⁄k').toAffine.FunctionField
    (W⁄k').toAffine.isFunctionField
    (Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k)
      (constantCompositum_functionField_eq_top k' W)) R
    (by rwa [finrank_functionFieldBaseChange])).trans <|
      .ofEq _ _ <| by
        rw [tameKernelGaloisRepresentation, Representation.baseChange_comp,
          Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

/-- `WeierstrassCurve.tameKernelGaloisDescent` is the base change of restriction. -/
@[simp]
theorem coe_tameKernelGaloisDescent_apply
    (x : R ⊗[ℤ] tameKernel k W.toAffine.FunctionField) :
    (tameKernelGaloisDescent k' W R hR x :
      R ⊗[ℤ] tameKernel k' (W⁄k').toAffine.FunctionField) =
        (tameKernel.restriction k k' W.toAffine.FunctionField
          (W⁄k').toAffine.FunctionField).baseChange R x :=
  tameKernel.coe_galoisDescent_apply ..

/-- **Galois descent for the tame kernel of an elliptic curve modulo constants and torsion.** Let
`k' / k` be a finite Galois extension and let `R` be a ring in which `[k' : k]` is invertible. Then
restriction is an isomorphism from `R ⊗ (tameKernel k k(W) ⧸ constants and torsion)` onto the Galois
invariants of `R ⊗ (tameKernel k' k'(W) ⧸ constants and torsion)`. -/
noncomputable def tameKernelQuotientGaloisDescent [W.IsElliptic] :
    R ⊗[ℤ] (tameKernel k W.toAffine.FunctionField ⧸
        tameKernel.constantsSupTorsion k W.toAffine.FunctionField) ≃ₗ[R]
      ((tameKernelQuotientGaloisRepresentation k' W).baseChange R).invariants :=
  (tameKernel.quotientGaloisDescent W.toAffine.FunctionField (W⁄k').toAffine.FunctionField
    W.toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField
    (constantCompositum_functionField_eq_top k' W) R
    (by rwa [finrank_functionFieldBaseChange])).trans <|
      .ofEq _ _ <| by
        rw [tameKernelQuotientGaloisRepresentation, Representation.baseChange_comp,
          Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

/-- `WeierstrassCurve.tameKernelQuotientGaloisDescent` is the base change of restriction. -/
@[simp]
theorem coe_tameKernelQuotientGaloisDescent_apply [W.IsElliptic]
    (x : R ⊗[ℤ] (tameKernel k W.toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k W.toAffine.FunctionField)) :
    (tameKernelQuotientGaloisDescent k' W R hR x :
      R ⊗[ℤ] (tameKernel k' (W⁄k').toAffine.FunctionField ⧸
        tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField)) =
          (tameKernel.quotientRestriction k k' W.toAffine.FunctionField
            (W⁄k').toAffine.FunctionField).baseChange R x :=
  tameKernel.coe_quotientGaloisDescent_apply ..

end WeierstrassCurve
