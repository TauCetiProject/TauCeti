/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Galois.ConstantExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.FieldTheory.FunctionField.TameKernel.GaloisDescent
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Galois descent for the tame kernel of an elliptic curve

Let `W` be a Weierstrass curve over a field `k` and let `k' / k` be a finite Galois extension with
group `G`. The group `G` acts on the function field `k'(W)` through the coefficients, hence on
`K₂ᴹ(k'(W))`, and this action preserves the tame kernel of `k'(W) / k'`. After inverting
`|G| = [k' : k]`, restriction identifies the tame kernel of `k(W) / k` with the invariants of `G` in
the tame kernel of `k'(W) / k'`. The same holds modulo torsion and the image of `K₂ᴹ` of the
constants. The main case is that of an elliptic curve, but `W` can be singular.

In particular an invariant class of the tame kernel of `k'(W) / k'`, for instance one constructed
from torsion points of `W` that are not defined over `k`, comes from the tame kernel of `k(W) / k`
after tensoring with a ring in which `[k' : k]` is invertible, such as `ℚ`. Integrally, `[k' : k]`
times the class does (`WeierstrassCurve.finrank_nsmul_mem_range_tameKernelRestriction`).

Both statements are the specialization to `k'(W) = k(W) · k'` of the descent theorems for function
fields in `TauCeti.FieldTheory.FunctionField.TameKernel.GaloisDescent`. All places of `k'(W)` are
unramified over `k(W)`, so the transfer itself preserves tame kernels: it is
`TauCeti.tameKernel.transfer` with the factor `e = 1`. The inverse isomorphisms are the transfer
divided by `[k' : k]`.

## Main definitions

* `WeierstrassCurve.tameKernelGaloisRepresentation`,
  `WeierstrassCurve.tameKernelQuotientGaloisRepresentation`: the action of `Gal(k'/k)` on the tame
  kernel of `k'(W) / k'`, and on its quotient by constants and torsion.
* `WeierstrassCurve.tameKernelGaloisDescent`,
  `WeierstrassCurve.tameKernelQuotientGaloisDescent`: the descent isomorphisms.

## Main results

* `WeierstrassCurve.finrank_nsmul_eq_zero_of_tameKernelRestriction_eq_zero`,
  `WeierstrassCurve.finrank_nsmul_mem_range_tameKernelRestriction`: integrally, the kernel of
  restriction, and its cokernel in the invariants, are killed by `[k' : k]`.
* `WeierstrassCurve.tameKernelTransfer_comp_tameKernelRestriction`,
  `WeierstrassCurve.tameKernelQuotientTransfer_comp_tameKernelQuotientRestriction`: restriction
  followed by transfer is multiplication by `[k' : k]`.
* `WeierstrassCurve.tameKernelRestriction_comp_tameKernelTransfer`,
  `WeierstrassCurve.tameKernelQuotientRestriction_comp_tameKernelQuotientTransfer`: transfer
  followed by restriction is the norm of the action of `Gal(k'/k)`.
* `WeierstrassCurve.finrank_nsmul_tameKernelGaloisDescent_symm_apply`,
  `WeierstrassCurve.finrank_nsmul_tameKernelQuotientGaloisDescent_symm_apply`: the inverse of
  descent is the transfer divided by `[k' : k]`.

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

variable {k : Type u} (k' : Type u) [Field k] [Field k'] [Algebra k k'] (W : WeierstrassCurve k)

section Action

/-- **The Galois action on the tame kernel of `k'(W) / k'`** through the coefficients. -/
noncomputable def tameKernelGaloisRepresentation [Algebra.IsAlgebraic k k'] :
    Representation ℤ (k' ≃ₐ[k] k') (tameKernel k' (W⁄k').toAffine.FunctionField) :=
  (tameKernel.galoisRepresentation k k' W.toAffine.FunctionField
    (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom

/-- **The Galois action on the tame kernel of `k'(W) / k'` modulo constants and torsion.** -/
noncomputable def tameKernelQuotientGaloisRepresentation [Normal k k'] :
    Representation ℤ (k' ≃ₐ[k] k') (tameKernel k' (W⁄k').toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) :=
  (tameKernel.quotientGaloisRepresentation k k' W.toAffine.FunctionField
    (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom

/-- The action of `Gal(k'/k)` on the tame kernel is that of the automorphisms of `k'(W) / k(W)`,
along `WeierstrassCurve.functionFieldGaloisEquiv`. -/
theorem tameKernelGaloisRepresentation_def [Algebra.IsAlgebraic k k'] :
    tameKernelGaloisRepresentation k' W =
      (tameKernel.galoisRepresentation k k' W.toAffine.FunctionField
        (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom :=
  (rfl)

/-- The action of `Gal(k'/k)` on the tame kernel modulo constants and torsion is that of the
automorphisms of `k'(W) / k(W)`, along `WeierstrassCurve.functionFieldGaloisEquiv`. -/
theorem tameKernelQuotientGaloisRepresentation_def [Normal k k'] :
    tameKernelQuotientGaloisRepresentation k' W =
      (tameKernel.quotientGaloisRepresentation k k' W.toAffine.FunctionField
        (W⁄k').toAffine.FunctionField).comp (functionFieldGaloisEquiv W).toMonoidHom :=
  (rfl)

variable {k'} in
/-- An element of `Gal(k'/k)` acts on the tame kernel through its action on the coefficients of
functions. -/
@[simp]
theorem coe_tameKernelGaloisRepresentation_apply [Algebra.IsAlgebraic k k'] (σ : k' ≃ₐ[k] k')
    (x : tameKernel k' (W⁄k').toAffine.FunctionField) :
    (tameKernelGaloisRepresentation k' W σ x : MilnorK.degree (W⁄k').toAffine.FunctionField 2) =
      MilnorK.degreeMap (functionFieldGaloisAction W σ :
        (W⁄k').toAffine.FunctionField →+* (W⁄k').toAffine.FunctionField) 2 x := by
  rw [tameKernelGaloisRepresentation_def, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, tameKernel.coe_galoisRepresentation_apply]
  exact congrArg (MilnorK.degreeMap · 2 x.val) <|
    RingHom.ext fun z ↦ functionFieldGaloisEquiv_apply W σ z

variable {k'} in
/-- The action modulo constants and torsion is induced by the action on the tame kernel. -/
@[simp]
theorem tameKernelQuotientGaloisRepresentation_mk [Normal k k'] (σ : k' ≃ₐ[k] k')
    (x : tameKernel k' (W⁄k').toAffine.FunctionField) :
    tameKernelQuotientGaloisRepresentation k' W σ (x : tameKernel k' (W⁄k').toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) =
        (tameKernelGaloisRepresentation k' W σ x : tameKernel k' (W⁄k').toAffine.FunctionField ⧸
          tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField) := by
  rw [tameKernelQuotientGaloisRepresentation_def, tameKernelGaloisRepresentation_def,
    MonoidHom.comp_apply, MonoidHom.comp_apply, tameKernel.quotientGaloisRepresentation_mk]

/-- The Galois group of `k' / k` has the same invariants in the tame kernel of `k'(W) / k'` as that
of `k'(W) / k(W)`. -/
theorem invariants_tameKernelGaloisRepresentation [Algebra.IsAlgebraic k k'] :
    (tameKernelGaloisRepresentation k' W).invariants =
      (tameKernel.galoisRepresentation k k' W.toAffine.FunctionField
        (W⁄k').toAffine.FunctionField).invariants := by
  rw [tameKernelGaloisRepresentation_def,
    Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

/-- The Galois group of `k' / k` has the same invariants in the tame kernel of `k'(W) / k'` modulo
constants and torsion as that of `k'(W) / k(W)`. -/
theorem invariants_tameKernelQuotientGaloisRepresentation [Normal k k'] :
    (tameKernelQuotientGaloisRepresentation k' W).invariants =
      (tameKernel.quotientGaloisRepresentation k k' W.toAffine.FunctionField
        (W⁄k').toAffine.FunctionField).invariants := by
  rw [tameKernelQuotientGaloisRepresentation_def,
    Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

end Action

variable [FiniteDimensional k k']

variable {W} in
/-- **The kernel of restriction to `k'(W)` is killed by `[k' : k]`** on the tame kernel, for a
finite extension `k' / k`. -/
theorem finrank_nsmul_eq_zero_of_tameKernelRestriction_eq_zero
    {x : tameKernel k W.toAffine.FunctionField}
    (hx : tameKernel.restriction k k' W.toAffine.FunctionField
      (W⁄k').toAffine.FunctionField x = 0) : finrank k k' • x = 0 := by
  rw [← finrank_functionFieldBaseChange k' W]
  exact tameKernel.finrank_nsmul_eq_zero_of_restriction_eq_zero k' hx

variable [IsGalois k k']

variable {k' W} in
/-- **Integral Galois descent for the tame kernel up to the degree**: `[k' : k]` times a Galois
invariant class of the tame kernel of `k'(W) / k'` is the restriction of a class of the tame kernel
of `k(W) / k`. -/
theorem finrank_nsmul_mem_range_tameKernelRestriction
    {y : tameKernel k' (W⁄k').toAffine.FunctionField}
    (hy : y ∈ (tameKernelGaloisRepresentation k' W).invariants) :
    finrank k k' • y ∈ (tameKernel.restriction k k' W.toAffine.FunctionField
      (W⁄k').toAffine.FunctionField).range := by
  rw [← finrank_functionFieldBaseChange k' W, ← one_mul (finrank _ _)]
  exact tameKernel.mul_finrank_nsmul_mem_range_restriction k k' _ _ (W⁄k').toAffine.isFunctionField
    (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd)
    (invariants_tameKernelGaloisRepresentation k' W ▸ hy)

/-- **Restriction followed by transfer** on the tame kernel of `k(W) / k` is multiplication by
`[k' : k]`, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem tameKernelTransfer_comp_tameKernelRestriction {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤) :
    tameKernel.transfer k 1 h (W⁄k').toAffine.isFunctionField
          (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd) ∘ₗ
        tameKernel.restriction k k' W.toAffine.FunctionField (W⁄k').toAffine.FunctionField =
      finrank k k' • LinearMap.id := by
  rw [tameKernel.transfer_comp_restriction, one_mul, finrank_functionFieldBaseChange]

/-- **Transfer followed by restriction** is the norm of the action of `Gal(k'/k)` on the tame kernel
of `k'(W) / k'`, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem tameKernelRestriction_comp_tameKernelTransfer {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤) :
    tameKernel.restriction k k' W.toAffine.FunctionField (W⁄k').toAffine.FunctionField ∘ₗ
        tameKernel.transfer k 1 h (W⁄k').toAffine.isFunctionField
          (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd) =
      (tameKernelGaloisRepresentation k' W).norm := by
  rw [tameKernel.restriction_comp_transfer, one_smul, tameKernelGaloisRepresentation_def,
    MulEquiv.toMonoidHom_eq_coe, Representation.norm_comp_mulEquiv]

/-- **Restriction followed by transfer** modulo constants and torsion is multiplication by
`[k' : k]`, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem tameKernelQuotientTransfer_comp_tameKernelQuotientRestriction
    {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤) :
    tameKernel.quotientTransfer 1 h (W⁄k').toAffine.isFunctionField
          (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd)
          W.toAffine.isIntegrallyClosedIn_functionField ∘ₗ
        tameKernel.quotientRestriction k k' W.toAffine.FunctionField
          (W⁄k').toAffine.FunctionField =
      finrank k k' • LinearMap.id := by
  rw [tameKernel.quotientTransfer_comp_quotientRestriction, one_mul,
    finrank_functionFieldBaseChange]

/-- **Transfer followed by restriction** modulo constants and torsion is the norm of the action of
`Gal(k'/k)`, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem tameKernelQuotientRestriction_comp_tameKernelQuotientTransfer
    {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤) :
    tameKernel.quotientRestriction k k' W.toAffine.FunctionField (W⁄k').toAffine.FunctionField ∘ₗ
        tameKernel.quotientTransfer 1 h (W⁄k').toAffine.isFunctionField
          (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd)
          W.toAffine.isIntegrallyClosedIn_functionField =
      (tameKernelQuotientGaloisRepresentation k' W).norm := by
  rw [tameKernel.quotientRestriction_comp_quotientTransfer, one_smul,
    tameKernelQuotientGaloisRepresentation_def, MulEquiv.toMonoidHom_eq_coe,
    Representation.norm_comp_mulEquiv]

variable (R : Type*) [CommRing R] (hR : IsUnit (finrank k k' : R))

/-- **Galois descent for the tame kernel of a Weierstrass curve.** Let `k' / k` be a finite Galois
extension and let `R` be a ring in which `[k' : k]` is invertible. Then restriction is an
isomorphism from `R ⊗ tameKernel k k(W)` onto the Galois invariants of
`R ⊗ tameKernel k' k'(W)`. -/
noncomputable def tameKernelGaloisDescent :
    R ⊗[ℤ] tameKernel k W.toAffine.FunctionField ≃ₗ[R]
      ((tameKernelGaloisRepresentation k' W).baseChange R).invariants :=
  (tameKernel.galoisDescent k k' W.toAffine.FunctionField (W⁄k').toAffine.FunctionField
    (W⁄k').toAffine.isFunctionField R
    (by rwa [finrank_functionFieldBaseChange])).trans <|
      .ofEq _ _ <| by
        rw [tameKernelGaloisRepresentation_def, Representation.baseChange_comp,
          Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

/-- `WeierstrassCurve.tameKernelGaloisDescent` is the base change of restriction. -/
@[simp]
theorem coe_tameKernelGaloisDescent_apply
    (x : R ⊗[ℤ] tameKernel k W.toAffine.FunctionField) :
    (tameKernelGaloisDescent k' W R hR x :
      R ⊗[ℤ] tameKernel k' (W⁄k').toAffine.FunctionField) =
        (tameKernel.restriction k k' W.toAffine.FunctionField
          (W⁄k').toAffine.FunctionField).baseChange R x := by
  rw [tameKernelGaloisDescent, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    tameKernel.coe_galoisDescent_apply]

/-- **The inverse of `WeierstrassCurve.tameKernelGaloisDescent` is the transfer divided by
`[k' : k]`**, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem finrank_nsmul_tameKernelGaloisDescent_symm_apply {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤)
    (y : ((tameKernelGaloisRepresentation k' W).baseChange R).invariants) :
    finrank k k' • (tameKernelGaloisDescent k' W R hR).symm y =
      (tameKernel.transfer k 1 h (W⁄k').toAffine.isFunctionField
        (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd)).baseChange R
            (y : R ⊗[ℤ] tameKernel k' (W⁄k').toAffine.FunctionField) := by
  rw [← finrank_functionFieldBaseChange k' W, ← one_mul (finrank _ _), tameKernelGaloisDescent,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    tameKernel.mul_finrank_nsmul_galoisDescent_symm_apply h, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply]

/-- **Galois descent for the tame kernel of a Weierstrass curve modulo constants and torsion.** Let
`k' / k` be a finite Galois extension and let `R` be a ring in which `[k' : k]` is invertible. Then
restriction is an isomorphism from `R ⊗ (tameKernel k k(W) ⧸ constants and torsion)` onto the Galois
invariants of `R ⊗ (tameKernel k' k'(W) ⧸ constants and torsion)`. -/
noncomputable def tameKernelQuotientGaloisDescent :
    R ⊗[ℤ] (tameKernel k W.toAffine.FunctionField ⧸
        tameKernel.constantsSupTorsion k W.toAffine.FunctionField) ≃ₗ[R]
      ((tameKernelQuotientGaloisRepresentation k' W).baseChange R).invariants :=
  (tameKernel.quotientGaloisDescent W.toAffine.FunctionField (W⁄k').toAffine.FunctionField
    (W⁄k').toAffine.isFunctionField W.toAffine.isIntegrallyClosedIn_functionField R
    (by rwa [finrank_functionFieldBaseChange])).trans <|
      .ofEq _ _ <| by
        rw [tameKernelQuotientGaloisRepresentation_def, Representation.baseChange_comp,
          Representation.invariants_comp_of_surjective _ _ (functionFieldGaloisEquiv W).surjective]

/-- `WeierstrassCurve.tameKernelQuotientGaloisDescent` is the base change of restriction. -/
@[simp]
theorem coe_tameKernelQuotientGaloisDescent_apply
    (x : R ⊗[ℤ] (tameKernel k W.toAffine.FunctionField ⧸
      tameKernel.constantsSupTorsion k W.toAffine.FunctionField)) :
    (tameKernelQuotientGaloisDescent k' W R hR x :
      R ⊗[ℤ] (tameKernel k' (W⁄k').toAffine.FunctionField ⧸
        tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField)) =
          (tameKernel.quotientRestriction k k' W.toAffine.FunctionField
            (W⁄k').toAffine.FunctionField).baseChange R x := by
  rw [tameKernelQuotientGaloisDescent, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    tameKernel.coe_quotientGaloisDescent_apply]

/-- **The inverse of `WeierstrassCurve.tameKernelQuotientGaloisDescent` is the transfer divided by
`[k' : k]`**, for every list `l` that generates `k'(W)` over `k(W)`. -/
theorem finrank_nsmul_tameKernelQuotientGaloisDescent_symm_apply
    {l : List (W⁄k').toAffine.FunctionField}
    (h : IntermediateField.adjoin W.toAffine.FunctionField {b | b ∈ l} = ⊤)
    (y : ((tameKernelQuotientGaloisRepresentation k' W).baseChange R).invariants) :
    finrank k k' • (tameKernelQuotientGaloisDescent k' W R hR).symm y =
      (tameKernel.quotientTransfer 1 h (W⁄k').toAffine.isFunctionField
        (fun P' ↦ (ramificationIdx_functionFieldBaseChange W P').dvd)
        W.toAffine.isIntegrallyClosedIn_functionField).baseChange R
          (y : R ⊗[ℤ] (tameKernel k' (W⁄k').toAffine.FunctionField ⧸
            tameKernel.constantsSupTorsion k' (W⁄k').toAffine.FunctionField)) := by
  rw [← finrank_functionFieldBaseChange k' W, ← one_mul (finrank _ _),
    tameKernelQuotientGaloisDescent, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    tameKernel.mul_finrank_nsmul_quotientGaloisDescent_symm_apply h, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply]

end WeierstrassCurve
