/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Lattice

/-!
# The endomorphism ring of the curve of a proper ideal

Let `K` be an imaginary quadratic field, oriented by a non-real embedding `σ : K →+* ℂ`, let `O` be
an order of `K` and `I` a proper fractional ideal of `O`, with lattice `σ(I)` and complex elliptic
curve `E_I = ℂ / σ(I)`. Every endomorphism of the Weierstrass curve `E_I` is induced by `z ↦ α z`
for a unique multiplier `α` of `σ(I)` (`PeriodPair.leftOrderEquivHom`), and the multipliers of
`σ(I)` are `σ(O)` (`TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrderEquiv`). So the
endomorphism ring of `E_I` is `O` (`TauCeti.GlobalNumberFields.NumberFieldOrder.orderEquivHom`):
`E_I` has complex multiplication by exactly `O`, and `x ∈ O` acts with degree `|σ x|²`.

## Main definitions

* `TauCeti.GlobalNumberFields.NumberFieldOrder.orderEquivHom`: the ring isomorphism from `O` to the
  endomorphism ring of `E_I`, sending `x` to the endomorphism induced by `z ↦ σ(x) z`.

## Main results

* `TauCeti.GlobalNumberFields.NumberFieldOrder.pointMapHom_orderEquivHom`: on points, it is the
  analytic action `TauCeti.GlobalNumberFields.NumberFieldOrder.orderEndRingHom`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.degree_orderEquivHom`: the endomorphism of `x` has
  degree `|σ x|²`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1.
* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §10.
-/

public noncomputable section

open TauCeti.Isogeny

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K} {σ : K →+* ℂ}
  (hI : O.IsProperFractionalIdeal I) {L : PeriodPair} (hL : (L.lattice : Set ℂ) = σ '' I)

/-- **The endomorphism ring of the curve of a proper ideal is the order.** For a proper fractional
ideal `I` of `O` and a period pair with lattice `σ(I)`, the element `x ∈ O` corresponds to the
endomorphism of `E_I` induced by `z ↦ σ(x) z`. -/
def orderEquivHom :
    O.toSubalgebra ≃+* Hom L.weierstrassCurve.toAffine L.weierstrassCurve.toAffine :=
  (leftOrderEquiv hI hL).toRingEquiv.trans L.leftOrderEquivHom

/-- The endomorphism of `x ∈ O` is the endomorphism of the multiplier `σ x` of `σ(I)`. -/
theorem orderEquivHom_apply (x : O.toSubalgebra) :
    orderEquivHom hI hL x = L.leftOrderEquivHom (leftOrderEquiv hI hL x) :=
  (rfl)

/-- The endomorphism of `x ∈ O` sends `P(z)` to `P(σ(x) z)`. -/
@[simp]
theorem pointMap_orderEquivHom_weierstrassPoint (x : O.toSubalgebra) (z : ℂ) :
    (orderEquivHom hI hL x).pointMap (L.weierstrassPoint z) = L.weierstrassPoint (σ x * z) := by
  rw [orderEquivHom_apply, PeriodPair.pointMap_leftOrderEquivHom_weierstrassPoint,
    coe_leftOrderEquiv]

/-- On points, the endomorphism of `x ∈ O` is the analytic action `orderEndRingHom` of `x`. -/
@[simp]
theorem pointMapHom_orderEquivHom (x : O.toSubalgebra) :
    (orderEquivHom hI hL x).pointMapHom = orderEndRingHom hL x :=
  L.pointHom_ext fun z ↦ by
    rw [Hom.pointMapHom_apply, pointMap_orderEquivHom_weierstrassPoint]
    exact (orderEndRingHom_weierstrassPoint hL x z).symm

/-- The endomorphism of `x ∈ O` has degree `|σ x|²`. -/
theorem degree_orderEquivHom (x : O.toSubalgebra) :
    ((orderEquivHom hI hL x).degree : ℝ) = Complex.normSq (σ x) := by
  rw [orderEquivHom_apply, PeriodPair.degree_leftOrderEquivHom, coe_leftOrderEquiv]

end TauCeti.GlobalNumberFields.NumberFieldOrder
