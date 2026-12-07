/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.FractionalIdeal.Projective
import TauCeti.RingTheory.PicardGroup.CardQuot

/-!
# Indices of ideal products away from the conductor

Let `O` be an order in a number field `K`. If a nonzero integral ideal `q` of the maximal order
is coprime to the conductor, its contraction to `O` has the same quotient ring. Multiplication by
this contraction on an invertible fractional ideal of `O` therefore has additive index `q.absNorm`.
For a prime of norm `p`, this supplies the index-`p` inclusion of complex multiplication lattices
used in the modular equation for the two ideal classes.

## Provenance

The formula adapts Xiangmiao Yin’s [formalization for invertible ideals][orders] of
D. A. Cox, *Primes of the Form x² + ny²*, Lemma 11.26, p. 236.

[orders]: https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Orders.lean#L2133-L2179
-/

public section

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

open NumberField

variable {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
  (q : integralIdealsPrimeTo O.conductorModulus)

/-- Multiplication by the contraction of an integral ideal away from the conductor on an
invertible fractional ideal of the order has index equal to the absolute norm. -/
theorem relIndex_mul_contractedIdeal (I : O.invertibleProperFractionalIdeals) :
    ((O.integralIdealsAwayConductorToInvertible (O.integralIdealsAwayConductorEquiv.symm q) * I :
      O.invertibleProperFractionalIdeals) : Submodule O.toSubalgebra K).toAddSubgroup.relIndex
      (I : Submodule O.toSubalgebra K).toAddSubgroup = (q : Ideal (𝓞 K)).absNorm := by
  let J : Ideal O.toRingOfIntegers := O.integralIdealsAwayConductorEquiv.symm q
  let J' := J.map O.toRingOfIntegersEquiv
  have hcop := (O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp q.property).2
  let e : O.toSubalgebra ⧸ J' ≃+* 𝓞 K ⧸ (q : Ideal (𝓞 K)) :=
    (Ideal.quotientEquiv J J' O.toRingOfIntegersEquiv rfl).symm.trans
      ((Ideal.quotEquivOfEq (O.coe_integralIdealsAwayConductorEquiv_symm_apply q)).trans
        (quotientComapEquivOfCoprime (S := O.toRingOfIntegers.toSubring)
          O.conductor_le_toRingOfIntegers hcop))
  let N : Submodule O.toSubalgebra K := I
  have : Module.Invertible O.toSubalgebra N := FractionalIdeal.invertible_units I
  rw [Units.val_mul, O.coe_integralIdealsAwayConductorToInvertible_apply,
    FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_coeIdeal,
    Ideal.absNorm_eq_natCard, ← Nat.card_congr e.toEquiv]
  change (algebraMap _ _ J' * N).toAddSubgroup.relIndex N.toAddSubgroup = _
  rw [← Algebra.smul_def, Submodule.relIndex_smul_of_invertible]

end TauCeti.GlobalNumberFields.NumberFieldOrder
