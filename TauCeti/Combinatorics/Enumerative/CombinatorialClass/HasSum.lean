/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.Combinatorics.Enumerative.CombinatorialClass.Basic
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# The ordinary generating function as a sum over the objects

The ordinary generating function of a combinatorial class `A` with finite sizes is the sum
`A(x) = ∑_{a ∈ A} x^{size a}` over the objects of `A`, converging coefficientwise. In this form,
algebraic identities between monomials, such as the expansion of a product of factors
`1 + x^{size a}`, translate into identities between generating functions.

## Main results

* `TauCeti.CombinatorialClass.FiniteSizes.hasSum_ogf`: `A(x) = ∑_{a ∈ A} x^{size a}`.

## References

* P. Flajolet, R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  the combinatorial form (8) of the ordinary generating function, p. 19.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace TauCeti

namespace CombinatorialClass

variable {A : CombinatorialClass}

/-- The ordinary generating function of a class with finite sizes is the coefficientwise convergent
sum of `x^{size a}` over the objects `a`. -/
theorem FiniteSizes.hasSum_ogf (R : Type*) [Semiring R] [TopologicalSpace R]
    (hA : A.FiniteSizes) : HasSum (fun a : A.Carrier => (X : R⟦X⟧) ^ A.size a) (A.ogf R) := by
  have h : A.ogf R = PowerSeries.mk fun n => ((hA.finite_setOf_size_eq n).toFinset.card : R) := by
    ext n
    rw [coeff_mk, coeff_ogf, count_def]
    exact congrArg Nat.cast (Nat.card_eq_card_finite_toFinset (hA.finite_setOf_size_eq n))
  rw [h]
  exact hasSum_X_pow_mk_of_finite_fibers hA.finite_setOf_size_eq

end CombinatorialClass

end TauCeti
