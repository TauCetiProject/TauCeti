/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.InvVars
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Rational functions in a one-element family of variables

For a field `K` and a type `σ` with exactly one element, the isomorphism
`MvPolynomial.uniqueAlgEquiv` of `MvPolynomial σ K` with `K[X]` induces an isomorphism of
`FractionRing (MvPolynomial σ K)` with the field `RatFunc K` of rational functions in one variable.
This file shows that the substitution of the inverses of the variables, `MvPolynomial.invVars`,
corresponds to the substitution `X ↦ 1 / X`, which is
`TauCeti.RatFunc.branchPointAut K (Equiv.swap 0 2)`. It lets reciprocity statements in several
variables, which use the first substitution, be compared with those in one variable, which use the
second.

## Main results

* `FractionRing.algEquivOfAlgEquiv_uniqueAlgEquiv_invVars`: the comparison of the two substitutions.
-/

public section

namespace FractionRing

open MvPolynomial TauCeti.RatFunc

variable {σ K : Type*} [Unique σ] [Field K]

/-- For one variable, inverting the variables is the substitution `X ↦ 1 / X` of `RatFunc K`, under
the isomorphism of fraction fields induced by `MvPolynomial.uniqueAlgEquiv`. -/
@[simp]
theorem algEquivOfAlgEquiv_uniqueAlgEquiv_invVars (F : FractionRing (MvPolynomial σ K)) :
    (IsFractionRing.algEquivOfAlgEquiv (uniqueAlgEquiv K σ) (invVars F) : RatFunc K) =
      branchPointAut K (Equiv.swap 0 2)
        (IsFractionRing.algEquivOfAlgEquiv (uniqueAlgEquiv K σ) F) := by
  let e : FractionRing (MvPolynomial σ K) ≃ₐ[K] RatFunc K :=
    IsFractionRing.algEquivOfAlgEquiv (uniqueAlgEquiv K σ)
  have h : (e.toAlgHom.comp invVars.toAlgHom).comp (IsScalarTower.toAlgHom K (MvPolynomial σ K) _) =
      ((branchPointAut K (Equiv.swap 0 2)).toAlgHom.comp e.toAlgHom).comp
        (IsScalarTower.toAlgHom K (MvPolynomial σ K) _) :=
    algHom_ext fun i => by simp [e]
  exact congr($(IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial σ K)) h) F)

end FractionRing
