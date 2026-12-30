/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Ideal.IntegralClosure.LinearBound
import TauCeti.RingTheory.ReesAlgebra.IntegralClosure
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Local rings with reduced and with non-reduced completion

Rees's theorem relates the reducedness of the completion of a Noetherian local ring `R` to linear
bounds `(I ^ (n + k))‾ ≤ I ^ n` on the integral closures of the powers of ideals. The simplest
ideal is `I = 0`. Its integral closure is the nilradical, so there is such a bound for `I = 0`
exactly when `R` is reduced. For the dual numbers `R = k[ε]` over a field the completion is not
reduced, there is no bound for the zero ideal, and the integral closure of the Rees algebra
`R[0t] = R` in `R[t]` is not a finite `R`-module, as it contains all `ε t ^ n`.

On the other side, regular local rings, and in particular fields, have reduced completion.
-/

open IsLocalRing Polynomial
open scoped DualNumber

section DualNumber

variable (k : Type*) [Field k]

-- The completion of the dual numbers is not reduced.
example : ¬ IsReduced (AdicCompletion (maximalIdeal k[ε]) k[ε]) := fun _ ↦
  DualNumber.not_isReduced <| isReduced_of_injective _
    (FaithfulSMul.algebraMap_injective k[ε] (AdicCompletion (maximalIdeal k[ε]) k[ε]))

-- There is no linear bound for the zero ideal of the dual numbers.
example : ¬ ∃ m, ∀ n, ((⊥ : Ideal k[ε]) ^ (n + m)).integralClosure ≤ ⊥ ^ n :=
  Ideal.exists_forall_integralClosure_bot_pow_add_le_iff.not.mpr DualNumber.not_isReduced

-- The integral closure of the Rees algebra of the zero ideal of the dual numbers is not finite.
example : ¬ Module.Finite (reesAlgebra (⊥ : Ideal k[ε]))
    (integralClosure (reesAlgebra (⊥ : Ideal k[ε])) k[ε][X]) :=
  ((Ideal.tfae_finite_integralClosure_reesAlgebra _).out 1 2).not.mpr <|
    Ideal.exists_forall_integralClosure_bot_pow_add_le_iff.not.mpr DualNumber.not_isReduced

end DualNumber

-- A regular local ring has reduced completion.
example {R : Type*} [CommRing R] [IsRegularLocalRing R] :
    IsReduced (AdicCompletion (maximalIdeal R) R) :=
  have := TauCeti.IsRegularLocalRing.isDomain (R := AdicCompletion (maximalIdeal R) R)
  inferInstance

-- For a field `k` and the zero ideal, whose radical is the maximal ideal, `1` gives a linear bound.
example (k : Type*) [Field k] : (⊥ : Ideal k).radical = maximalIdeal k ∧
    ∀ n, ((⊥ : Ideal k) ^ (n + 1)).integralClosure ≤ ⊥ ^ n := by
  simp [IsLocalRing.maximalIdeal_eq_bot]
