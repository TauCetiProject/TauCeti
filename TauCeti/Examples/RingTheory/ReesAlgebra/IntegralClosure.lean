/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Ideal.IntegralClosure.AnalyticallyUnramified
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Integral closures of Rees algebras over complete and regular local rings

Complete Noetherian local domains and regular local rings have reduced completion, so the integral
closure of the Rees algebra `R[It]` in `R[t]` is finite over `R[It]` for every ideal `I` of such a
ring `R`. A regular local ring `R` need not be complete, but its completion is again regular and
therefore a domain. In particular the completion is reduced, which is the hypothesis needed to
apply Rees's theorem to `R`.
-/

open IsLocalRing Polynomial

section Complete

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R] [IsAdicComplete (maximalIdeal R) R]

-- A complete local domain is its own completion, which is therefore reduced.
example : IsReduced (AdicCompletion (maximalIdeal R) R) :=
  isReduced_of_injective _ (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm.injective

-- The integral closures of the powers of an ideal are eventually given by a single one of them.
example [IsNoetherianRing R] (I : Ideal R) :
    ∃ k, ∀ n, (I ^ (n + k)).integralClosure = I ^ n * (I ^ k).integralClosure :=
  I.exists_forall_integralClosure_pow_add_eq_of_isAdicComplete

end Complete

-- The integral closure of a Rees algebra over a regular local ring is finite.
example {R : Type*} [CommRing R] [IsRegularLocalRing R] (I : Ideal R) :
    Module.Finite (reesAlgebra I) (integralClosure (reesAlgebra I) R[X]) :=
  have := TauCeti.IsRegularLocalRing.isDomain (R := AdicCompletion (maximalIdeal R) R)
  I.finite_integralClosure_reesAlgebra_of_isReduced_adicCompletion
