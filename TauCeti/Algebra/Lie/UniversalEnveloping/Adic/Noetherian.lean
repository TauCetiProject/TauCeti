/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Adic.Completion
public import Mathlib.RingTheory.TensorProduct.Basic

import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Noetherian.Opposite
import TauCeti.RingTheory.AdicCompletion.Filtered
import TauCeti.RingTheory.Noetherian.Localization

/-!
# Completed enveloping algebras are Noetherian

Let `R` be a commutative Noetherian ring, `I` an ideal of `R` and `L` an `R`-Lie algebra that is
finite as an `R`-module. The integral completed enveloping algebra
`Û(L) = I.envelopingAdicCompletion L` is left and right Noetherian, and so is its localization
`Û(L)_K = K ⊗[R] Û(L)` for every localization `K` of `R`.

For a complete discrete valuation ring `R` with uniformiser `π` and fraction field `K`, and
`I = (π)`, these are the `π`-adically completed enveloping algebra of a Lie lattice and the
`K`-algebra `Û(L)_K` of Ardakov and Wadsley. The hypotheses pass to every Lie subalgebra of `L`, so
the results cover the deformations `Û(πⁿ L)_K` as well. Neither completeness of `R` nor freeness of
`L` is needed.

## Main results

* `Ideal.instIsNoetherianRingEnvelopingAdicCompletion` and
  `Ideal.instIsNoetherianRingMulOppositeEnvelopingAdicCompletion`: `Û(L)` is left and right
  Noetherian.
* `Ideal.isNoetherianRing_tensorProduct_envelopingAdicCompletion` and
  `Ideal.isNoetherianRing_mulOpposite_tensorProduct_envelopingAdicCompletion`: `K ⊗[R] Û(L)` is
  left and right Noetherian.

## References

* K. Ardakov and S. J. Wadsley, *On irreducible representations of compact p-adic analytic
  groups*, Annals of Mathematics 178 (2013), §3.7 (Corollary) and §3.8.
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Annals of Mathematics
  200 (2024), §4.
-/

public section

open TensorProduct

namespace Ideal

variable {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (L : Type*) [LieRing L]
  [LieAlgebra R L] [Module.Finite R L]

/-- **The integral completed enveloping algebra is left Noetherian**, for a Lie algebra that is
finite as a module over a commutative Noetherian ring. -/
instance instIsNoetherianRingEnvelopingAdicCompletion :
    IsNoetherianRing (I.envelopingAdicCompletion L) :=
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R L ⧸
      I.map (algebraMap R (UniversalEnvelopingAlgebra R L))) :=
    isNoetherianRing_of_surjective _ _ (Quotient.mk _) Quotient.mk_surjective
  I.isNoetherianRing_extendedIdealCompletion I.fg_of_isNoetherianRing

/-- **The integral completed enveloping algebra is right Noetherian**, for a Lie algebra that is
finite as a module over a commutative Noetherian ring. -/
instance instIsNoetherianRingMulOppositeEnvelopingAdicCompletion :
    IsNoetherianRing (I.envelopingAdicCompletion L)ᵐᵒᵖ :=
  have : IsNoetherianRing (UniversalEnvelopingAlgebra R L ⧸
      I.map (algebraMap R (UniversalEnvelopingAlgebra R L)))ᵐᵒᵖ :=
    isNoetherianRing_of_surjective _ _ (RingHom.op (Quotient.mk _))
      (MulOpposite.op_surjective.comp (Quotient.mk_surjective.comp MulOpposite.unop_surjective))
  I.isNoetherianRing_mulOpposite_extendedIdealCompletion I.fg_of_isNoetherianRing

variable (S : Submonoid R) (K : Type*) [CommRing K] [Algebra R K] [IsLocalization S K]

include S

/-- **The completed enveloping algebra `Û(L)_K` is left Noetherian**, for a Lie algebra that is
finite as a module over a commutative Noetherian ring `R` and a localization `K` of `R`. -/
theorem isNoetherianRing_tensorProduct_envelopingAdicCompletion :
    IsNoetherianRing (K ⊗[R] I.envelopingAdicCompletion L) :=
  IsLocalization.isNoetherianRing_tensorProduct S K _

/-- **The completed enveloping algebra `Û(L)_K` is right Noetherian**, for a Lie algebra that is
finite as a module over a commutative Noetherian ring `R` and a localization `K` of `R`. -/
theorem isNoetherianRing_mulOpposite_tensorProduct_envelopingAdicCompletion :
    IsNoetherianRing (K ⊗[R] I.envelopingAdicCompletion L)ᵐᵒᵖ :=
  IsLocalization.isNoetherianRing_mulOpposite_tensorProduct S K _

end Ideal
