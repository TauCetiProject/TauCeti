/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule

/-!
# Quotients of relative Hopf modules

Let `A` be a comodule algebra over a bialgebra `H`. A quotient of a relative Hopf module by an
equivariant `A`-linear map is again a relative Hopf module.

`TauCeti.Comodule.ofSurjective` constructs the comodule structure on a quotient.

## Main results

* `TauCeti.IsRelativeHopfModule.of_surjective`: the compatibility of the action and the coaction
  passes to the quotient.
-/

public section

open scoped TensorProduct

namespace TauCeti

open Comodule (coact)

/-- Let `r : N → P` be a surjective `A`-linear map that commutes with the coactions. If `N` is a
relative Hopf module, then `P` is a relative Hopf module. -/
theorem IsRelativeHopfModule.of_surjective {R H A N P : Type*} [CommSemiring R] [Semiring H]
    [Bialgebra R H] [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
    [IsRelativeHopfModule R H A N]
    [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [Comodule R H P]
    (r : N →ₗ[A] P) (hr : Function.Surjective r)
    (h : ∀ n, coact (R := R) (C := H) (r n) = (r.restrictScalars R).rTensor H (coact n)) :
    IsRelativeHopfModule R H A P where
  coact_smul a p := by
    obtain ⟨n, rfl⟩ := hr p
    rw [Comodule.tensorCoact_tmul, rTensor_lsmul_tensorCombine_tmul, ← map_smul, h, h,
      coact_smul_eq_tensorSMul]
    induction coact (R := R) (C := H) a with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul b x =>
      induction coact (R := R) (C := H) n with
      | add y z hy hz => simp only [map_add, hy, hz]
      | tmul n y => simp

end TauCeti
