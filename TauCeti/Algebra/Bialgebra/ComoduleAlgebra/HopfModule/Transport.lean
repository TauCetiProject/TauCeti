/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.Transport

/-!
# Transport of relative Hopf modules along linear equivalences

Let `A` be an `H`-comodule algebra and `N` a relative Hopf module over `A`. An `A`-linear
equivalence `N ≃ₗ[A] N'` carries the coaction of `N` to `N'` (`TauCeti.Comodule.Transport`), and
`N'` with this coaction is a relative Hopf module. This gives new relative Hopf modules on a known
`A`-module.

## Main results

* `TauCeti.IsRelativeHopfModule.rTensor_tensorSMul`: the action of `A ⊗[R] H` on `N ⊗[R] H` commutes
  with the `A`-linear maps in `N`.
* `TauCeti.IsRelativeHopfModule.transport`: the transported comodule structure is compatible with
  the action of `A`.

## References

* M. Takeuchi, *Relative Hopf modules — equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

variable {R H A N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- The action of `A ⊗[R] H` commutes with an `A`-linear map of the modules. -/
theorem rTensor_tensorSMul {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] (f : N →ₗ[A] N') (x : A ⊗[R] H) (y : N ⊗[R] H) :
    (f.restrictScalars R).rTensor H (tensorSMul R H A N x y) =
      tensorSMul R H A N' x ((f.restrictScalars R).rTensor H y) := by
  induction x with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a h =>
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul n h' => simp

variable [ComoduleAlgebra R H A] [Comodule R H N] [IsRelativeHopfModule R H A N]

/-- A comodule structure transported along an `A`-linear equivalence from a relative Hopf module
is again a relative Hopf module. -/
theorem transport {N' : Type*} [AddCommMonoid N'] [Module R N'] [Module A N']
    [IsScalarTower R A N'] (e : N ≃ₗ[A] N') :
    letI : Comodule R H N' := Comodule.Transport (e.restrictScalars R)
    IsRelativeHopfModule R H A N' := by
  let _ : Comodule R H N' := Comodule.Transport (e.restrictScalars R)
  have h (n : N') : Comodule.coact (R := R) (C := H) n =
      (e.toLinearMap.restrictScalars R).rTensor H (Comodule.coact (e.symm n)) :=
    Comodule.transport_coact_apply (e.restrictScalars R) n
  refine ⟨fun a n ↦ ?_⟩
  rw [Comodule.tensorCoact_tmul, rTensor_lsmul_tensorCombine_tmul, h, h, map_smul,
    coact_smul_eq_tensorSMul, rTensor_tensorSMul]

end TauCeti.IsRelativeHopfModule
