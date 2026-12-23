/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Perfect pairings are detected on fibres

Let `p` be a bilinear pairing of a finite module `M` with a finite projective module `N`
over a commutative ring `R`. Then `p` is perfect if and only if, for every prime of `R`, the pairing
of the fibres `κ ⊗[R] M` and `κ ⊗[R] N` over the residue field `κ` is perfect. The module `M` is not
assumed to be projective.

## Main results

* `LinearMap.isPerfPair_iff_forall_residueField`: the criterion.
-/

public section

open scoped TensorProduct
open Module

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Perfectness is fibrewise.** A pairing of a finite module with a finite projective module is
perfect if and only if it is perfect over the residue field of every prime. -/
theorem isPerfPair_iff_forall_residueField [Module.Finite R M] [Module.Finite R N]
    [Projective R N] (p : M →ₗ[R] N →ₗ[R] R) :
    p.IsPerfPair ↔
      ∀ x : PrimeSpectrum R, (p.baseChangePairing x.asIdeal.ResidueField).IsPerfPair := by
  refine ⟨fun _ x => inferInstance, fun h => .of_bijective p ?_⟩
  refine (bijective_iff_forall_bijective_lTensor_residueField p).mpr fun x => ?_
  have hx := (h x).bijective_left
  rw [baseChangePairing_eq_baseChangeEvaluation_comp,
    ← TauCeti.Module.Dual.baseChangeEvaluationEquiv_toLinearMap, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, EquivLike.comp_bijective] at hx
  rwa [← baseChange_eq_lTensor]

end LinearMap
