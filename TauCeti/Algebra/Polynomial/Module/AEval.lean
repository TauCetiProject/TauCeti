/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Polynomial evaluation modules

`Module.AEval.conj_aeval_eq_lsmul` transports the action of a polynomial evaluation to
scalar multiplication on the associated polynomial module using `Module.AEval.of_aeval_smul`.
-/

public section

open Module Polynomial

namespace Module.AEval

/-- Transporting the action of `aeval a p` along `AEval.of R M a` gives scalar multiplication
by `p` on `AEval R M a`. -/
@[simp]
theorem conj_aeval_eq_lsmul {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
    (a : A) (p : R[X]) :
    (AEval.of R M a).conj (Algebra.lsmul R R M (aeval a p)) =
      Algebra.lsmul R R (AEval R M a) p := by
  ext x
  rw [LinearEquiv.conj_apply_apply, Algebra.lsmul_coe, Algebra.lsmul_coe,
    AEval.of_aeval_smul, LinearEquiv.apply_symm_apply]

end Module.AEval
