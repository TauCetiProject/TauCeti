/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Polynomial evaluation modules

`LinearMap.conj_aeval` identifies evaluation at an endomorphism with scalar multiplication
on its associated polynomial module.
-/

public section

open Module Polynomial

namespace LinearMap

/-- Transporting evaluation of `p` at `f` along `AEval'.of f` gives scalar multiplication
by `p` on `AEval' f`. -/
@[simp]
theorem conj_aeval {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (p : R[X]) :
    (AEval'.of f).conj (aeval f p) = Algebra.lsmul R R (AEval' f) p := by
  apply LinearMap.ext
  intro x
  simp only [LinearEquiv.conj_apply_apply, Algebra.lsmul_coe]
  rw [← Module.End.smul_def (aeval f p), AEval.of_aeval_smul, LinearEquiv.apply_symm_apply]

end LinearMap
