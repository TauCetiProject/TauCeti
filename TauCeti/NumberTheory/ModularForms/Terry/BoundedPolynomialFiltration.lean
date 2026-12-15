/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.Filtration
public import Mathlib.Basic.Complex.Basic

/-!
# Vector-valued bounded polynomial endpoints

The reusable bounded Finsupp and polynomial-module filtration lives in the
linear-algebra and polynomial hierarchies. This file records the endpoint
dimension and zero-coordinate consequences used by modular forms.
-/

public noncomputable section

namespace TauCeti.VectorValuedModularForm

/-- For `d`-component coefficients, the bounded stage has dimension `d * (N + 1)`. -/
theorem finrank_boundedVectorPolynomialModule (d N : ℕ) :
    Module.finrank ℂ (PolynomialModule.boundedSubmodule ℂ N (Fin d → ℂ)) = d * (N + 1) := by
  rw [PolynomialModule.finrank_boundedSubmodule]
  simp

/-- With no coefficient coordinates, the bounded polynomial module is the zero submodule. -/
theorem boundedVectorPolynomialModule_zero_dim (N : ℕ) :
    PolynomialModule.boundedSubmodule ℂ N (Fin 0 → ℂ) = ⊥ :=
  PolynomialModule.boundedSubmodule_eq_bot_of_subsingleton N

end TauCeti.VectorValuedModularForm
