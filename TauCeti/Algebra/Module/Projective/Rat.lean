/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Module.Rat

/-!
# `ℚ` is not a projective `ℤ`-module

A projective module is separated by its linear functionals
(`Module.Projective.exists_dual_ne_zero`), but every `ℤ`-linear map `ℚ → ℤ` vanishes
(`LinearMap.rat_to_int_eq_zero`). Hence `ℚ` is not projective over `ℤ`
(`TauCeti.not_projective_int_rat`), although it is flat, being torsion-free.
-/

public section

namespace TauCeti

/-- `ℚ` is not projective over `ℤ`: it has no nonzero `ℤ`-linear functional. -/
theorem not_projective_int_rat : ¬ Module.Projective ℤ ℚ := fun _ ↦
  have ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ (one_ne_zero : (1 : ℚ) ≠ 0)
  hf (by rw [LinearMap.rat_to_int_eq_zero f, LinearMap.zero_apply])

end TauCeti
