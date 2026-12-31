/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope

/-!
# Additivity of the slope

The slope of a function with values in a module is additive in the function
(`TauCeti.slope_add`). This complements Mathlib's `slope_neg` and `slope_neg_fun`.
-/

public section

namespace TauCeti

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- The slope of a sum of functions is the sum of their slopes. -/
theorem slope_add (f g : k → E) (a b : k) : slope (f + g) a b = slope f a b + slope g a b := by
  simp only [slope_def_module, Pi.add_apply, add_sub_add_comm, smul_add]

end TauCeti
