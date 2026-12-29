/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Support of iterated derivatives

The topological support of every iterate `deriv^[k] f` of the derivative is contained in that of
`f` (`TauCeti.tsupport_iterate_deriv_subset`), so the iterated derivatives of a compactly
supported function are compactly supported (`HasCompactSupport.iterate_deriv`). These extend
Mathlib's `tsupport_deriv_subset` and `HasCompactSupport.deriv` to any number of derivatives.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}

namespace TauCeti

/-- The topological support of `deriv^[k] f` is contained in that of `f`. -/
theorem tsupport_iterate_deriv_subset (k : ℕ) : tsupport (deriv^[k] f) ⊆ tsupport f := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact (Function.iterate_succ_apply' deriv k f ▸ tsupport_deriv_subset).trans ih

end TauCeti

/-- The iterated derivatives of a compactly supported function are compactly supported. -/
protected theorem HasCompactSupport.iterate_deriv (hf : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (deriv^[k] f) :=
  hf.of_isClosed_subset isClosed_closure (TauCeti.tsupport_iterate_deriv_subset k)
