/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Eigenfunction

/-!
# Eigenfunctions of a Fréchet derivative in a fixed direction

For differentiable functions the value of the Fréchet derivative on a vector is the
line derivative in that direction. This gives exponential scaling and the vanishing
criterion for an eigenfunction with positive eigenvalue.
-/

public section

open Filter

namespace Differentiable

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- The eigenvalue equation for directional differentiation is equivalent to the scaling
law for translations. The direction and the eigenvalue may both be zero. -/
theorem fderiv_apply_eq_smul_iff (hf : Differentiable ℝ f) (v : E) (c : ℝ) :
    (∀ x, fderiv ℝ f x v = c • f x) ↔
      ∀ x (t : ℝ), f (x + t • v) = Real.exp (c * t) • f x := by
  refine Iff.trans ?_ (TauCeti.forall_hasLineDerivAt_smul_iff (f := f) v c)
  refine forall_congr' fun x ↦ ?_
  have h := (hf x).hasFDerivAt.hasLineDerivAt v
  exact ⟨fun e ↦ e ▸ h, h.unique⟩

/-- A positive directional eigenvalue forces a differentiable map to vanish if its norm
returns below some bound arbitrarily far out on each forward ray. The bound may vary
from one ray to another. -/
theorem eq_zero_of_fderiv_apply_eq_smul_of_frequently_le
    (hf : Differentiable ℝ f) {v : E} {c : ℝ} (hc : 0 < c)
    (hd : ∀ x, fderiv ℝ f x v = c • f x)
    (hb : ∀ x, ∃ C : ℝ, ∃ᶠ t : ℝ in atTop, ‖f (x + t • v)‖ ≤ C) :
    f = 0 := by
  refine TauCeti.eq_zero_of_hasLineDerivAt_smul_of_frequently_le hc ?_ hb
  intro x
  rw [← hd]
  exact (hf x).hasFDerivAt.hasLineDerivAt v

end Differentiable
