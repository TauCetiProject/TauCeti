/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Data.MultiIndex
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Monomials indexed by multi-indices

The monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` on `ℝᵐ` of a multi-index `j` in `TauCeti.MultiIndex m d`,
and its smoothness.

## Main definitions

* `TauCeti.MultiIndex.monomial j`: the monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` on `ℝᵐ`.

## Main results

* `TauCeti.MultiIndex.contDiff_monomial`: monomials are smooth.
-/

public section

namespace TauCeti

variable {m d : ℕ}

/-- The monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` of a multi-index. -/
noncomputable def MultiIndex.monomial (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ k, t k ^ (j.val k : ℕ)

/-- The defining formula of `TauCeti.MultiIndex.monomial`. -/
theorem MultiIndex.monomial_apply (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) :
    j.monomial t = ∏ k, t k ^ (j.val k : ℕ) := (rfl)

/-- The monomial of the zero multi-index is the constant `1`. -/
@[simp]
theorem MultiIndex.monomial_zero : (0 : MultiIndex m d).monomial = 1 := by
  ext t
  simp [monomial_apply]

/-- Monomials are smooth. -/
@[fun_prop]
theorem MultiIndex.contDiff_monomial (j : MultiIndex m d) {n : WithTop ℕ∞} :
    ContDiff ℝ n j.monomial := by
  unfold MultiIndex.monomial
  fun_prop

/-- Monomials are differentiable. -/
@[fun_prop]
theorem MultiIndex.differentiable_monomial (j : MultiIndex m d) :
    Differentiable ℝ j.monomial :=
  (j.contDiff_monomial (n := 1)).differentiable one_ne_zero

end TauCeti
