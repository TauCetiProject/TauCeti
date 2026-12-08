/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic

/-!
# The quantization determines the principal symbol pointwise

At a position `x` where `Op(a) u (x) = 0` for every compactly supported Schwartz function `u`, the
full symbol of a classical symbol `a` vanishes at `x`
(`TauCeti.eq_zero_of_forall_quantizeSchwartzValue_eq_zero`), and hence so does its principal
symbol (`TauCeti.ClassicalSymbol.coefficient_principal_eq_zero_of_forall`). This is how the
principal symbol of a chart reading of an operator on a manifold is seen to vanish off the chart,
where the output cutoff vanishes.

## Main results

* `TauCeti.ClassicalSymbol.coefficient_principal_eq_zero_of_forall_quantizeSchwartzValue_eq_zero`:
  the principal symbol vanishes at every position where the quantization vanishes on compactly
  supported inputs.
-/

public section

open scoped SchwartzMap

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] {m : ℝ}

/-- The principal symbol of `a` vanishes at a position `x` where `Op(a) u (x) = 0` for every
compactly supported Schwartz function `u`. -/
theorem coefficient_principal_eq_zero_of_forall_quantizeSchwartzValue_eq_zero
    (a : ClassicalSymbol n V W m) {x : CoordinateSpace n}
    (h : ∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u →
      quantizeSchwartzValue a.toSymbol.coefficient u x = 0)
    (ξ : CoordinateSpace n) :
    a.principal.coefficient (x, ξ) = 0 := by
  obtain ⟨C, hC⟩ := a.toSymbol.exists_norm_coefficient_le {x} isCompact_singleton
  exact a.coefficient_principal_eq_zero_of_forall (eq_zero_of_forall_quantizeSchwartzValue_eq_zero
    (a.toSymbol.continuous_coefficient_slice x) (hC x rfl) h) ξ

end ClassicalSymbol

end TauCeti
