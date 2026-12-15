/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# `L^∞` representatives of essentially bounded classes

An `Lᵖ` class whose values are bounded almost everywhere by `M ≥ 0` is almost everywhere equal to
an element of `L^∞` of norm at most `M` (`TauCeti.exists_ae_eq_norm_le`). This is how bounds
obtained pointwise, for instance from a Sobolev embedding, are fed to estimates stated for `L^∞`
factors.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- An `Lᵖ` function bounded almost everywhere by `M ≥ 0` is almost everywhere equal to an `L^∞`
function of norm at most `M`. -/
theorem exists_ae_eq_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [NormedAddCommGroup F] {w : Lp F p μ} {M : ℝ} (hM : 0 ≤ M) (hw : ∀ᵐ x ∂μ, ‖w x‖ ≤ M) :
    ∃ g : Lp F ∞ μ, w =ᵐ[μ] g ∧ ‖g‖ ≤ M := by
  have hm := memLp_top_of_bound (Lp.aestronglyMeasurable w) M hw
  refine ⟨hm.toLp w, hm.coeFn_toLp.symm, Lp.norm_le_of_ae_bound_top hM ?_⟩
  filter_upwards [hw, hm.coeFn_toLp] with x h₁ h₂
  rwa [h₂]

end TauCeti
