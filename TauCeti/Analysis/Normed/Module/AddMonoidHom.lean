/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Discontinuous additive homomorphisms

An additive homomorphism from a seminormed group to a real normed space that is bounded on some
neighbourhood of `0` is continuous (`AddMonoidHom.continuous_of_isBounded_nhds_zero`). Conversely,
a discontinuous one takes arbitrarily large values on every ball around `0`
(`AddMonoidHom.exists_norm_lt_lt_norm_of_not_continuous`).
-/

public section

open Metric

namespace AddMonoidHom

variable {G H : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup H] [NormedSpace ℝ H]

/-- A discontinuous additive homomorphism from a seminormed group to a real normed space takes
arbitrarily large values on every ball around `0`. -/
theorem exists_norm_lt_lt_norm_of_not_continuous (f : G →+ H) (hf : ¬Continuous f) {δ : ℝ}
    (hδ : 0 < δ) (M : ℝ) : ∃ z : G, ‖z‖ < δ ∧ M < ‖f z‖ := by
  by_contra! h
  refine hf (f.continuous_of_isBounded_nhds_zero (ball_mem_nhds 0 hδ)
    (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩))
  rintro _ ⟨z, hz, rfl⟩
  exact h z (mem_ball_zero_iff.1 hz)

end AddMonoidHom
