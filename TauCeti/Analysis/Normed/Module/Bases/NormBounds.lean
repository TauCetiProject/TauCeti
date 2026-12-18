/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Coefficient bounds from a basis

A linear map sending basis vectors to the unit ball is bounded by the sum of the norms of
the coefficients. No norm or finite-dimensionality assumption on the source is needed.
-/

public section

namespace Module.Basis

/-- A linear map sending basis vectors into the closed unit ball is bounded by the
coefficient sum. -/
theorem norm_apply_le_sum_norm_repr {𝕜 ι A E : Type*} [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : Basis ι 𝕜 A) (f : A →ₗ[𝕜] E) (hf : ∀ i, ‖f (b i)‖ ≤ 1) (x : A) :
    ‖f x‖ ≤ (b.repr x).sum (fun _ r => ‖r‖) := by
  classical
  conv_lhs => rw [← b.linearCombination_repr x,
    Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finsupp.sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)).trans_eq (mul_one _)

end Module.Basis
