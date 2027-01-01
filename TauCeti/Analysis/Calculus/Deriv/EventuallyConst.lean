/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The derivative of a monotone function which is constant on a half line

A `C¹` monotone function on the reals which is constant on `[b, ∞)`, such as a smooth cutoff, has
derivative zero on `(b, ∞)`. So its derivative is bounded on every half line `[a, ∞)`.

## Main results

* `Monotone.exists_forall_deriv_mem_Icc_of_eqOn_Ici`: the derivative takes values in an interval
  `[0, K]` on `[a, ∞)`.
-/

public section

open Set
open scoped Topology

/-- A `C¹` monotone function which is constant on `[b, ∞)` has derivative in an interval `[0, K]` on
every half line `[a, ∞)`. -/
theorem Monotone.exists_forall_deriv_mem_Icc_of_eqOn_Ici {f : ℝ → ℝ} {b c : ℝ} (hf : Monotone f)
    (hfd : ContDiff ℝ 1 f) (hfc : EqOn f (fun _ ↦ c) (Ici b)) (a : ℝ) :
    ∃ K ≥ 0, ∀ x, a ≤ x → deriv f x ∈ Icc 0 K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hfd.continuous_deriv le_rfl).continuousOn
  refine ⟨max K 0, le_max_right _ _, fun x hx ↦ ⟨hf.deriv_nonneg, ?_⟩⟩
  rcases le_or_gt x b with hxb | hxb
  · exact le_max_of_le_left ((Real.le_norm_self _).trans (hK x ⟨hx, hxb⟩))
  · have h : f =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [Ioi_mem_nhds hxb] with t ht using hfc (le_of_lt ht)
    rw [h.deriv_eq, deriv_const]
    exact le_max_right _ _
