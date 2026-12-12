/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Weak lower comparison for quadratic forms

The affine support at the weak limit gives a convergent lower comparison for diagonal
values of forms converging in operator norm to a nonnegative form.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- For a nonnegative limiting quadratic form, operator norm convergence of the forms and
weak convergence of the vectors give lower bounds converging to the limiting value. -/
theorem exists_quadratic_lower_comparison {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →L[ℝ] E →L[ℝ] ℝ} (hpos : ∀ x, 0 ≤ A x x)
    {Aₙ : ℕ → E →L[ℝ] E →L[ℝ] ℝ} (hA : Tendsto Aₙ atTop (𝓝 A))
    {u : ℕ → E} {v : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E v))) :
    ∃ l : ℕ → ℝ, Tendsto l atTop (𝓝 (A v v)) ∧ ∀ n, l n ≤ Aₙ n (u n) (u n) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range_of_toWeakSpace
  have hC₀ := (norm_nonneg (u 0)).trans (hC _ (mem_range_self 0))
  have hweak := tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
  have hlin := ((hweak (A.flip v)).add (hweak (A v))).sub_const (A v v)
  have hAn : Tendsto (fun n ↦ ‖Aₙ n - A‖) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_iff_norm_sub_tendsto_zero (f := Aₙ)).mp hA
  have herr := hAn.mul_const (C ^ 2)
  refine ⟨fun n ↦ A (u n) v + A v (u n) - A v v - ‖Aₙ n - A‖ * C ^ 2, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.flip_apply, add_sub_cancel_left, zero_mul, sub_zero]
      using hlin.sub herr
  · intro n
    have hbound := hC _ (mem_range_self n)
    have hdiff : ‖(Aₙ n - A) (u n) (u n)‖ ≤ ‖Aₙ n - A‖ * C ^ 2 := by
      refine ((Aₙ n - A).le_opNorm₂ _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      gcongr
    have herror : -(‖Aₙ n - A‖ * C ^ 2) ≤ Aₙ n (u n) (u n) - A (u n) (u n) :=
      (abs_le.mp (by simpa only [Real.norm_eq_abs, sub_apply] using hdiff)).1
    have hs := hpos (u n - v)
    simp only [map_sub, sub_apply] at hs
    linarith

end TauCeti
