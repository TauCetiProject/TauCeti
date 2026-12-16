/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.Analysis.Calculus.Taylor.Lagrange

/-!
# Integrability from a bounded higher derivative

A real test function with bounded derivative of order `n + 1` has at most polynomial growth
of that order. Thus a finite moment of order `n + 1` suffices to integrate the test function,
even when the highest derivative is discontinuous.
-/

public section

open Set
open scoped Nat

namespace MeasureTheory

/-- A test function with bounded derivative of order `n + 1` is integrable when evaluated
at a real random variable with a finite moment of that order. -/
theorem MemLp.integrable_comp_of_abs_iteratedDeriv_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} {n : ℕ}
    (hX : MemLp X (↑(n + 1 : ℕ)) μ) {f : ℝ → ℝ}
    (hf : ∀ m ≤ n, Differentiable ℝ (iteratedDeriv m f))
    {M : ℝ} (hM : ∀ x, |iteratedDeriv (n + 1) f x| ≤ M) : Integrable (f ∘ X) μ := by
  have hc : ContDiff ℝ n f := contDiff_nat_iff_iteratedDeriv.2
    ⟨fun m hm ↦ (hf m hm).continuous, fun m hm ↦ hf m hm.le⟩
  have hP : Integrable (fun ω ↦ taylorWithinEval f n univ 0 (X ω)) μ := by
    simp only [taylor_within_apply, sub_zero, smul_eq_mul]
    refine integrable_finsetSum _ fun i hi ↦ ?_
    have hXi : MemLp X i μ := hX.mono_exponent (by exact_mod_cast (Finset.mem_range.1 hi).le)
    have hi' : Integrable (fun ω ↦ X ω ^ i) μ := by
      refine (integrable_norm_iff (f := fun ω ↦ X ω ^ i) (hXi.aestronglyMeasurable.pow i)).mp ?_
      simpa only [norm_pow] using hXi.integrable_norm_pow'
    exact (hi'.const_mul _).mul_const _
  have hR : Integrable (fun ω ↦ f (X ω) - taylorWithinEval f n univ 0 (X ω)) μ := by
    refine ((hX.integrable_norm_pow'.const_mul M).div_const ((n + 1)! : ℝ)).mono'
      ((hc.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        hP.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have hM₀ := (abs_nonneg _).trans (hM 0)
    by_cases h : 0 = X ω
    · rw [← h, taylorWithinEval_self, sub_self, norm_zero]
      positivity
    obtain ⟨y, -, hy⟩ := TauCeti.exists_sub_taylorWithinEval_eq_iteratedDeriv_mul h
      (fun _ _ ↦ hc.contDiffAt) (hf n le_rfl).differentiableOn
    rw [hy, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1)!), Real.norm_eq_abs]
    gcongr
    exact hM y
  exact (hR.add hP).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)

end MeasureTheory
