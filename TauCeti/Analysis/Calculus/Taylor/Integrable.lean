/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.Taylor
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → ℝ} {n : ℕ}

/-- A finite moment of order `n` suffices to integrate any Taylor polynomial of order `n`
evaluated at the random variable. -/
theorem MemLp.integrable_taylorWithinEval_comp (hX : MemLp X n μ) (f : ℝ → ℝ) (x₀ : ℝ) :
    Integrable (fun ω ↦ taylorWithinEval f n univ x₀ (X ω)) μ := by
  simp only [taylor_within_apply, smul_eq_mul]
  refine integrable_finsetSum _ fun i hi ↦ ?_
  have hXi : MemLp X i μ := hX.mono_exponent
    (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  have hsub := hXi.sub (memLp_const x₀)
  have hi' : Integrable (fun ω ↦ (X ω - x₀) ^ i) μ := by
    refine (integrable_norm_iff (f := fun ω ↦ (X ω - x₀) ^ i)
      (hsub.aestronglyMeasurable.pow i)).mp ?_
    simpa only [norm_pow, Pi.sub_apply] using hsub.integrable_norm_pow'
  exact (hi'.const_mul _).mul_const _

/-- A test function with bounded derivative of order `n + 1` is integrable when evaluated
at a real random variable with a finite moment of that order. -/
theorem MemLp.integrable_comp_of_abs_iteratedDeriv_le
    (hX : MemLp X (↑(n + 1 : ℕ)) μ) {f : ℝ → ℝ}
    (hf : ∀ m ≤ n, Differentiable ℝ (iteratedDeriv m f))
    {M : ℝ} (hM : ∀ x, |iteratedDeriv (n + 1) f x| ≤ M) : Integrable (f ∘ X) μ := by
  have hc : Continuous f := by simpa using (hf 0 (Nat.zero_le n)).continuous
  have hXn : MemLp X n μ := hX.mono_exponent (by exact_mod_cast n.le_succ)
  have hP := hXn.integrable_taylorWithinEval_comp f 0
  have hR : Integrable (fun ω ↦ f (X ω) - taylorWithinEval f n univ 0 (X ω)) μ := by
    refine ((hX.integrable_norm_pow'.const_mul M).div_const ((n + 1)! : ℝ)).mono'
      ((hc.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
        hP.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨c, hc, he⟩ := TauCeti.exists_mem_Icc_sub_taylorWithinEval_univ_eq_mul hf
      (fun x ↦ abs_le.mp (hM x)) 0 (X ω)
    rw [he]
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, sub_zero, Nat.abs_cast]
    gcongr
    exact abs_le.mpr hc
  exact (hR.add hP).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)

end MeasureTheory
