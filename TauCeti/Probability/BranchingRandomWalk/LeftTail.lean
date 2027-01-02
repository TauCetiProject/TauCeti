/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.ManyToOne

/-!
# Left finiteness of branching random walk populations

The expected number of particles to the left of a threshold is bounded by an exponential
moment. A single finite Laplace moment at a nonnegative parameter thus makes every
generation almost surely locally finite on left half-lines.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.BranchingRandomWalk

variable {L : Measure Family}

/-- Exponential first-moment bound for the number of particles at positions at most `b` in
generation `n`. This also holds at `t = 0` and when the Laplace moment is infinite. -/
theorem lintegral_population_Iic_le {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) (b : ℝ) :
    ∫⁻ ω, population n ω (Iic b) ∂fieldLaw L ≤
      ENNReal.ofReal (Real.exp (t * b)) * laplace L t ^ n := by
  by_cases hL : IsProbabilityMeasure L
  · let _ := hL
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (t * b)) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (-t * x)) ∂population n ω) ∂fieldLaw L := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine meas_le_lintegral₀ (by fun_prop) fun x hx ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ENNReal.one_le_ofReal, Real.one_le_exp_iff]
        nlinarith [mul_nonneg ht (sub_nonneg.mpr (mem_Iic.mp hx))]
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_exp_population]
  · simp [fieldLaw_eq_zero hL]

/-- If the offspring Laplace moment is finite at a nonnegative parameter, then almost surely
every generation places only finitely many particles in each left half-line. -/
theorem ae_population_Iic_lt_top {t : ℝ}
    (ht : 0 ≤ t) (hfin : laplace L t ≠ ∞) :
    ∀ᵐ ω ∂fieldLaw L, ∀ n : ℕ, ∀ b : ℝ, population n ω (Iic b) < ∞ := by
  have h : ∀ᵐ ω ∂fieldLaw L, ∀ n m : ℕ, population n ω (Iic (m : ℝ)) < ∞ := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ?_
    refine ae_lt_top ((Measure.measurable_coe measurableSet_Iic).comp
      (measurable_population n)) ?_
    exact ne_of_lt ((lintegral_population_Iic_le (L := L) ht n (m : ℝ)).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top hfin))))
  filter_upwards [h] with ω hω n b
  obtain ⟨m, hm⟩ := exists_nat_ge b
  exact (measure_mono (Iic_subset_Iic.mpr hm)).trans_lt (hω n m)

end TauCeti.BranchingRandomWalk
