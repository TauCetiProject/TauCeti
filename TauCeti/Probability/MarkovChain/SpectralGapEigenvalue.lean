/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.Moments.Variance

/-!
# The spectral gap of a reversible chain is an eigenvalue

Let `κ` be a Markov kernel on a finite state space, reversible with respect to a finite measure
`π`, and let `P` be its transition matrix. The spectral gap `γ` of `κ` is defined as the infimum of
the Rayleigh quotients `E(f) / Var_π f`. This file describes it through the eigenvalue equation
`f - P f = l f`, which is only asked at the states charged by `π`:

* a function that attains the infimum satisfies `f - P f = γ (f - ∫ f dπ)`;
* a function with `f - P f = l f` satisfies `E(f) = l Var_π f`, whatever its mean.

So `γ` is the least `l` for which `f - P f = l f` has a solution of nonzero variance, and the gap
of a concrete chain can be computed exactly as a root of a polynomial. The constants, which solve
the equation with `l = 0`, have variance `0` under a probability measure. A chain with two closed
classes charged by `π` has other solutions with `l = 0`, and its gap is `0`.

If `π` does not have total mass `1`, the constants have a nonzero variance or `π` is zero, so the
gap is the degenerate value `0`; the statements below hold in that case as well.

## Main results

* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_mul_variance_of_sub_mulVec_ae_eq`:
  `E(f) = l Var_π f` for an eigenfunction `f`. This needs only that `π` is invariant.
* `ProbabilityTheory.Kernel.IsReversible.sub_mulVec_ae_eq_of_dirichletForm_eq`: the eigenvalue
  equation of a function that attains the spectral gap.
* `ProbabilityTheory.Kernel.IsReversible.isLeast_spectralGap`: the spectral gap is the least
  eigenvalue of a function of nonzero variance.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 13.7 and Remark 13.8.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π] {f : S → ℝ}

omit [Fintype S] [MeasurableSingletonClass S] [IsFiniteMeasure π] in
/-- The variance of the constant `1` under a finite measure of total mass `m` is `m (1 - m) ^ 2`. -/
private theorem variance_one_eq :
    Var[fun _ : S => (1 : ℝ); π] = π.real Set.univ * (1 - π.real Set.univ) ^ 2 := by
  rw [variance_eq_integral aemeasurable_const]
  simp

omit [MeasurableSingletonClass S] in
/-- The spectral gap for a finite measure of total mass different from `1` is `0`. -/
private theorem spectralGap_eq_zero_of_measureReal_univ_ne_one (hπ : π.real Set.univ ≠ 1) :
    κ.spectralGap π = 0 := by
  rcases eq_or_ne (π.real Set.univ) 0 with h0 | h0
  · have : π = 0 := by
      simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h0
    exact spectralGap_eq_zero_of_forall_variance_eq_zero fun f => by simp [this]
  · refine le_antisymm ?_ spectralGap_nonneg
    have h1 : Var[fun _ : S => (1 : ℝ); π] ≠ 0 := by
      rw [variance_one_eq]
      exact mul_ne_zero h0 (pow_ne_zero 2 (sub_ne_zero.2 hπ.symm))
    simpa using spectralGap_le_dirichletForm_div_variance (κ := κ) h1

variable [IsMarkovKernel κ]

/-- **The Dirichlet form of an eigenfunction.** Let `π` be invariant for `κ`. If `f - P f = l f` at
the states charged by `π`, then `E(f) = l Var_π f`. -/
theorem Invariant.dirichletForm_eq_mul_variance_of_sub_mulVec_ae_eq (hπ : κ.Invariant π)
    {l : ℝ} (hf : f - κ.transitionMatrix *ᵥ f =ᵐ[π] l • f) :
    κ.dirichletForm π f = l * Var[f; π] := by
  -- Integrating the equation shows that `l` times the mean of `f` is `0`.
  have h1 : l * ∫ x, f x ∂π = 0 := by
    have h := integral_congr_ae hf
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul] at h
    rw [← h, integral_sub .of_finite .of_finite, hπ.integral_transitionMatrix_mulVec, sub_self]
  have h2 : κ.dirichletForm π f = ∑ x, π.real {x} * (l * f x ^ 2) := by
    rw [hπ.dirichletForm_eq_sum_sub_sum_mulVec, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : π {x} = 0
    · simp [measureReal_def, hx]
    · have h := ae_iff_of_countable.1 hf x hx
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linear_combination (f x * π.real {x}) * h
  rw [h2, TauCeti.variance_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (π.real {x} * (2 * f x - ∫ y, f y ∂π)) * h1

/-- **The eigenvalue equation of an extremal function.** Let `κ` be reversible with respect to `π`.
If `E(f) = γ Var_π f` for the spectral gap `γ`, then `f - P f = γ (f - ∫ f dπ)` at every state
charged by `π`. -/
theorem IsReversible.sub_mulVec_ae_eq_of_dirichletForm_eq (hrev : κ.IsReversible π)
    (hf : κ.dirichletForm π f = κ.spectralGap π * Var[f; π]) :
    f - κ.transitionMatrix *ᵥ f =ᵐ[π] κ.spectralGap π • fun x => f x - ∫ y, f y ∂π := by
  classical
  refine ae_iff_of_countable.2 fun x hx => ?_
  -- Perturb `f` at the state `x`: `E - γ Var` is nonnegative along `f + t g` and `0` at `t = 0`.
  set g : S → ℝ := Pi.single x 1 with hg
  have hquad (t : ℝ) : 0 ≤ (κ.dirichletForm π g - κ.spectralGap π * Var[g; π]) * (t * t) +
      2 * (κ.dirichletBilinForm π g f - κ.spectralGap π * cov[g, f; π]) * t + 0 := by
    have h := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π) (f + t • g)
    rw [variance_add .of_discrete .of_discrete, dirichletForm_add, variance_smul,
      covariance_smul_right, dirichletForm_smul, map_smul, smul_eq_mul, hf, covariance_comm,
      dirichletBilinForm_comm] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim, mul_zero, sub_zero] at hd
  have h0 := pow_eq_zero_iff two_ne_zero |>.1 (hd.antisymm (sq_nonneg _))
  have hB : κ.dirichletBilinForm π g f =
      (f x - (κ.transitionMatrix *ᵥ f) x) * π.real {x} := by
    rw [hrev.dirichletBilinForm_eq_sum_sub_sum_mulVec]
    simp [hg, Pi.single_apply, sub_mul]
  have hcov : κ.spectralGap π * cov[g, f; π] =
      κ.spectralGap π * ((f x - ∫ y, f y ∂π) * π.real {x}) := by
    by_cases hπ : π.real Set.univ = 1
    · have : IsProbabilityMeasure π := isProbabilityMeasure_iff_real.2 hπ
      rw [covariance_eq_sub .of_discrete .of_discrete]
      simp only [hg, integral_fintype Integrable.of_finite, Pi.mul_apply, Pi.single_apply]
      simp only [smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp [spectralGap_eq_zero_of_measureReal_univ_ne_one hπ]
  rw [hB, hcov] at h0
  refine mul_right_cancel₀ ((measureReal_ne_zero_iff).2 hx) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The spectral gap is an eigenvalue.** Let `κ` be reversible with respect to `π`, and suppose
that some function has nonzero variance. Then the spectral gap is the least `l` for which some `f`
of nonzero variance satisfies `f - P f = l f` at the states charged by `π`. -/
theorem IsReversible.isLeast_spectralGap (hrev : κ.IsReversible π)
    (h : ∃ f : S → ℝ, Var[f; π] ≠ 0) :
    IsLeast {l : ℝ | ∃ f : S → ℝ, Var[f; π] ≠ 0 ∧ f - κ.transitionMatrix *ᵥ f =ᵐ[π] l • f}
      (κ.spectralGap π) := by
  refine ⟨?_, fun l ⟨f, hf, hl⟩ => ?_⟩
  · by_cases hπ : π.real Set.univ = 1
    · -- Subtract its mean from a function that attains the infimum.
      have : IsProbabilityMeasure π := isProbabilityMeasure_iff_real.2 hπ
      obtain ⟨f, hf, hE⟩ := exists_dirichletForm_div_variance_eq_spectralGap (κ := κ) h
      refine ⟨f - fun _ => ∫ y, f y ∂π, ?_, ?_⟩
      · rwa [Pi.sub_def, variance_sub_const Measurable.of_discrete.aestronglyMeasurable]
      · rw [Matrix.mulVec_sub, transitionMatrix_mulVec_const, sub_sub_sub_cancel_right]
        exact hrev.sub_mulVec_ae_eq_of_dirichletForm_eq ((div_eq_iff hf).1 hE)
    · -- Otherwise the constant `1` has nonzero variance.
      have h0 : π.real Set.univ ≠ 0 := fun h0 => by
        obtain ⟨f, hf⟩ := h
        have : π = 0 := by
          simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h0
        simp [this] at hf
      refine ⟨fun _ => 1, ?_, ?_⟩
      · rw [variance_one_eq]
        exact mul_ne_zero h0 (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hπ)))
      · rw [transitionMatrix_mulVec_const, sub_self,
          spectralGap_eq_zero_of_measureReal_univ_ne_one hπ, zero_smul]
  · have hle := spectralGap_le_dirichletForm_div_variance (κ := κ) hf
    rwa [hrev.invariant.dirichletForm_eq_mul_variance_of_sub_mulVec_ae_eq hl,
      mul_div_cancel_right₀ _ hf] at hle

end ProbabilityTheory.Kernel
