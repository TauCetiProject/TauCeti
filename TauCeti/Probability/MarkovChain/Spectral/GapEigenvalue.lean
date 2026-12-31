/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Probability.MarkovChain.FundamentalMatrix
import TauCeti.Probability.Moments.Variance

/-!
# The spectral gap of a reversible chain is an eigenvalue

Let `κ` be a Markov kernel on a finite state space, reversible with respect to a finite measure
`π`, and let `P` be its transition matrix. The spectral gap `γ` of `κ` is defined as the infimum of
the Rayleigh quotients `E(f) / Var_π f`. This file describes it through the eigenvalue equation
`f - P f = l f`, which is only asked at the states charged by `π`:

* a function that attains the infimum satisfies `f - P f = γ (f - ∫ f dπ)`;
* a function with `f - P f = l f` satisfies `E(f) = l Var_π f`, whatever its mean.

So, if some function has nonzero variance, then `γ` is the least `l` for which `f - P f = l f` has a
solution of nonzero variance, and the gap of a concrete chain can be computed exactly as a root of a
polynomial. If every function has variance `0`, as for a point mass `π`, there is no such `l`, and
`γ` is the junk value `0`. The constants, which solve the equation with `l = 0`, have variance `0`
under a probability measure. A chain with two closed
classes charged by `π` has other solutions with `l = 0`, and its gap is `0`.

If `π` does not have total mass `1`, the nonzero constants have nonzero variance or `π` is zero, so
the gap is the degenerate value `0`; the statements below hold in that case as well.

For an irreducible chain on at least two states, reversible with respect to its stationary law `π`,
the same result in terms of the spectrum of `P` is that `1 - γ` is its greatest real element other
than `1`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.dirichletForm_eq_mul_variance_of_sub_mulVec_ae_eq`:
  `E(f) = l Var_π f` for an eigenfunction `f`. This needs only that `π` is invariant.
* `ProbabilityTheory.Kernel.IsReversible.sub_mulVec_ae_eq_of_dirichletForm_eq`: the eigenvalue
  equation of a function that attains the spectral gap.
* `ProbabilityTheory.Kernel.IsReversible.isLeast_spectralGap`: if some function has nonzero
  variance, the spectral gap is the least eigenvalue of a function of nonzero variance.
* `ProbabilityTheory.Kernel.IsReversible.isGreatest_spectrum_diff_one`: for an irreducible chain on
  at least two states, `1 - γ` is the greatest real eigenvalue of `P` other than `1`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Lemma 13.7 and Remark 13.8.
* The first-variation argument for a function attaining the gap is adapted from the one for the
  principal Dirichlet eigenvalue of an electrical network,
  `TauCeti.ElectricalNetwork.laplacian_mulVec_apply_eq_of_dirichletEnergy_eq` in
  `TauCeti/Combinatorics/ElectricalNetwork/Dirichlet/Eigenvalue.lean`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π] {f : S → ℝ}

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
  -- Test the first variation with the indicator of the state `x`.
  set g : S → ℝ := Pi.single x 1 with hg
  have h0 := dirichletBilinForm_eq_spectralGap_mul_covariance_of_dirichletForm_eq hf g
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
  rw [h0, mul_assoc]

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
      have : NeZero π := ⟨fun h0 => by
        obtain ⟨f, hf⟩ := h
        simp [h0] at hf⟩
      refine ⟨fun _ => 1, ?_, ?_⟩
      · rw [TauCeti.variance_const, one_pow, one_mul]
        exact mul_ne_zero measureReal_univ_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hπ)))
      · rw [transitionMatrix_mulVec_const, sub_self,
          spectralGap_eq_zero_of_measureReal_univ_ne_one hπ, zero_smul]
  · have hle := spectralGap_le_dirichletForm_div_variance (κ := κ) hf
    rwa [hrev.invariant.dirichletForm_eq_mul_variance_of_sub_mulVec_ae_eq hl,
      mul_div_cancel_right₀ _ hf] at hle

omit [IsFiniteMeasure π] in
/-- For an irreducible Markov kernel reversible with respect to a probability measure `π`, on at
least two states, `1 - γ` is the greatest real eigenvalue of the transition matrix other than `1`,
where `γ = Kernel.spectralGap κ π` is the spectral gap. -/
theorem IsReversible.isGreatest_spectrum_diff_one [DecidableEq S] [Nontrivial S]
    [IsIrreducible Measure.count κ] [IsProbabilityMeasure π] (hrev : κ.IsReversible π) :
    IsGreatest (spectrum ℝ κ.transitionMatrix \ {1}) (1 - κ.spectralGap π) := by
  have hpos (x : S) : π {x} ≠ 0 := (hrev.invariant.apply_singleton_pos x).ne'
  -- `l` is an eigenvalue of `1 - P` with a nonconstant eigenfunction iff `1 - l ≠ 1` is one of `P`.
  have key (l : ℝ) : (∃ f : S → ℝ, Var[f; π] ≠ 0 ∧ f - κ.transitionMatrix *ᵥ f =ᵐ[π] l • f) ↔
      1 - l ∈ spectrum ℝ κ.transitionMatrix \ {1} := by
    have heq (f : S → ℝ) : f - κ.transitionMatrix *ᵥ f =ᵐ[π] l • f ↔
        κ.transitionMatrix *ᵥ f = (1 - l) • f := by
      simp only [Filter.EventuallyEq, ae_iff_of_countable, hpos, ne_eq, not_false_eq_true,
        forall_const, sub_smul, one_smul, ← funext_iff]
      rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
    simp only [heq, TauCeti.variance_ne_zero_iff_exists_ne, hpos, ne_eq, not_false_eq_true,
      true_and, Set.mem_sdiff, Set.mem_singleton_iff, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    -- By irreducibility the functions fixed by `P` are the constants.
    constructor
    · rintro ⟨f, ⟨x, y, hxy⟩, hf⟩
      refine ⟨⟨f, fun h => hxy (by simp [h]), hf⟩, fun h1 => ?_⟩
      obtain ⟨c, rfl⟩ := transitionMatrix_mulVec_eq_self_iff.1 (by rw [hf, h1, one_smul])
      exact hxy rfl
    · rintro ⟨⟨f, hf0, hf⟩, h1⟩
      refine ⟨f, ?_, hf⟩
      by_contra! hc
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hf0
      have hfix := (transitionMatrix_mulVec_eq_self_iff (κ := κ)).2 ⟨f x, funext fun y => hc y x⟩
      rw [hf] at hfix
      exact h1 (mul_right_cancel₀ hx ((congrFun hfix x).trans (one_mul _).symm))
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  have hleast := hrev.isLeast_spectralGap ⟨Pi.single x 1,
    TauCeti.variance_ne_zero_iff_exists_ne.2 ⟨x, y, hpos x, hpos y, by simp [hxy.symm]⟩⟩
  refine ⟨(key _).1 hleast.1, fun r hr => ?_⟩
  linarith [hleast.2 ((key (1 - r)).2 (by rwa [sub_sub_cancel]))]

end ProbabilityTheory.Kernel
