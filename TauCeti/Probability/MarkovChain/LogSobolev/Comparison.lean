/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Basic
public import TauCeti.Probability.MarkovChain.Lumpability
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison

import Mathlib.Tactic.Ring

/-!
# Comparing finite-chain logarithmic Sobolev constants

Domination of Dirichlet forms and comparison of reference-measure entropy give a comparison
of logarithmic Sobolev constants. The first measure is an invariant probability measure,
absolutely continuous with respect to the second measure. Both may have a proper support.
Neither kernel needs reversibility, irreducibility, or the Markov property.

The comparison follows Aldous and Fill, *Reversible Markov Chains and Random Walks on Graphs*,
Chapter 8, Corollary 8.39, expressed using entropy Rayleigh infima.

A lumping of a finite kernel does not decrease the constant for a probability measure whose image is
not a point mass (`ProbabilityTheory.Kernel.IsLumping.logSobolevConstant_le`).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem dirichletForm_eq_zero_of_forall_entropy_sq_eq_zero {κ : Kernel S S}
    {μ : Measure S} [IsProbabilityMeasure μ] (hμ : κ.Invariant μ)
    (h : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0) (f : S → ℝ) :
    κ.dirichletForm μ f = 0 := by
  have hexp : μ.entropy (fun x => Real.exp (f x)) = 0 := by
    simpa only [sq, ← Real.exp_add, add_halves] using h (fun x => Real.exp (f x / 2))
  have hc := (μ.entropy_eq_zero_iff
    (Filter.Eventually.of_forall fun x => (Real.exp_pos (f x)).le)
      Integrable.of_finite Integrable.of_finite).mp hexp
  have hf : f =ᵐ[μ] fun _ => Real.log (∫ x, Real.exp (f x) ∂μ) := by
    filter_upwards [hc] with x hx
    simpa only [Real.log_exp] using congrArg Real.log hx
  exact hμ.dirichletForm_eq_zero_of_ae_eq_const hf

/-- If `μ` is an invariant probability for `κ`, `μ ≪ ν`, and the second Dirichlet form
is at most `a` times the first, the second log-Sobolev constant is at most the first
multiplied by `a` times the largest singleton-mass ratio `μ{x} / ν{x}`.
The coefficient `a` may be any real number. -/
theorem logSobolevConstant_le_of_dirichletForm_le (κ κ' : Kernel S S)
    (μ ν : Measure S) [IsProbabilityMeasure μ]
    (hμ : κ.Invariant μ) (hμν : μ ≪ ν) {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f) :
    κ'.logSobolevConstant ν ≤
      (⨆ x, μ.real {x} / ν.real {x}) * a * κ.logSobolevConstant μ := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg ha hE
    rw [κ.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero μ hform,
      κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform', mul_zero]
  let M := ⨆ x, μ.real {x} / ν.real {x}
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
  have hM : 0 ≤ M := le_ciSup_of_le (Set.finite_range _).bddAbove x
    (div_nonneg measureReal_nonneg measureReal_nonneg)
  by_cases hνprob : ν Set.univ = 1
  swap
  · exact (κ'.logSobolevConstant_nonpos_of_measure_univ_ne_one ν hνprob).trans
      (mul_nonneg (mul_nonneg hM ha) (κ.logSobolevConstant_nonneg μ))
  have : IsProbabilityMeasure ν := ⟨hνprob⟩
  by_cases ht : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0
  swap
  · have hzero : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0 := by simpa using ht
    have hform := dirichletForm_eq_zero_of_forall_entropy_sq_eq_zero hμ hzero
    have hform' := dirichletForm_eq_zero_of_forall_eq_zero_of_le_mul hE hform
    rw [κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ hzero,
      κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform', mul_zero]
  obtain ⟨f, hf⟩ := ht
  have hbound (g : S → ℝ) :
      κ'.logSobolevConstant ν * μ.entropy (fun x => g x ^ 2) ≤ (M * a) * κ.dirichletForm μ g := by
    have hcomp := μ.entropy_le_iSup_measureReal_div_mul_entropy ν hμν
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x))
    calc
      _ ≤ κ'.logSobolevConstant ν * (M * ν.entropy (fun x => g x ^ 2)) :=
        mul_le_mul_of_nonneg_left hcomp (κ'.logSobolevConstant_nonneg ν)
      _ = M * (κ'.logSobolevConstant ν * ν.entropy (fun x => g x ^ 2)) := by ring
      _ ≤ M * κ'.dirichletForm ν g :=
        mul_le_mul_of_nonneg_left (κ'.logSobolevConstant_mul_entropy_sq_le_dirichletForm ν g) hM
      _ ≤ (M * a) * κ.dirichletForm μ g := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hE g) hM
  rcases (mul_nonneg hM ha).eq_or_lt with hc | hc
  · have hpos := (μ.entropy_sq_nonneg_finite f).lt_of_ne' hf
    have h := hbound f
    simp only [← hc, zero_mul] at h
    have hα : κ'.logSobolevConstant ν ≤ 0 := le_of_mul_le_mul_right (by simpa using h) hpos
    have hscale : (⨆ x, μ.real {x} / ν.real {x}) * a = 0 := hc.symm
    simpa only [hscale, zero_mul] using hα
  have hdiv := κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm μ ⟨f, hf⟩
    (c := κ'.logSobolevConstant ν / (M * a)) (fun g => by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hbound g))
  simpa only [M, mul_comm] using (div_le_iff₀ hc).mp hdiv

/-- Let `κ'` be a lumping of a finite kernel `κ` along a map `g` of finite spaces, and let `π` be a
probability measure whose image under `g` is not a point mass. Then the logarithmic Sobolev constant
of `κ` for `π` is at most that of `κ'` for the image of `π`. -/
theorem IsLumping.logSobolevConstant_le {T : Type*} [Fintype T] [MeasurableSpace T]
    [MeasurableSingletonClass T] {κ : Kernel S S} [IsFiniteKernel κ] {g : S → T} {κ' : Kernel T T}
    (h : κ.IsLumping g κ') (π : Measure S) [IsProbabilityMeasure π]
    (hg : ∀ y, (π.map g).real {y} < 1) :
    κ.logSobolevConstant π ≤ κ'.logSobolevConstant (π.map g) := by
  have hgm : MeasurePreserving g π (π.map g) := Measurable.of_discrete.measurePreserving π
  refine κ'.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm _
    ((π.map g).exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one hg) fun f ↦ ?_
  rw [← h.dirichletForm_comp π f,
    ← hgm.entropy_comp (g := fun y ↦ f y ^ 2) Measurable.of_discrete.aemeasurable]
  exact κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm π fun x ↦ f (g x)

end ProbabilityTheory.Kernel
