/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev
public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Comparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing finite-chain logarithmic Sobolev constants

Domination of Dirichlet forms and comparison of reference-measure entropy give a comparison
of logarithmic Sobolev constants. Invariance handles the degenerate case where every squared
observable has zero entropy. Neither kernel needs reversibility, irreducibility, or the Markov
property.

The comparison follows Aldous and Fill, *Reversible Markov Chains and Random Walks on Graphs*,
Chapter 8, Corollary 8.39, expressed using entropy Rayleigh infima.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Pointwise

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem dirichletForms_eq_zero_of_neg {κ κ' : Kernel S S} {μ ν : Measure S}
    {a : ℝ} (ha : a < 0)
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f) :
    (∀ f, κ.dirichletForm μ f = 0) ∧ (∀ f, κ'.dirichletForm ν f = 0) := by
  have hform (f : S → ℝ) : κ.dirichletForm μ f = 0 := by
    apply le_antisymm _ (κ.dirichletForm_nonneg μ f)
    by_contra h
    have hneg := mul_neg_of_neg_of_pos ha (lt_of_not_ge h)
    exact (not_lt_of_ge (κ'.dirichletForm_nonneg ν f)) ((hE f).trans_lt hneg)
  refine ⟨hform, fun f => ?_⟩
  have := hE f
  rw [hform f, mul_zero] at this
  exact le_antisymm this (κ'.dirichletForm_nonneg ν f)

private theorem dirichletForm_eq_zero_of_ae_eq_const {κ : Kernel S S} {μ : Measure S}
    (hμ : κ.Invariant μ) {f : S → ℝ} {c : ℝ}
    (hf : f =ᵐ[μ] fun _ => c) : κ.dirichletForm μ f = 0 := by
  have hconst := ae_iff_of_countable.mp hf
  rw [dirichletForm_eq_zero_iff]
  intro x y
  by_cases hx : μ {x} = 0
  · simp [measureReal_def, hx]
  by_cases hy : μ {y} = 0
  · have hsum : ∑ z, μ {z} * κ z {y} = 0 := by
      simpa only [tsum_fintype, hy] using invariant_iff_singleton.mp hμ y
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => zero_le)).mp hsum x
        (Finset.mem_univ x)
    have hreal : μ.real {x} * (κ x).real {y} = 0 := by
      simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_zero] using
        congrArg ENNReal.toReal hxy
    rw [mul_assoc, hreal, mul_zero]
  · simp only [hconst x hx, hconst y hy, sub_self, zero_pow two_ne_zero,
      zero_mul]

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
  exact dirichletForm_eq_zero_of_ae_eq_const hμ hf

private theorem logSobolevConstant_le_scaled_rayleigh (κ κ' : Kernel S S)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ x, ν {x} ≠ 0) {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f)
    (f : S → ℝ) (hf : μ.entropy (fun x => f x ^ 2) ≠ 0) :
    κ'.logSobolevConstant ν ≤ (⨆ x, μ.real {x} / ν.real {x}) * a *
      (κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg ha hE
    rw [κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform',
      hform f, zero_div, mul_zero]
  let M := ⨆ x, μ.real {x} / ν.real {x}
  have hu : 0 < μ.entropy (fun x => f x ^ 2) :=
    (μ.entropy_sq_nonneg_finite f).lt_of_ne' hf
  have hcomp := μ.entropy_le_iSup_measureReal_div_mul_entropy ν hν
    (fun x => sq_nonneg (f x))
  have hv : 0 < ν.entropy (fun x => f x ^ 2) :=
    (ν.entropy_sq_nonneg_finite f).lt_of_ne' fun hz => by
      rw [hz, mul_zero] at hcomp
      exact (not_le_of_gt hu) hcomp
  have hmul := mul_le_mul_of_nonneg_right hcomp
    (mul_nonneg ha (κ.dirichletForm_nonneg μ f))
  calc κ'.logSobolevConstant ν ≤
      κ'.dirichletForm ν f / ν.entropy (fun x => f x ^ 2) :=
        κ'.logSobolevConstant_le_dirichletForm_div_entropy_sq ν hv.ne'
    _ ≤ a * κ.dirichletForm μ f / ν.entropy (fun x => f x ^ 2) :=
        div_le_div_of_nonneg_right (hE f) hv.le
    _ ≤ M * a * (κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) := by
      apply (div_le_iff₀ hv).mpr
      have heq : M * a * (κ.dirichletForm μ f / μ.entropy (fun x => f x ^ 2)) *
          ν.entropy (fun x => f x ^ 2) =
          (a * κ.dirichletForm μ f * (M * ν.entropy (fun x => f x ^ 2))) /
            μ.entropy (fun x => f x ^ 2) := by ring
      rw [heq]
      apply (le_div_iff₀ hu).mpr
      nlinarith only [hmul]

private theorem logSobolevConstant_le_of_dirichletForm_le_of_probabilityMeasure (κ κ' : Kernel S S)
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : κ.Invariant μ) (hν : ∀ x, ν {x} ≠ 0) {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f) :
    κ'.logSobolevConstant ν ≤
      (⨆ x, μ.real {x} / ν.real {x}) * a * κ.logSobolevConstant μ := by
  rcases le_or_gt 0 a with ha | ha
  swap
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg ha hE
    rw [κ.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero μ hform,
      κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform', mul_zero]
  by_cases ht : ∃ f : S → ℝ, μ.entropy (fun x => f x ^ 2) ≠ 0
  · obtain ⟨f, hf⟩ := ht
    let M := ⨆ x, μ.real {x} / ν.real {x}
    let tests := {g : S → ℝ | μ.entropy (fun x => g x ^ 2) ≠ 0}
    let Q := fun g : S → ℝ => κ.dirichletForm μ g / μ.entropy (fun x => g x ^ 2)
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    have hM : 0 ≤ M := (div_nonneg measureReal_nonneg measureReal_nonneg).trans
      (le_ciSup (f := fun z => μ.real {z} / ν.real {z}) (Set.finite_range _).bddAbove x)
    have himage : (fun g => M * a * Q g) '' tests = (M * a) • (Q '' tests) := by
      rw [← Set.image_smul, Set.image_image]
      exact Set.image_congr fun _ _ => (smul_eq_mul _ _).symm
    have hle : κ'.logSobolevConstant ν ≤ sInf ((fun g => M * a * Q g) '' tests) := by
      refine le_csInf ⟨_, f, hf, rfl⟩ ?_
      rintro _ ⟨g, hg, rfl⟩
      exact logSobolevConstant_le_scaled_rayleigh κ κ' μ ν hν hE g hg
    rw [himage, Real.sInf_smul_of_nonneg (mul_nonneg hM ha), smul_eq_mul] at hle
    simpa only [logSobolevConstant_def, M, Q, tests] using hle
  · have hzero : ∀ f : S → ℝ, μ.entropy (fun x => f x ^ 2) = 0 := by simpa using ht
    have hform := dirichletForm_eq_zero_of_forall_entropy_sq_eq_zero hμ hzero
    have hform' (f : S → ℝ) : κ'.dirichletForm ν f = 0 := by
      have := hE f
      rw [hform f, mul_zero] at this
      exact le_antisymm this (κ'.dirichletForm_nonneg ν f)
    rw [κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero μ hzero,
      κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform', mul_zero]

/-- If the first reference probability measure is invariant and the second measure charges every
state, domination of Dirichlet forms compares the logarithmic Sobolev constants by the largest
singleton-mass ratio. The domination coefficient may be any real number. -/
theorem logSobolevConstant_le_of_dirichletForm_le (κ κ' : Kernel S S) (μ ν : Measure S)
    [IsProbabilityMeasure μ] (hμ : κ.Invariant μ)
    (hν : ∀ x, ν {x} ≠ 0) {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm ν f ≤ a * κ.dirichletForm μ f) :
    κ'.logSobolevConstant ν ≤
      (⨆ x, μ.real {x} / ν.real {x}) * a * κ.logSobolevConstant μ := by
  rcases le_or_gt 0 a with ha | ha
  · by_cases hνprob : ν Set.univ = 1
    · have : IsProbabilityMeasure ν := ⟨hνprob⟩
      exact logSobolevConstant_le_of_dirichletForm_le_of_probabilityMeasure κ κ' μ ν hμ hν hE
    · obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
      have hM : 0 ≤ ⨆ z, μ.real {z} / ν.real {z} :=
        (div_nonneg measureReal_nonneg measureReal_nonneg).trans
          (le_ciSup (f := fun z => μ.real {z} / ν.real {z})
            (Set.finite_range _).bddAbove x)
      exact (κ'.logSobolevConstant_nonpos_of_measure_univ_ne_one ν hνprob).trans
        (mul_nonneg (mul_nonneg hM ha) (κ.logSobolevConstant_nonneg μ))
  · obtain ⟨hform, hform'⟩ := dirichletForms_eq_zero_of_neg ha hE
    rw [κ.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero μ hform,
      κ'.logSobolevConstant_eq_zero_of_forall_dirichletForm_eq_zero ν hform', mul_zero]

end ProbabilityTheory.Kernel
