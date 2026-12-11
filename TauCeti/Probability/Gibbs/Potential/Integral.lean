/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Potential.Specification

/-!
# Integrals against Gibbs distributions and kernels

Every function is integrable against a finite-volume Gibbs distribution. Its Bochner integral
is a finite Boltzmann-weighted sum (`TauCeti.Potential.integral_gibbsDistribution` and
`TauCeti.Potential.integral_gibbsDistribution_eq_sum_updateFinset`). These integrals satisfy
consistency under resampling a smaller volume
(`TauCeti.Potential.integral_gibbsDistribution_gibbsDistribution`).
`TauCeti.Potential.integral_gibbsKernel` transfers the formula to kernels on the full shift.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011, Section 2.1.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Potential

variable {I S : Type*} (Φ : Potential I S)

section Integral

variable [Finite S] [MeasurableSpace S] [Countable I] [MeasurableSingletonClass S]
  {E : Type*} [NormedAddCommGroup E]

/-- Every function is integrable for a finite-volume Gibbs distribution, a finite sum of Dirac
masses. -/
theorem integrable_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    Integrable f (Φ.gibbsDistribution Λ ω) := by
  rw [gibbsDistribution_eq_sum]
  exact integrable_finsetSum_measure.2 fun x _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating against `γ_Λ(· | ω)` is the weighted sum of the values at the configurations
equal to `ω` off `Λ`. -/
theorem integral_gibbsDistribution (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ω =
      ∑ x ∈ (Λ.finite_setOf_forall_notMem_eq ω).toFinset,
        (Real.exp (-Φ.hamiltonian Λ x) / Φ.partitionFunction Λ ω) • f x := by
  have hZ := Φ.partitionFunction_pos Λ ω
  rw [gibbsDistribution_eq_sum, integral_finsetSum_measure fun x _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

/-- **Integrals against the Gibbs distribution as sums over the spins in `Λ`.** The integral of
`f` under `γ_Λ(· | ω)` is the sum over `ζ : Λ → S` of `f (ζ ω_{Λᶜ})` with the Boltzmann weight
`exp (-H_Λ(ζ ω_{Λᶜ})) / Z_Λ(ω)`. -/
theorem integral_gibbsDistribution_eq_sum_updateFinset [Fintype S] [DecidableEq I]
    (Λ : Finset I) (ω : I → S) (f : (I → S) → E) :
    ∫ x, f x ∂Φ.gibbsDistribution Λ ω = ∑ ζ : Λ → S,
      (Real.exp (-Φ.hamiltonian Λ (updateFinset ω Λ ζ)) / Φ.partitionFunction Λ ω) •
        f (updateFinset ω Λ ζ) := by
  rw [integral_gibbsDistribution, Λ.sum_toFinset_setOf_forall_notMem_eq]

variable {Φ}

/-- **Consistency of the Gibbs distributions, for integrals.** For an absolutely summable
potential and `Λ ⊆ Δ`, `∫ (∫ f dγ_Λ(· | y)) dγ_Δ(y | ω) = ∫ f dγ_Δ(· | ω)`. -/
theorem integral_gibbsDistribution_gibbsDistribution (hΦ : Φ.IsAbsSummable) {Λ Δ : Finset I}
    (h : Λ ⊆ Δ) (ω : I → S) (f : (I → S) → E) :
    ∫ y, ∫ x, f x ∂Φ.gibbsDistribution Λ y ∂Φ.gibbsDistribution Δ ω =
      ∫ x, f x ∂Φ.gibbsDistribution Δ ω := by
  have hZ := Φ.partitionFunction_pos Δ ω
  have hμ : ∑ y ∈ (Δ.finite_setOf_forall_notMem_eq ω).toFinset,
      ENNReal.ofReal (Real.exp (-Φ.hamiltonian Δ y) / Φ.partitionFunction Δ ω) •
        Φ.gibbsDistribution Λ y = Φ.gibbsDistribution Δ ω := by
    ext A -
    rw [← lintegral_gibbsDistribution_gibbsDistribution hΦ h ω A, lintegral_gibbsDistribution]
    simp
  rw [integral_gibbsDistribution]
  conv_rhs => rw [← hμ]
  rw [integral_finsetSum_measure fun y _ ↦
    (Φ.integrable_gibbsDistribution Λ y f).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ.le)]

end Integral

section Kernel

variable {Φ} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable I]
  (Γ : Type*) [Group Γ] [MulAction Γ I] [TopologicalSpace S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrating against `γ_Λ(· | ω)` on the full shift is integrating against the Gibbs
distribution. -/
theorem integral_gibbsKernel (hΦ : Φ.IsAbsSummable) (Λ : Finset I) (ω : (⊤ : Subshift Γ I S))
    (f : (I → S) → E) :
    ∫ x, f x.val ∂gibbsKernel Γ hΦ Λ ω = ∫ x, f x ∂Φ.gibbsDistribution Λ ω.val := by
  rw [← map_val_gibbsKernel Γ hΦ Λ ω,
    (MeasurableEmbedding.subtypeVal Subshift.measurableSet_coe_top).integral_map]
  rfl

end Kernel

end TauCeti.Potential
