/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel

/-!
# The relative entropy of diagonal matrices

This file identifies the relative entropy of diagonal matrices with the Kullback–Leibler divergence
of finite measures, and compares the relative entropy of two positive semidefinite matrices with
that of their diagonals.

The diagonal of a density matrix is the distribution of the outcome of a measurement in the
standard basis. The two results together bound the divergence of the outcome distributions of two
states by the relative entropy of the states.

## Main results

* `Matrix.relativeEntropy_diagonal_measureReal`: for finite measures `μ` and `ν` on a finite type,
  the relative entropy of the diagonal matrices of their point masses is `klDiv μ ν`, plus the
  difference of the total masses.
* `Matrix.PosSemidef.relativeEntropy_diagonal_diag_le`: for positive semidefinite complex matrices
  `ρ` and `σ`, passing to the diagonals does not increase the relative entropy.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Section 5.2 (quantum entropy).
-/

public section

open MeasureTheory InformationTheory
open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The relative entropy of diagonal matrices is a Kullback–Leibler divergence.** For finite
measures `μ` and `ν` on a finite type with measurable singletons,
`D(diagonal μ ‖ diagonal ν) = klDiv μ ν + (μ univ - ν univ)`, where `diagonal μ` has the entries
`μ {i}`. The last term undoes the mass correction in `klDiv`, and vanishes for measures of equal
mass. Both sides are `⊤` when `μ` is not absolutely continuous with respect to `ν`. -/
theorem relativeEntropy_diagonal_measureReal {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace n]
    [MeasurableSingletonClass n] (μ ν : Measure n) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    relativeEntropy (diagonal fun i ↦ (μ.real {i} : 𝕜)) (diagonal fun i ↦ (ν.real {i} : 𝕜)) =
      klDiv μ ν + ((μ.real Set.univ - ν.real Set.univ : ℝ) : EReal) := by
  by_cases h : μ ≪ ν
  · have h₀ (i : n) (hi : ν.real {i} = 0) : μ.real {i} = 0 :=
      (measureReal_eq_zero_iff).2 (h ((measureReal_eq_zero_iff).1 hi))
    have hpsd (κ : Measure n) : (diagonal fun i ↦ (κ.real {i} : 𝕜)).PosSemidef :=
      .diagonal fun i ↦ RCLike.ofReal_nonneg.2 measureReal_nonneg
    -- Klein's inequality shows that the real expression inside `klDiv` is nonnegative.
    have hK := (hpsd μ).re_trace_sub_trace_le_relativeEntropy (hpsd ν)
    rw [relativeEntropy_diagonal_ofReal h₀] at hK ⊢
    simp only [EReal.coe_le_coe_iff, trace_diagonal, ← RCLike.ofReal_sum, ← RCLike.ofReal_sub,
      RCLike.ofReal_re, sum_measureReal_singleton, Finset.coe_univ] at hK
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton h, EReal.coe_ennreal_ofReal,
      max_eq_left (by linarith), ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  · rw [klDiv_of_not_ac h, EReal.coe_ennreal_top, EReal.top_add_coe, relativeEntropy_eq_top_iff,
      ker_mulVecLin_diagonal_le_iff]
    refine fun hk ↦ h (TauCeti.absolutelyContinuous_of_forall_singleton_eq_zero fun i hi ↦ ?_)
    simpa [measureReal_eq_zero_iff] using hk i (by simp [measureReal_def, hi]) i

/-- **Measurement in the standard basis does not increase the relative entropy.** For positive
semidefinite complex matrices `ρ` and `σ`, the relative entropy of the diagonal parts of `ρ` and
`σ` is at most that of `ρ` and `σ`. Either side may be `⊤`. -/
theorem PosSemidef.relativeEntropy_diagonal_diag_le {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    relativeEntropy (diagonal ρ.diag) (diagonal σ.diag) ≤ relativeEntropy ρ σ := by
  have hdiag (τ : Matrix n n ℂ) :
      ∑ j, single j j 1 * τ * (single j j 1)ᴴ = diagonal τ.diag := by
    simp only [conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
    exact sum_single_eq_diagonal τ.diag
  rw [← hdiag ρ, ← hdiag σ]
  exact hρ.relativeEntropy_sum_mul_mul_conjTranspose_le
    (by simp [conjTranspose_single, sum_single_one]) hσ

end Matrix
