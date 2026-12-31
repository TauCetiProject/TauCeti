/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.OddPfaffian
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# The eigenvalues of the Gaussian orthogonal ensemble of odd size

The eigenvalues of a matrix of the Gaussian orthogonal ensemble of odd size `2m + 1` have the
Pfaffian correlation functions `pf [K(yᵢ, yⱼ)]` of the kernel
`K = TauCeti.Probability.goeOddKernel m`. In particular the expected number of eigenvalues in a
window `B` is `∫_B K(x, x)₀₁ dx`, the probability that no eigenvalue lies in `B` is the Fredholm
Pfaffian of `K` on `B`, and the distribution function of the largest eigenvalue at `t` is the
Fredholm Pfaffian of `K` on `(t, ∞)`. These are the statements of
`TauCeti.Probability.RandomMatrices.GaussianEnsemble.Pfaffian` for even sizes.

## Main results

* `TauCeti.Probability.lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure_odd`: the
  correlation functions of the eigenvalues.
* `TauCeti.Probability.lintegral_particleCount_orderedEigenvalues_goeMeasure_odd`: the density of
  the eigenvalues.
* `TauCeti.Probability.measureReal_goeMeasure_odd_particleCount_orderedEigenvalues_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.measureReal_goeMeasure_odd_forall_orderedEigenvalues_le` and
  `ProbabilityTheory.HasLaw.measureReal_iSup_eigenvalues_gaussianEnsemble_one_odd_le`: the
  distribution function of the largest eigenvalue.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* P. J. Forrester and A. Mays, *A method to calculate correlation functions for `β = 1` random
  matrices of odd size*, J. Stat. Phys. 134 (2009), 443–462.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Set selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {m k : ℕ}

/-- **The correlation functions of the GOE eigenvalues in odd size are Pfaffians.** For the GOE of
size `2m + 1` with eigenvalues `λ` and every measurable `f ≥ 0`, the expected sum of `f (λ ∘ a)`
over the injective choices `a` of `k` indices is `∫ f(y) pf [K(yᵢ, yⱼ)] dy` for the odd GOE
kernel `K`. -/
theorem lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure_odd
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, ∑ a : Fin k ↪ Fin (2 * m + 1), f (orderedEigenvalues H ∘ a) ∂goeMeasure (2 * m + 1) =
      ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian (goeOddKernel m) y) := by
  rw [lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure_eq_hermiteBetaEnsemble hf,
    (isConsistentDensity_hermiteBetaEnsemble_one_odd m).lintegral_sum_embedding_comp hf, volume_pi]

/-- **The density of the GOE eigenvalues in odd size.** For the GOE of size `2m + 1`, the expected
number of eigenvalues in a measurable window `B` is the integral over `B` of the diagonal
`K(x, x)₀₁` of the odd GOE kernel `K`. -/
theorem lintegral_particleCount_orderedEigenvalues_goeMeasure_odd {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ H, particleCount (orderedEigenvalues H) B ∂goeMeasure (2 * m + 1) =
      ∫⁻ y in B, ENNReal.ofReal (goeOddKernel m y y 0 1) := by
  have hc : Measurable fun k : ℕ ↦ (k : ℝ≥0∞) := measurable_of_countable _
  rw [← lintegral_particleCount_hermiteBetaEnsemble_one_odd m hB]
  exact ((identDistrib_particleCount_orderedEigenvalues_goeMeasure hB).comp hc).lintegral_eq

/-- **Gap probabilities of the GOE in odd size.** For the GOE of size `2m + 1`, no eigenvalue lies
in the measurable window `B` with probability the Fredholm Pfaffian of the odd GOE kernel on
`B`. -/
theorem measureReal_goeMeasure_odd_particleCount_orderedEigenvalues_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) :
    (goeMeasure (2 * m + 1)).real {H | particleCount (orderedEigenvalues H) B = 0} =
      fredholmPfaffian (goeOddKernel m) (volume.restrict B) := by
  rw [← measureReal_hermiteBetaEnsemble_one_odd_particleCount_eq_zero m hB]
  exact congrArg ENNReal.toReal <| (identDistrib_particleCount_orderedEigenvalues_goeMeasure
    hB).measure_mem_eq (measurableSet_singleton 0)

/-- **The distribution function of the largest GOE eigenvalue in odd size.** For the GOE of size
`2m + 1`, all eigenvalues are at most `t` with probability the Fredholm Pfaffian of the odd GOE
kernel on `(t, ∞)`. -/
theorem measureReal_goeMeasure_odd_forall_orderedEigenvalues_le (m : ℕ) (t : ℝ) :
    (goeMeasure (2 * m + 1)).real {H | ∀ i, orderedEigenvalues H i ≤ t} =
      fredholmPfaffian (goeOddKernel m) (volume.restrict (Ioi t)) := by
  rw [← measureReal_goeMeasure_odd_particleCount_orderedEigenvalues_eq_zero measurableSet_Ioi]
  simp only [particleCount_eq_zero_iff, mem_Ioi, not_lt]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

/-- **The distribution function of the largest GOE eigenvalue in odd size, in Gaussian
coordinates.** Let `G` have independent standard Gaussian coordinates, so that
`gaussianEnsemble 1 (2 * m + 1) G` is a GOE matrix of size `2m + 1`. Its largest eigenvalue is at
most `t` with probability the Fredholm Pfaffian of the odd GOE kernel on `(t, ∞)`. -/
theorem measureReal_iSup_eigenvalues_gaussianEnsemble_one_odd_le {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (t : ℝ) :
    P.real {ω | ⨆ i, (isHermitian_gaussianEnsemble 1 (2 * m + 1) (G ω)).eigenvalues i ≤ t} =
      fredholmPfaffian (goeOddKernel m) (volume.restrict (Ioi t)) := by
  rw [hG.measureReal_iSup_eigenvalues_gaussianEnsemble_le (.inl rfl), Nat.cast_one,
    ← measureReal_hermiteBetaEnsemble_one_odd_particleCount_eq_zero m measurableSet_Ioi]
  simp only [particleCount_eq_zero_iff, mem_Ioi, not_lt]

end ProbabilityTheory.HasLaw
