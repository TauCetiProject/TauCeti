/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.FreeProbability.Law.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Probability.FreeProbability.Law.Continuity

/-!
# Spectral limits identified by a noncommutative law

If the normalized trace moments `(card n)⁻¹ * tr (A ^ k)` of a family of Hermitian matrices, whose
sizes may vary, converge to the moments of a self-adjoint element of a C⋆-algebra under a positive
functional, then the empirical spectral measures converge weakly to the law of that element
(`TauCeti.tendsto_spectralMeasure_of_law_eq`). This turns convergence in moments of random matrices
to elements of a noncommutative probability space into a limit theorem for their spectra.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

open Filter Matrix MeasureTheory
open scoped ComplexOrder Topology

namespace TauCeti

/-- **Spectral limits identified by a noncommutative law.** Let `φ` be a positive linear functional
on a C⋆-algebra and `b` a self-adjoint element whose law under `φ` is the probability measure `ρ`.
If the normalized trace of every power of a family of Hermitian matrices converges to the
corresponding moment `φ (b ^ k)`, then the empirical spectral measures converge weakly to `ρ`. -/
theorem tendsto_spectralMeasure_of_law_eq {T : Type*} {l : Filter T} {n : T → Type*}
    [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)] [∀ t, Nonempty (n t)]
    {A : ∀ t, Matrix (n t) (n t) ℂ} {hA : ∀ t, (A t).IsHermitian} {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {φ : C →ₚ[ℂ] ℂ} {b : C} (hb : IsSelfAdjoint b)
    {ρ : ProbabilityMeasure ℝ} (hρ : φ.law b = ρ)
    (h : ∀ k : ℕ, Tendsto (fun t ↦ (Fintype.card (n t) : ℂ)⁻¹ * (A t ^ k).trace) l
      (𝓝 (φ (b ^ k)))) :
    Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 ρ) := by
  refine tendsto_spectralMeasure_of_tendsto_trace_pow (𝕜 := ℂ)
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) b)
    (hρ ▸ φ.law_compl_spectrum b) fun k ↦ ?_
  rw [← hρ, RCLike.ofReal_eq_complex_ofReal, φ.ofReal_integral_pow_law hb]
  exact h k

end TauCeti
