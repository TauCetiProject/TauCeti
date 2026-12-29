/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.FreeProbability.Distribution.Convergence
public import TauCeti.Probability.FreeProbability.Law.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments

/-!
# Spectral limits identified by a noncommutative law

If the normalized trace moments `(card n)⁻¹ * tr (A ^ k)` of a family of Hermitian matrices, whose
sizes may vary, converge to the moments of a self-adjoint element of a C⋆-algebra under a positive
functional, then the empirical spectral measures converge weakly to the law of that element
(`IsSelfAdjoint.tendsto_spectralMeasure_of_law_eq`). This turns convergence in moments of random
matrices to elements of a noncommutative probability space into a limit theorem for their spectra.
In particular, if families of matrices converge in star moments, under the normalized traces, to a
family `b` in such an algebra, then for every self-adjoint star polynomial `p` the empirical
spectral measures of `p` evaluated at the matrices converge weakly to the law of `p(b)`
(`TauCeti.TendstoInStarMoments.tendsto_spectralMeasure_lift_of_law_eq`).

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §5.4.
-/

public section

open Filter Matrix MeasureTheory TauCeti
open scoped ComplexOrder Topology

namespace IsSelfAdjoint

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
  refine tendsto_spectralMeasure_of_tendsto_normalized_trace_pow (𝕜 := ℂ)
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) b)
    (hρ ▸ φ.law_compl_spectrum b) fun k ↦ ?_
  rw [← hρ, RCLike.ofReal_eq_complex_ofReal, φ.ofReal_integral_pow_law hb]
  exact h k

end IsSelfAdjoint

namespace TauCeti

/-- **Spectral limits of self-adjoint star polynomials.** Let `φ` be a positive linear functional on
a C⋆-algebra, and let the families `a t` of matrices converge in star moments, under the normalized
traces, to the family `b` under `φ`. If `p` is a self-adjoint star polynomial and the law of `p(b)`
under `φ` is the probability measure `ρ`, then the empirical spectral measures of the matrices
`p(a t)` converge weakly to `ρ`. -/
theorem TendstoInStarMoments.tendsto_spectralMeasure_lift_of_law_eq {T κ : Type*} {l : Filter T}
    {n : T → Type*} [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)] [∀ t, Nonempty (n t)]
    {a : ∀ t, κ → Matrix (n t) (n t) ℂ} {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {φ : C →ₚ[ℂ] ℂ} {b : κ → C}
    (h : TendstoInStarMoments (A := fun t ↦ Matrix (n t) (n t) ℂ)
      (fun t ↦ (Fintype.card (n t) : ℂ)⁻¹ • traceLinearMap (n t) ℂ ℂ) a l φ.toLinearMap b)
    {p : StarPolynomial ℂ κ} (hp : IsSelfAdjoint p) {ρ : ProbabilityMeasure ℝ}
    (hρ : φ.law (StarPolynomial.lift b p) = ρ) :
    Tendsto (fun t ↦ (StarPolynomial.lift (a t) p).spectralMeasure
      (hp.map (StarPolynomial.lift (a t))).isHermitian) l (𝓝 ρ) := by
  refine (hp.map (StarPolynomial.lift b)).tendsto_spectralMeasure_of_law_eq hρ fun k ↦ ?_
  simpa only [starDistribution_apply, map_pow, LinearMap.smul_apply, traceLinearMap_apply,
    smul_eq_mul, PositiveLinearMap.coe_toLinearMap] using h.tendsto_starDistribution (p ^ k)

end TauCeti
