/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Support.Bounded
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Spectral limits and trace moments

The `k`-th moment of the empirical spectral measure of a Hermitian matrix `A` is its normalized
trace moment `(card n)⁻¹ * tr (A ^ k)`. This file passes between weak convergence of the empirical
spectral measures of a family of Hermitian matrices, whose sizes may vary, and convergence of their
normalized trace moments.

## Main results

* `TauCeti.tendsto_normalized_trace_pow_of_tendsto_spectralMeasure`,
  `TauCeti.ae_norm_le_of_tendsto_spectralMeasure`,
  `TauCeti.isCompact_support_of_tendsto_spectralMeasure`: if the operator norms are uniformly
  bounded, weak convergence implies convergence of all normalized trace moments, and the bound
  passes to the weak limit, which therefore has compact support.
* `TauCeti.tendsto_spectralMeasure_of_tendsto_normalized_trace_pow`: convergence of all normalized
  trace moments to those of a compactly supported probability measure implies weak convergence,
  with no bound on the norms.
* `TauCeti.ae_nonneg_of_tendsto_spectralMeasure`: weak limits of empirical spectral measures of
  positive-semidefinite matrices are concentrated on `[0, ∞)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, §2.1.
-/

public section

open Filter Matrix MeasureTheory
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 T : Type*} [RCLike 𝕜] {l : Filter T} {n : T → Type*} [∀ t, Fintype (n t)]
  [∀ t, DecidableEq (n t)] [∀ t, Nonempty (n t)] {A : ∀ t, Matrix (n t) (n t) 𝕜}
  {hA : ∀ t, (A t).IsHermitian} {μ : ProbabilityMeasure ℝ}

/-- A weak limit of the empirical spectral measures of Hermitian matrices of operator norm at most
`D` is concentrated on `‖x‖ ≤ D`. -/
theorem ae_norm_le_of_tendsto_spectralMeasure [l.NeBot] {D : ℝ} (hD : ∀ᶠ t in l, ‖A t‖ ≤ D)
    (h : Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure ℝ), ‖x‖ ≤ D :=
  ProbabilityMeasure.measure_compl_eq_zero_of_tendsto
    (isClosed_le continuous_norm continuous_const)
    (hD.mono fun t ht ↦ (hA t).ae_norm_le_l2_opNorm_spectralMeasure.mono fun _ hx ↦ hx.trans ht) h

/-- A weak limit of the empirical spectral measures of Hermitian matrices of uniformly bounded
operator norm has compact support. -/
theorem isCompact_support_of_tendsto_spectralMeasure [l.NeBot] {D : ℝ}
    (hD : ∀ᶠ t in l, ‖A t‖ ≤ D)
    (h : Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 μ)) :
    IsCompact (μ : Measure ℝ).support :=
  Measure.isCompact_support_of_ae_norm_le (ae_norm_le_of_tendsto_spectralMeasure hD h)

/-- A weak limit of the empirical spectral measures of positive-semidefinite matrices is
concentrated on the nonnegative reals. -/
theorem ae_nonneg_of_tendsto_spectralMeasure [l.NeBot] (hpos : ∀ᶠ t in l, (A t).PosSemidef)
    (h : Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x :=
  ProbabilityMeasure.measure_compl_eq_zero_of_tendsto (K := Set.Ici 0) isClosed_Ici
    (by filter_upwards [hpos] with t ht using ht.ae_mem_Ici_spectralMeasure) h

/-- **Trace moments along weak spectral limits.** If the empirical spectral measures of Hermitian
matrices of uniformly bounded operator norm converge weakly to `μ`, then the normalized trace of
every power converges to the corresponding moment of `μ`. -/
theorem tendsto_normalized_trace_pow_of_tendsto_spectralMeasure {D : ℝ}
    (hD : ∀ᶠ t in l, ‖A t‖ ≤ D)
    (h : Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 μ)) (k : ℕ) :
    Tendsto (fun t ↦ (Fintype.card (n t) : 𝕜)⁻¹ * (A t ^ k).trace) l
      (𝓝 ((∫ x, x ^ k ∂(μ : Measure ℝ) : ℝ) : 𝕜)) := by
  simp only [← ofReal_integral_pow_spectralMeasure _ (hA _)]
  refine (RCLike.continuous_ofReal.tendsto _).comp
    (ProbabilityMeasure.tendsto_integral_pow_of_tendsto h (isCompact_closedBall 0 D)
      (hD.mono fun t ht ↦ (hA t).ae_norm_le_l2_opNorm_spectralMeasure.mono fun _ hx ↦
        mem_closedBall_zero_iff.2 (hx.trans ht)) k)

/-- **The method of moments for empirical spectral measures.** If the normalized trace of every
power of a family of Hermitian matrices converges to the corresponding moment of a compactly
supported probability measure `μ`, then the empirical spectral measures converge weakly to `μ`. -/
theorem tendsto_spectralMeasure_of_tendsto_normalized_trace_pow {K : Set ℝ} (hK : IsCompact K)
    (hμK : (μ : Measure ℝ) Kᶜ = 0)
    (h : ∀ k : ℕ, Tendsto (fun t ↦ (Fintype.card (n t) : 𝕜)⁻¹ * (A t ^ k).trace) l
      (𝓝 ((∫ x, x ^ k ∂(μ : Measure ℝ) : ℝ) : 𝕜))) :
    Tendsto (fun t ↦ (A t).spectralMeasure (hA t)) l (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow hK hμK
    (fun k ↦ .of_forall fun t ↦ integrable_spectralMeasure _ _ _) fun k ↦
      (tendsto_ofReal_iff' (𝕜 := 𝕜)).1 ?_
  exact (h k).congr fun t ↦ (ofReal_integral_pow_spectralMeasure _ (hA t) k).symm

end TauCeti
