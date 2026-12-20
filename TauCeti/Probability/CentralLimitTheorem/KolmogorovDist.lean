/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Probability.Cdf.KolmogorovDist
import TauCeti.Probability.Cdf.Polya
import TauCeti.Probability.Moments.Sample.Studentized

/-!
# The central limit theorem in the Kolmogorov distance

For independent identically distributed real random variables `X 0, X 1, …` with mean `m` and
finite variance `v ≠ 0`, the distribution functions of `√n (Mₙ - m)`, where `Mₙ` is the mean of the
first `n` variables, converge uniformly to that of `N(0, v)`. This is the central limit
theorem together with Pólya's theorem: the limiting distribution function is continuous.

For `v = 0` the normalized errors vanish almost surely for `n ≠ 0` and the limit is the Dirac mass
at `0`, so the statement remains true, although the limiting distribution function is not
continuous.

## Main results

* `TauCeti.tendsto_kolmogorovDist_sqrt_mul_finiteMean_sub`: the central limit theorem for the
  sample mean of independent identically distributed square integrable real random variables,
  in the Kolmogorov distance.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Proposition 2.17
  and Lemma 2.11.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Central limit theorem for the sample mean in the Kolmogorov distance.** For independent,
identically distributed, square integrable real random variables `Z 0, Z 1, …`, the Kolmogorov
distance of the law of `√n (Mₙ - E[Z 0])`, with `Mₙ` the mean of the first `n` terms, to the
Gaussian law `N(0, Var[Z 0])` tends to `0`. For `Var[Z 0] = 0` that Gaussian law is the Dirac mass
at `0`. -/
theorem tendsto_kolmogorovDist_sqrt_mul_finiteMean_sub {Z : ℕ → Ω → ℝ} (hZ : MemLp (Z 0) 2 μ)
    (hind : iIndepFun Z μ) (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    Tendsto (fun n : ℕ ↦ kolmogorovDist
      (μ.map fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ Z i ω) - μ[Z 0]))
      (gaussianReal 0 Var[Z 0; μ].toNNReal)) atTop (𝓝 0) := by
  have := hind.isProbabilityMeasure
  by_cases hv : Var[Z 0; μ] = 0
  · -- The variables are almost surely equal to their mean, so for `n ≠ 0` both laws are `δ₀`.
    have hae : ∀ᵐ ω ∂μ, ∀ i, Z i ω = μ[Z 0] := ae_all_iff.2 fun i ↦
      (hident i).symm.ae_snd (p := fun t ↦ t = μ[Z 0]) (measurableSet_singleton _)
        (ae_eq_integral_of_variance_eq_zero hZ hv)
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have h0 : (fun ω ↦ √n * (finiteMean ℝ (fun i : Fin n ↦ Z i ω) - μ[Z 0])) =ᵐ[μ]
        fun _ ↦ 0 := by
      filter_upwards [hae] with ω hω
      simp [hω, finiteMean_eq_inv_smul_sum, hn]
    simp only [(hasLaw_dirac_of_ae_eq h0).map_eq, hv, Real.toNNReal_zero, gaussianReal_zero_var,
      kolmogorovDist_self]
  have hv' : Var[Z 0; μ].toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 ((variance_nonneg _ _).lt_of_ne' hv)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv'
  simpa only [Measure.map_id] using
    (tendstoInDistribution_sqrt_mul_finiteMean_sub HasLaw.id hZ hind hident).tendsto_kolmogorovDist
      (by simpa only [Measure.map_id] using Measure.continuous_cdf_of_noAtoms _)

end TauCeti
