/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.RandomSums.GaussianC0
public import TauCeti.Probability.RandomSums.BoundedSeries

/-!
# Gaussian truncations and copies of c₀

For every positive finite exponent, a real or complex Banach space contains no copy of
`c₀` exactly when every series with independent standard real Gaussian coefficients and
uniformly bounded `Lᵖ` truncations converges in `Lᵖ`. Any one fixed independent standard
Gaussian sequence on a probability space suffices to test this geometric property.
Real Gaussian coefficients act through the real scalars also when the Banach space is complex.

The converse uses the logarithmically weighted coordinate series in `c₀`; the forward
implication follows from convergence of bounded independent symmetric series. No
separability of the Banach space is required, and exponents below one are included.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Corollary 6.4.12, p. 42.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum)
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {g : ℕ → Ω → ℝ}

/-- **Gaussian truncation criterion for absence of c₀.** On a fixed probability space
carrying an independent standard real Gaussian sequence, a real or complex Banach space
has no bounded-below continuous linear embedding of `c₀` exactly when every Gaussian
series with uniformly bounded `Lᵖ` partial sums converges in `Lᵖ`. The exponent can be any
positive finite value. -/
theorem forall_tendsto_eLpNorm_partialSum_gaussianReal_smul_iff_forall_not_antilipschitzWith
    (hi : iIndepFun g μ) (hg : ∀ i, HasLaw (g i) (gaussianReal 0 1) μ)
    {p : ℝ≥0∞} (hp : 0 < p) (hptop : p ≠ ∞) :
    (∀ x : ℕ → E,
      (⨆ n, eLpNorm (partialSum (fun i ω ↦ (g i ω : 𝕜) • x i) n) p μ) < ∞ →
      ∃ S : Ω → E, MemLp S p μ ∧ Tendsto (fun n ↦ eLpNorm
        (partialSum (fun i ω ↦ (g i ω : 𝕜) • x i) n - S) p μ) atTop (𝓝 0)) ↔
      ∀ (T : C₀(ℕ, 𝕜) →L[𝕜] E) (K : ℝ≥0), ¬AntilipschitzWith K T := by
  borelize E
  refine ⟨fun h ↦ TauCeti.Probability.forall_not_antilipschitzWith_of_forall_tendsto_eLpNorm
    hi hg hp.ne' hptop (fun x hx ↦ ?_), fun hE x hbd ↦ ?_⟩
  · obtain ⟨S, -, hS⟩ := h x hx
    exact ⟨S, hS⟩
  have hu (i : ℕ) : Continuous fun t : ℝ ↦ (t : 𝕜) • x i :=
    RCLike.continuous_ofReal.smul continuous_const
  have hneg (i : ℕ) : IdentDistrib (fun ω ↦ -g i ω) (g i) μ μ := by
    have hn : HasLaw (fun ω ↦ -g i ω) (gaussianReal 0 1) μ := by
      simpa only [neg_zero, Pi.neg_def] using gaussianReal_neg (hg i)
    exact hn.identDistrib (hg i)
  have hind : iIndepFun (fun i ω ↦ (g i ω : 𝕜) • x i) μ :=
    hi.comp (fun i t ↦ (t : 𝕜) • x i) fun i ↦ (hu i).measurable
  obtain ⟨S, -, -, hSmem, hS⟩ :=
    hind.exists_memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded hE
      (fun i ↦ (hu i).comp_aestronglyMeasurable (hg i).aemeasurable.aestronglyMeasurable)
      (fun i ↦ by
        simpa only [Function.comp_def, RCLike.ofReal_neg, neg_smul] using
          (hneg i).comp (hu i).measurable) hp hptop hbd
  exact ⟨S, hSmem, hS⟩

end ProbabilityTheory.iIndepFun
