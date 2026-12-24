/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Convex.InnerApproximation
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# Compact tests for Ehrhard's inequality

Ehrhard's Gaussian interpolation inequality for all convex pairs is equivalent to its
restriction to compact convex pairs. No closedness or Borel measurability of the original
sets is required, and the interpolation weight may include either endpoint.

Compact convex subsets of the interiors approximate the two Gaussian masses from below.
Lower the two real CDF levels slightly, apply the compact inequality and use monotonicity
under inclusion of the interpolated sets. Continuity of the CDF then restores the levels.
In particular, the argument never evaluates a Gaussian quantile at mass zero or one.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. **53** (1983),
  281–301, Théorème 3.2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise ENNReal

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Ehrhard's Gaussian interpolation inequality holds for all convex pairs if and only if
it holds for compact convex pairs. The levels are arbitrary real lower bounds on the two
Gaussian masses, so masses one and interpolation weights zero and one are included. -/
theorem ehrhard_inequality_convex_iff_isCompact (θ : ℝ) :
    (∀ A B : Set E, Convex ℝ A → Convex ℝ B → ∀ a b : ℝ,
      cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A →
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real B →
      cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b) ≤
        (stdGaussian E).real (θ • A + (1 - θ) • B)) ↔
    (∀ A B : Set E, IsCompact A → IsCompact B → Convex ℝ A → Convex ℝ B → ∀ a b : ℝ,
      cdf (gaussianReal 0 1) a ≤ (stdGaussian E).real A →
      cdf (gaussianReal 0 1) b ≤ (stdGaussian E).real B →
      cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b) ≤
        (stdGaussian E).real (θ • A + (1 - θ) • B)) := by
  refine ⟨fun h A B _ _ ↦ h A B, ?_⟩
  intro h A B hA hB a b ha hb
  have happrox (ε : ℝ) (hε : 0 < ε) :
      cdf (gaussianReal 0 1) (θ * (a - ε) + (1 - θ) * (b - ε)) ≤
        (stdGaussian E).real (θ • A + (1 - θ) • B) := by
    have hlevel (c : ℝ) {S : Set E} (hS : Convex ℝ S)
        (hc : cdf (gaussianReal 0 1) c ≤ (stdGaussian E).real S) :
        ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K ⊆ S ∧
          cdf (gaussianReal 0 1) (c - ε) ≤ (stdGaussian E).real K := by
      have hlt := (strictMono_cdf_gaussianReal 0 one_ne_zero
        (sub_lt_self c hε)).trans_le hc
      have hen : ENNReal.ofReal (cdf (gaussianReal 0 1) (c - ε)) < stdGaussian E S := by
        exact (ENNReal.ofReal_lt_iff_lt_toReal (cdf_nonneg _ _) (measure_ne_top _ _)).mpr hlt
      obtain ⟨K, hK, hKc, hKS, hr⟩ := hS.exists_isCompact_convex_subset_lt_measure
        (stdGaussian_absolutelyContinuous_volume (E := E)) hen
      exact ⟨K, hK, hKc, hKS.trans interior_subset,
        ((ENNReal.ofReal_lt_iff_lt_toReal (cdf_nonneg _ _) (measure_ne_top _ _)).mp hr).le⟩
    obtain ⟨K, hK, hKc, hKA, haK⟩ := hlevel a hA ha
    obtain ⟨L, hL, hLc, hLB, hbL⟩ := hlevel b hB hb
    exact (h K L hK hL hKc hLc _ _ haK hbL).trans
      (measureReal_mono (add_subset_add (smul_set_mono hKA) (smul_set_mono hLB)))
  have hlim : Tendsto (fun ε : ℝ ↦
      cdf (gaussianReal 0 1) (θ * (a - ε) + (1 - θ) * (b - ε)))
      (𝓝[>] 0) (𝓝 (cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b))) := by
    have hc : Continuous (fun ε : ℝ ↦
        cdf (gaussianReal 0 1) (θ * (a - ε) + (1 - θ) * (b - ε))) :=
      (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.comp (by fun_prop)
    simpa only [sub_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ happrox ε hε)

end TauCeti.Probability
