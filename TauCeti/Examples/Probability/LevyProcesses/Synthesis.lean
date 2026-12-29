/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.LargeJumpSum
public import TauCeti.Probability.LevyProcesses.ShellSum
import TauCeti.Examples.Probability.LevyProcesses.CompensatedSmallJumps
import TauCeti.Probability.LevyProcesses.Synthesis

/-!
# Examples: the Lévy–Itô synthesis

The Lévy process `b t + σ B_t + M_t + L_t` built from a triplet `(b, σ², ν)`, a Brownian motion `B`
and a Poisson random measure `N` of intensity `ds ⊗ ν`, in two cases where it is known.

* For the triplet `(0, 1, 0)` there are no jumps, and the process is `B`.
* For the triplet `(r, 0, r δ₁)` of the Poisson law of mean `r`, the process counts the points of
  `N` up to time `t`. The jumps have size exactly `1`, so they belong to the compensated sum `M`,
  and the drift `r t` of the triplet cancels their compensator.

## References

* R. L. Schilling, *An introduction to Lévy and Feller processes*, arXiv:1603.00251v2, Theorem 7.5.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

namespace TauCeti.Examples.Synthesis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ)}
  {B : ℝ≥0 → Ω → ℝ}

/-- **Brownian motion.** For the triplet `(0, 1, 0)`, almost surely the synthesis is the Brownian
motion it starts from. -/
example (hN : IsPoissonRandomMeasure P N (nnvolume.prod (LevyTriplet.gaussian 0 1).levyMeasure)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (LevyTriplet.gaussian 0 1).drift * t +
      √((LevyTriplet.gaussian 0 1).gaussVar : ℝ) * B t ω +
      compensatedSmallJumps N (LevyTriplet.gaussian 0 1).levyMeasure t ω + largeJumpSum N t ω =
        B t ω := by
  rw [LevyTriplet.gaussian_levyMeasure, Measure.prod_zero] at hN
  filter_upwards [hN.ae_eq_zero_measure] with ω hω t
  have hM : compensatedSmallJumps N (0 : Measure ℝ) t ω = 0 :=
    compensatedSmallJumps_eq_of_tendsto (by simp [compensatedShellSum_def, hω])
  simp [hM, largeJumpSum_def, hω]

/-- **The Poisson process.** For the triplet `(r, 0, r δ₁)`, almost surely, for all `t`, the
synthesis is at time `t` the number of points of `N` in `(0, t] × ℝ`. -/
theorem ae_eq_real_Ioc_prod_of_poisson {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (LevyTriplet.poisson r).levyMeasure)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (LevyTriplet.poisson r).drift * t +
      √((LevyTriplet.poisson r).gaussVar : ℝ) * B t ω +
      compensatedSmallJumps N (LevyTriplet.poisson r).levyMeasure t ω + largeJumpSum N t ω =
        (N ω).real (Ioc 0 t ×ˢ univ) := by
  rw [LevyTriplet.poisson_levyMeasure] at hN ⊢
  -- All marks are equal to `1`, so there are no large jumps.
  have h1 : (nnvolume.prod (r • Measure.dirac (1 : ℝ))) (univ ×ˢ {1}ᶜ) = 0 := by
    simp [Measure.prod_prod]
  filter_upwards [hN.ae_eq_zero h1,
    CompensatedSmallJumps.ae_compensatedShellSum_eq_and_compensatedSmallJumps_eq_of_smul_dirac_one
      hN] with ω hω hM t
  have hL : largeJumpSum N t ω = 0 := by
    rw [largeJumpSum_def]
    refine setIntegral_measure_zero _ (measure_mono_null (prod_mono (subset_univ _) ?_) hω)
    intro x hx
    aesop
  rw [hL, (hM t).2, LevyTriplet.poisson_drift, LevyTriplet.poisson_gaussVar, NNReal.coe_zero,
    Real.sqrt_zero]
  ring

/-- **The number of points is Poisson.** Let `N` be a Poisson random measure of intensity
`r ds ⊗ δ₁`, and assume that the probability space also carries a pre-Brownian motion `B` whose path
is independent of `N`. Then the number of points of `N` in `(0, 1] × ℝ` has the Poisson law of mean
`r`. The synthesis recovers this law from the triplet `(r, 0, r δ₁)`. The theorem on the synthesis
needs `B`, although `B` has coefficient `0` here. -/
example {r : ℝ≥0}
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod (LevyTriplet.poisson r).levyMeasure))
    (hB : IsPreBrownianReal B P) (hBN : IndepFun (fun ω t ↦ B t ω) N P) :
    P.map (fun ω ↦ (N ω).real (Ioc 0 1 ×ˢ univ)) =
      (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
  rw [← hasLevyTriplet_poisson_iff]
  convert hN.hasLevyTriplet_map_drift_add_brownian_add_jumps hB hBN using 1
  refine Measure.map_congr ?_
  filter_upwards [ae_eq_real_Ioc_prod_of_poisson (B := B) hN] with ω hω
  simpa using (hω 1).symm

end TauCeti.Examples.Synthesis
