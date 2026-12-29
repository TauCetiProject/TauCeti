/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LevyProcesses.LargeJumpSum
public import TauCeti.Probability.LevyProcesses.ShellSum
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

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal Topology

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
  -- All marks are equal to `1`.
  have h1 : (nnvolume.prod (LevyTriplet.poisson r).levyMeasure) (univ ×ˢ {1}ᶜ) = 0 := by
    simp [Measure.prod_prod]
  filter_upwards [hN.ae_eq_zero h1] with ω hω t
  have hae : ∀ᵐ p ∂N ω, p.2 = 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hω] with p hp
    simpa using hp
  have hsum (A : Set ℝ) :
      ∫ p in Ioc 0 t ×ˢ A, p.2 ∂N ω = (N ω).real (Ioc 0 t ×ˢ A) := by
    rw [integral_congr_ae (ae_restrict_of_ae hae)]
    simp
  have hset {A : Set ℝ} (h : (1 : ℝ) ∈ A) :
      (N ω).real (Ioc 0 t ×ˢ A) = (N ω).real (Ioc 0 t ×ˢ univ) := by
    refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with p hp
    simp [mem_prod, hp, h]
  have hL : largeJumpSum N t ω = 0 := by
    rw [largeJumpSum_def]
    refine setIntegral_measure_zero _ (measure_mono_null (prod_mono (subset_univ _) ?_) hω)
    intro x hx
    aesop
  have hM : compensatedSmallJumps N (LevyTriplet.poisson r).levyMeasure t ω =
      (N ω).real (Ioc 0 t ×ˢ univ) - t * r := by
    refine compensatedSmallJumps_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmem : (1 : ℝ) ∈ smallJumpShell n := by
      rw [mem_smallJumpShell, abs_one]
      exact ⟨inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.lt_add_of_pos_left hn), le_rfl⟩
    rw [compensatedShellSum_def, hsum, hset hmem, LevyTriplet.poisson_levyMeasure]
    have hδ : (Measure.dirac (1 : ℝ)).restrict (smallJumpShell n) = .dirac 1 :=
      Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff (measurableSet_smallJumpShell n)).2 hmem)
    simp [Measure.restrict_smul, hδ, NNReal.smul_def]
  rw [hL, hM, LevyTriplet.poisson_drift, LevyTriplet.poisson_gaussVar, NNReal.coe_zero,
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
