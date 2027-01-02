/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Spectral.Radius
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Kernel.Composition.Power

/-!
# The Gelfand limit of the mixing distance needs irreducibility

The identity kernel on two states fixes the uniform law. Its transition matrix is `1`, whose only
eigenvalue is `1`, so `λ⋆ = 0` and the absolute spectral gap is `γ⋆ = 1`. The chain never moves, so
its distance to the uniform law stays at `d(t) = 1 / 2` and `d(t) ^ (1 / t)` tends to `1`, not to
`λ⋆ = 0`. The identity kernel is not irreducible, so this shows that irreducibility cannot be
dropped from `ProbabilityTheory.Kernel.Invariant.tendsto_tvToStationary_rpow`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace TauCeti.Examples.GelfandLimit

/-- The identity kernel on two states has absolute spectral gap `1`: its only eigenvalue is `1`. -/
theorem absSpectralGap_id : (Kernel.id : Kernel (Fin 2) (Fin 2)).absSpectralGap = 1 := by
  refine Kernel.absSpectralGap_eq_one_of_subset ?_
  rw [Kernel.transitionMatrix_id, Matrix.map_one _ (map_zero _) (map_one _), spectrum.one_eq]

/-- The identity kernel on two states stays at distance `1 / 2` from the uniform law. -/
theorem tvToStationary_id (t : ℕ) :
    (Kernel.id : Kernel (Fin 2) (Fin 2)).tvToStationary (uniformOn Set.univ) t = 1 / 2 := by
  -- The chain never moves, so its distance at time `t` is its distance at time `0`.
  have h0 : (Kernel.id : Kernel (Fin 2) (Fin 2)).tvToStationary (uniformOn Set.univ) t =
      (Kernel.id : Kernel (Fin 2) (Fin 2)).tvToStationary (uniformOn Set.univ) 0 := by
    simp only [Kernel.tvToStationary_def, ← Kernel.one_def, one_pow]
  rw [h0, Kernel.tvToStationary_zero]
  norm_num [Measure.real, uniformOn_univ]

/-- **Irreducibility is needed in the Gelfand limit.** For the identity kernel on two states and
its stationary uniform law, `d(t) ^ (1 / t)` does not tend to `1 - γ⋆ = 0`. -/
theorem not_tendsto_tvToStationary_rpow :
    ¬ Tendsto (fun t : ℕ ↦
        (Kernel.id : Kernel (Fin 2) (Fin 2)).tvToStationary (uniformOn Set.univ) t ^ (1 / t : ℝ))
      atTop (𝓝 (1 - (Kernel.id : Kernel (Fin 2) (Fin 2)).absSpectralGap)) := by
  intro h
  have hone := (Real.tendsto_const_rpow_inv_atTop (B := 1 / 2) (by norm_num)).comp
    tendsto_natCast_atTop_atTop
  simp only [tvToStationary_id, absSpectralGap_id, sub_self, one_div] at h
  simp only [Function.comp_def, one_div] at hone
  exact one_ne_zero (tendsto_nhds_unique hone h)

end TauCeti.Examples.GelfandLimit
