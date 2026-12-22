/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic
public import TauCeti.Analysis.Normed.Module.Exhaustion
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Metric

/-!
# An explicit complete metric on holomorphic functions

For an open set `U ⊆ ℂ`, the algebra `holomorphicFunctions U` carries the uniformity of compact
convergence inherited from `C(U, ℂ)`. This file realizes that uniformity by an explicit metric.
The stages are the explicit filled exhaustion of `U`,

`K n = closedBall 0 (n + 1) \ thickening (n + 1)⁻¹ Uᶜ`

(`TauCeti.filledExhaustion`, viewed in the subtype `U` through `IsOpen.filledCompactExhaustion`),
and the distance of `f` and `g` is

`d(f, g) = ∑_{n ≥ 0} 2^{-(n+1)} s_n / (1 + s_n)`, where `s_n = sup_{z ∈ K n} ‖f z - g z‖`,

the comparison distance `CompactExhaustion.compactConvergenceDist` of this exhaustion.
`TauCeti.HolomorphicFunctions.metricSpace U` is the resulting metric space structure. Its uniform
structure is the native one (`TauCeti.HolomorphicFunctions.metricSpace_toUniformSpace`), so it is
a complete metric (`TauCeti.HolomorphicFunctions.completeSpace_metricSpace`), and convergence in
`holomorphicFunctions U` is convergence to zero of `d`. The structure is a definition, not an
instance, so the canonical uniformity of `holomorphicFunctions U` stays the only one installed.
For `U = ℂ` every stage is a closed disc, and two constants `a`, `b` are at distance
`‖a - b‖ / (1 + ‖a - b‖)`; for instance constants differing by `1` are at distance `1 / 2`.

## References

* A. Rainer, *Advanced Complex Analysis*, §11, equation (11.2).
* J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., §VII.1.
-/

public section

namespace TauCeti

open Filter Set Topology TopologicalSpace

namespace HolomorphicFunctions

variable (U : Opens ℂ)

/-- The explicit metric on `holomorphicFunctions U`: the comparison distance
`∑_{n ≥ 0} 2^{-(n+1)} s_n / (1 + s_n)` of the filled exhaustion stages
`closedBall 0 (n + 1) \ thickening (n + 1)⁻¹ Uᶜ`, where `s_n` is the sup-distance on the `n`-th
stage. Its uniform structure is the uniformity of compact convergence. This is not an instance. -/
@[instance_reducible]
noncomputable def metricSpace : MetricSpace (holomorphicFunctions U) :=
  MetricSpace.induced Subtype.val Subtype.val_injective
    U.isOpen.filledCompactExhaustion.compactConvergenceMetricSpace

/-- The distance of `metricSpace U` is the comparison distance of the filled exhaustion of `U`. -/
@[simp]
theorem metricSpace_dist (f g : holomorphicFunctions U) :
    @dist _ (metricSpace U).toDist f g =
      U.isOpen.filledCompactExhaustion.compactConvergenceDist f.val g.val := by
  rw [← CompactExhaustion.compactConvergencePseudoMetricSpace_dist,
    ← CompactExhaustion.compactConvergenceMetricSpace_toPseudoMetricSpace]
  -- Mathlib has no lemma for the distance of `MetricSpace.induced`: by definition it is the
  -- ambient distance of the images under `Subtype.val`.
  rfl

/-- The metric `metricSpace U` induces the uniformity of compact convergence of
`holomorphicFunctions U`. -/
theorem metricSpace_toUniformSpace :
    (metricSpace U).toUniformSpace = (inferInstance : UniformSpace (holomorphicFunctions U)) := by
  -- Mathlib has no lemma for the uniform structure of `MetricSpace.induced`: by definition it is
  -- the pullback of the ambient one along `Subtype.val`.
  have h : (metricSpace U).toUniformSpace = UniformSpace.comap Subtype.val
      U.isOpen.filledCompactExhaustion.compactConvergenceMetricSpace.toUniformSpace := (rfl)
  rw [h, CompactExhaustion.compactConvergenceMetricSpace_toPseudoMetricSpace,
    CompactExhaustion.compactConvergencePseudoMetricSpace_toUniformSpace]
  -- The subtype uniformity `instUniformSpaceSubtype` is defined as this pullback.
  rfl

/-- The metric `metricSpace U` is complete. -/
theorem completeSpace_metricSpace : @CompleteSpace _ (metricSpace U).toUniformSpace := by
  rw [metricSpace_toUniformSpace]
  infer_instance

variable {U}

/-- Convergence in `holomorphicFunctions U` is convergence to zero of the explicit distance. -/
theorem tendsto_iff_compactConvergenceDist_tendsto_zero {ι : Type*} {p : Filter ι}
    {F : ι → holomorphicFunctions U} {f : holomorphicFunctions U} :
    Tendsto F p (𝓝 f) ↔
      Tendsto (fun i ↦ U.isOpen.filledCompactExhaustion.compactConvergenceDist (F i).val f.val)
        p (𝓝 0) := by
  rw [tendsto_subtype_rng]
  exact CompactExhaustion.tendsto_iff_compactConvergenceDist_tendsto_zero

/-- On `U = ℂ` every stage is a closed disc, so two constants `a` and `b` are at distance
`‖a - b‖ / (1 + ‖a - b‖)`. -/
theorem metricSpace_dist_algebraMap_top (a b : ℂ) :
    @dist _ (metricSpace ⊤).toDist (algebraMap ℂ (holomorphicFunctions ⊤) a)
        (algebraMap ℂ (holomorphicFunctions ⊤) b) = ‖a - b‖ / (1 + ‖a - b‖) := by
  have hK (n : ℕ) : ((⊤ : Opens ℂ).isOpen.filledCompactExhaustion n).Nonempty :=
    ⟨⟨0, trivial⟩, by
      simp only [Opens.coe_top, IsOpen.mem_filledCompactExhaustion_iff, filledExhaustion_univ,
        Metric.mem_closedBall, dist_self]
      positivity⟩
  have hconst (c : ℂ) : (algebraMap ℂ (holomorphicFunctions ⊤) c).val =
      ContinuousMap.const _ c := by
    ext
    simp
  rw [metricSpace_dist, hconst, hconst, ← dist_eq_norm]
  exact CompactExhaustion.compactConvergenceDist_const hK a b

end HolomorphicFunctions

end TauCeti
