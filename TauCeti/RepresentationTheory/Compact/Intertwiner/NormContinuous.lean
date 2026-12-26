/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousVectors
public import TauCeti.RepresentationTheory.Continuous.LinHom
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Operators whose conjugates are continuous in the operator norm

Let `π` and `ρ` be strongly continuous representations of a group `G` on normed spaces `V` and `W`.
The conjugates `ρ g ∘ T ∘ π g⁻¹` of a bounded operator `T : V →L[𝕜] W` depend continuously on `g`
at each vector, but in general not in the operator norm: for the translations of `L²(ℝ/ℤ)` and
multiplication by the indicator function of a proper interval, distinct conjugates by small
translations have distance `1`. The operators for which they do are the continuous vectors
`(linHom π ρ).continuousVectors` of the Hom representation.

This file proves that, for locally compact `G`, they form a closed subspace of `V →L[𝕜] W`
(`ContRepresentation.isClosed_continuousVectors_linHom`), and that for compact `G` the Haar average
of such an operator, which is defined vector by vector
(`ContRepresentation.averageOperator`), is a Bochner integral of operators,

`averageOperator π hπ ρ hρ T = ∫ g, ρ g ∘ T ∘ π g⁻¹ ∂(haarProb G)`

(`ContRepresentation.averageOperator_eq_integral_linHom`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averages of operators whose conjugates by a compact group are
  continuous in the operator norm).
-/

public section

open Filter MeasureTheory Topology TauCeti

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}

/-- **Norm continuity of conjugates is a closed condition.** For strongly continuous representations
`π` and `ρ` of a locally compact group, the operators `T` for which `g ↦ ρ g ∘ T ∘ π g⁻¹` is
continuous in the operator norm are closed in the operator norm. -/
theorem isClosed_continuousVectors_linHom [WeaklyLocallyCompactSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hρ : ∀ w, Continuous fun g ↦ ρ g w) :
    IsClosed ((linHom π ρ).continuousVectors : Set (V →L[𝕜] W)) := by
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  refine isClosed_continuousVectors fun g₀ ↦ ?_
  obtain ⟨K, hK, hKg⟩ := exists_compact_mem_nhds g₀
  obtain ⟨Cπ, hCπ0, hCπ⟩ := exists_norm_apply_le_of_isCompact_of_baire hπ hK.inv
  obtain ⟨Cρ, hCρ0, hCρ⟩ := exists_norm_apply_le_of_isCompact_of_baire hρ hK
  refine ⟨Cρ * Cπ, eventually_of_mem hKg fun g hg T ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [linHom_apply_apply]
  calc ‖ρ g (T (π g⁻¹ v))‖ ≤ Cρ * ‖T (π g⁻¹ v)‖ := hCρ g hg _
    _ ≤ Cρ * (‖T‖ * (Cπ * ‖v‖)) := by
      gcongr
      exact (T.le_opNorm _).trans (by gcongr; exact hCπ _ (Set.inv_mem_inv.2 hg) v)
    _ = Cρ * Cπ * ‖T‖ * ‖v‖ := by ring

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ W]
  [SMulCommClass ℝ 𝕜 W] [CompleteSpace W]

/-- **The Haar average as an integral of operators.** If the conjugates `ρ g ∘ T ∘ π g⁻¹` of an
operator `T` by a compact group are continuous in `g` in the operator norm, then the Haar average of
`T` is their Bochner integral in the Banach space of bounded operators. -/
theorem averageOperator_eq_integral_linHom (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hρ : ∀ w, Continuous fun g ↦ ρ g w) {T : V →L[𝕜] W}
    (hT : T ∈ (linHom π ρ).continuousVectors) :
    averageOperator π hπ ρ hρ T = ∫ g, linHom π ρ g T ∂haarProb G := by
  ext v
  rw [ContinuousLinearMap.integral_apply (φ := fun g ↦ linHom π ρ g T)
      (integrable_continuousMap G ⟨_, mem_continuousVectors.1 hT⟩),
    averageOperator_apply, ← integral_inv_eq_self _ (haarProb G)]
  simp only [linHom_apply_apply, inv_inv]

end ContRepresentation
