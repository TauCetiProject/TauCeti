/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Intertwiner.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousVectors
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Operators whose conjugates are continuous in the operator norm

Let `π` and `ρ` be strongly continuous representations of a group `G` on normed spaces `V` and `W`.
The conjugates `ρ g ∘ T ∘ π g⁻¹` of a bounded operator `T : V →L[𝕜] W` depend continuously on `g`
at each vector, but in general not in the operator norm: for the translations of `L²(ℝ/ℤ)` and
multiplication by the indicator function of a proper interval, distinct conjugates by small
translations have distance `1`. The operators for which they do are the continuous vectors
`(linHom π ρ).continuousVectors` of the Hom representation.

For locally compact `G` they form a closed subspace of `V →L[𝕜] W`
(`ContRepresentation.isClosed_continuousVectors_linHom`). This file proves that for compact `G` the
Haar average of such an operator, which is defined vector by vector
(`ContRepresentation.averageOperator`), is a Bochner integral of operators,

`averageOperator π hπ ρ hρ T = ∫ g, ρ g ∘ T ∘ π g⁻¹ ∂(haarProb G)`

(`ContRepresentation.averageOperator_eq_integral_linHom`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averages of operators whose conjugates by a compact group are
  continuous in the operator norm).
-/

public section

open MeasureTheory TauCeti

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W}
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ W]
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
