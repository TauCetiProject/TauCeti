/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The Cramér–Wold device: finite measures are determined by their real projections

On a complete second-countable real normed space `E`, the characteristic function of a measure
`μ` at a continuous linear functional `L` is the characteristic function at `1` of the image of
`μ` under `L`. So two finite measures on `E` agree as soon as all their one-dimensional
projections `L` have the same law. This is the measure-level Cramér–Wold device.

On a real inner product space every continuous linear functional is `x ↦ ⟪x, t⟫_ℝ`, so it is
enough to compare the images under these projections. On `ℂ`, regarded as a two-dimensional real
inner product space, `⟪z, t⟫_ℝ = Re (conj t * z)`, so two finite measures on `ℂ` agree as soon as
all their real projections `Re (w * ·)` have the same law. This identifies complex laws, such as
rotation-invariant laws, from the scalar laws of their real projections.

## Main results

* `MeasureTheory.Measure.ext_of_map_dual`: two finite measures on a complete second-countable
  real normed space whose images under every continuous linear functional agree are equal.
* `MeasureTheory.Measure.ext_of_map_inner`: two finite measures on a complete second-countable
  real inner product space whose images under every projection `x ↦ ⟪x, t⟫_ℝ` agree are equal.
* `MeasureTheory.Measure.ext_of_map_re_mul`: two finite measures on `ℂ` whose images under every
  real projection `z ↦ Re (w * z)` agree are equal.

## References

* H. Cramér and H. Wold, *Some theorems on distribution functions*, J. London Math. Soc. **11**
  (1936), 290–294.
-/

public section

open ComplexConjugate
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **Cramér–Wold device.** Two finite measures on a complete second-countable real normed space
are equal if their images under every continuous linear functional agree. -/
theorem ext_of_map_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : StrongDual ℝ E, μ.map L = ν.map L) : μ = ν :=
  ext_of_charFunDual <| funext fun L ↦ by
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, h]

/-- **Cramér–Wold device on an inner product space.** Two finite measures on a complete
second-countable real inner product space are equal if, for every `t`, their images under the
projection `x ↦ ⟪x, t⟫_ℝ` agree. -/
theorem ext_of_map_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : E, μ.map (⟪·, t⟫) = ν.map (⟪·, t⟫)) : μ = ν := by
  refine ext_of_map_dual fun L ↦ ?_
  -- By the Riesz representation, `L` is the projection onto `t = (toDual ℝ E).symm L`.
  have hL : ⇑L = (⟪·, (InnerProductSpace.toDual ℝ E).symm L⟫) := by
    funext x
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [hL, h]

/-- **Cramér–Wold device on `ℂ`.** Two finite measures on `ℂ` are equal if, for every `w : ℂ`,
their images under the real projection `z ↦ Re (w * z)` agree. -/
theorem ext_of_map_re_mul {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : ℂ, μ.map (fun z ↦ (w * z).re) = ν.map (fun z ↦ (w * z).re)) : μ = ν := by
  refine ext_of_map_inner fun t ↦ ?_
  -- The real inner product `⟪z, t⟫_ℝ` on `ℂ` is the projection `Re (conj t * z)`.
  have hinner : (fun z : ℂ ↦ ⟪z, t⟫) = fun z ↦ (conj t * z).re := by
    funext z
    simp [Complex.inner]
  rw [hinner, h]

end MeasureTheory.Measure
