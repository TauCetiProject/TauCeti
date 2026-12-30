/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.RCLike.Extend
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.Comap

/-!
# The Cramér–Wold device: finite measures are determined by their real projections

On a second-countable real normed space `E`, the characteristic function of a measure `μ` at a
continuous linear functional `L` is the characteristic function at `1` of the image of `μ` under
`L`. So two finite measures on `E` agree as soon as all their one-dimensional projections `L`
have the same law. This is the measure-level Cramér–Wold device. Mathlib's uniqueness theorem for
characteristic functions asks for a complete space; here `E` need not be complete, since a Borel
measure on `E` is determined by its image in the completion.

On a real inner product space it is enough to compare the images under the functionals
`x ↦ ⟪x, t⟫_ℝ`, which are dense in the dual of the completion. On `𝕜 = ℝ` or `ℂ`, every real-linear
functional is the real part `re (w * ·)` of its `𝕜`-linear extension, so two finite measures on
`𝕜` agree as soon as all their real projections `re (w * ·)` have the same law. This identifies
complex laws, such as rotation-invariant laws, from the scalar laws of their real projections.

## Main results

* `MeasureTheory.Measure.ext_of_map_dual`: two finite measures on a second-countable real normed
  space whose images under every continuous linear functional agree are equal.
* `MeasureTheory.Measure.ext_of_map_inner`: two finite measures on a second-countable real inner
  product space whose images under every projection `x ↦ ⟪x, t⟫_ℝ` agree are equal.
* `MeasureTheory.Measure.ext_of_charFun_of_secondCountable`: two finite measures on a
  second-countable real semi-inner-product space with the same characteristic function are equal.
* `MeasureTheory.Measure.ext_of_map_re_mul`: two finite measures on an `RCLike` field `𝕜` whose
  images under every real projection `z ↦ re (w * z)` agree are equal.
* `MeasureTheory.Measure.ext_of_map_linearCombination`: two finite measures on `D → ℝ`, for an
  arbitrary set `D`, whose images under every finite linear combination of the coordinates agree
  are equal.

## References

* H. Cramér and H. Wold, *Some theorems on distribution functions*, J. London Math. Soc. **11**
  (1936), 290–294.
-/

public section

open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **Cramér–Wold device.** Two finite measures on a second-countable real normed space are equal
if their images under every continuous linear functional agree. -/
theorem ext_of_map_dual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : StrongDual ℝ E, μ.map L = ν.map L) : μ = ν := by
  borelize (UniformSpace.Completion E)
  have : SecondCountableTopology (UniformSpace.Completion E) :=
    UniformSpace.secondCountable_of_separable _
  refine map_injective_of_isInducing
    (UniformSpace.Completion.isUniformInducing_coe E).isInducing
    (ext_of_charFunDual <| funext fun L ↦ ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_map (by fun_prop) (UniformSpace.Completion.continuous_coe E).measurable,
    map_map (by fun_prop) (UniformSpace.Completion.continuous_coe E).measurable]
  have hL := h (L.comp UniformSpace.Completion.toComplL)
  rw [ContinuousLinearMap.coe_comp, UniformSpace.Completion.coe_toComplL] at hL
  rw [hL]

/-- **Cramér–Wold device on an inner product space.** Two finite measures on a second-countable
real inner product space are equal if, for every `t`, their images under the projection
`x ↦ ⟪x, t⟫_ℝ` agree. -/
theorem ext_of_map_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : E, μ.map (⟪·, t⟫) = ν.map (⟪·, t⟫)) : μ = ν := by
  borelize (UniformSpace.Completion E)
  have : SecondCountableTopology (UniformSpace.Completion E) :=
    UniformSpace.secondCountable_of_separable _
  have hcoe (ρ : Measure E) : AEMeasurable ((↑) : E → UniformSpace.Completion E) ρ :=
    (UniformSpace.Completion.continuous_coe E).aemeasurable
  -- The two characteristic functions on the completion are continuous and agree on `E`.
  refine map_injective_of_isInducing
    (UniformSpace.Completion.isUniformInducing_coe E).isInducing (ext_of_charFun ?_)
  refine UniformSpace.Completion.denseRange_coe.equalizer continuous_charFun continuous_charFun
    (funext fun t ↦ ?_)
  simp only [Function.comp_apply, charFun_map_eq_charFun_map_inner_one (hcoe _),
    UniformSpace.Completion.inner_coe, h]

/-- Two finite measures on a second-countable real semi-inner-product space with the same
characteristic function are equal. Unlike Mathlib's `MeasureTheory.Measure.ext_of_charFun`, the
space need not be normed or complete. -/
theorem ext_of_charFun_of_secondCountable {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : charFun μ = charFun ν) : μ = ν := by
  refine ext_of_map_inner fun t ↦ ext_of_charFun (funext fun r ↦ ?_)
  have hproj (ρ : Measure E) : charFun (ρ.map (⟪·, t⟫)) r = charFun ρ (r • t) := by
    rw [charFun_apply_real, charFun_apply,
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [inner_smul_right, Complex.ofReal_mul]
  rw [hproj, hproj, h]

/-- **Cramér–Wold device on `ℝ` or `ℂ`.** Two finite measures on an `RCLike` field `𝕜` are equal
if, for every `w : 𝕜`, their images under the real projection `z ↦ re (w * z)` agree. -/
theorem ext_of_map_re_mul {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {μ ν : Measure 𝕜} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : 𝕜, μ.map (fun z ↦ RCLike.re (w * z)) = ν.map (fun z ↦ RCLike.re (w * z))) :
    μ = ν := by
  refine ext_of_map_dual fun L ↦ ?_
  -- `L` is the real part of its `𝕜`-linear extension `z ↦ z * a`, a real projection.
  have hL : ⇑L = fun z ↦ RCLike.re (StrongDual.extendRCLike L 1 * z) := by
    funext z
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one,
      StrongDual.re_extendRCLike_apply]
  rw [hL, h]

/-- **Cramér–Wold device on path space.** Two finite measures on `D → ℝ`, for an arbitrary index
set `D`, are equal if their images under every finite linear combination `x ↦ ∑ t, a t * x t` of
the coordinates agree. The empty combination compares the total masses, so finiteness of one of the
measures is enough. -/
theorem ext_of_map_linearCombination {D : Type*} {μ ν : Measure (D → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a : D →₀ ℝ, μ.map (fun x ↦ Finsupp.linearCombination ℝ x a) =
      ν.map (fun x ↦ Finsupp.linearCombination ℝ x a)) : μ = ν := by
  classical
  have hmass : μ Set.univ = ν Set.univ := by
    simpa [map_const] using congrArg (· Set.univ) (h 0)
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ _⟩
  -- Both measures are the projective limit of the finite-dimensional marginals of `ν`.
  have hν : IsProjectiveLimit ν (fun I : Finset D ↦ ν.map I.restrict) := fun _ ↦ rfl
  refine IsProjectiveLimit.unique (fun I ↦ ?_) hν
  have := Measure.isFiniteMeasure_map μ I.restrict
  refine ext_of_map_dual fun L ↦ ?_
  let c : I → ℝ := fun i ↦ L fun j ↦ if i = j then 1 else 0
  have hL : L ∘ I.restrict =
      fun x : D → ℝ ↦ Finsupp.linearCombination ℝ x (∑ i : I, Finsupp.single (i : D) (c i)) := by
    ext x
    simpa [mul_comm] using L.toLinearMap.pi_apply_eq_sum_univ (I.restrict x)
  rw [map_map L.measurable I.measurable_restrict, map_map L.measurable I.measurable_restrict, hL, h]

end MeasureTheory.Measure
