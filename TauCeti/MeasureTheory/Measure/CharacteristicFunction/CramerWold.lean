/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Constructions.Projective

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.Analysis.RCLike.Extend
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
* `MeasureTheory.Measure.ext_of_charFun_of_isSeparable`: two finite measures on a real inner
  product space that are concentrated on a separable set and have the same characteristic function
  are equal.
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
space need not be normed or complete. On a weakly locally compact space, second countability is
supplied by `SecondCountableTopology.of_locallyCompact_module ℝ E`. -/
theorem ext_of_charFun_of_secondCountable {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : charFun μ = charFun ν) : μ = ν := by
  refine ext_of_map_inner fun t ↦ ext_of_charFun (funext fun r ↦ ?_)
  rw [charFun_map_inner, charFun_map_inner, h]

/-- **Uniqueness of characteristic functions for separably supported measures.** Two finite measures
on a real inner product space that are concentrated on a separable set are equal if their
characteristic functions agree. Neither completeness nor separability of the space is assumed. -/
theorem ext_of_charFun_of_isSeparable {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set E} (hS : TopologicalSpace.IsSeparable S)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ x ∂ν, x ∈ S) (h : charFun μ = charFun ν) : μ = ν := by
  let V : Submodule ℝ E := (Submodule.span ℝ S).topologicalClosure
  have : SecondCountableTopology V := (hS.span (R := ℝ)).closure.secondCountableTopology
  have hV : MeasurableEmbedding ((↑) : V → E) :=
    .subtypeVal (Submodule.span ℝ S).isClosed_topologicalClosure.measurableSet
  have hfin (ρ : Measure E) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.comap ((↑) : V → E)) :=
    ⟨by rw [hV.comap_apply]; exact measure_lt_top ρ _⟩
  have key {ρ : Measure E} (hρ : ∀ᵐ x ∂ρ, x ∈ S) : (ρ.comap ((↑) : V → E)).map (↑) = ρ :=
    (hV.measurePreserving_comap (hρ.mono fun x hx ↦
      ⟨⟨x, subset_closure (Submodule.subset_span hx)⟩, rfl⟩)).map_eq
  have hchar {ρ : Measure E} (hρ : ∀ᵐ x ∂ρ, x ∈ S) (t : V) :
      charFun (ρ.comap ((↑) : V → E)) t = charFun ρ (t : E) := by
    conv_rhs => rw [← key hρ]
    rw [charFun_apply, charFun_apply, hV.integral_map]
    simp only [Submodule.coe_inner]
  rw [← key hμ, ← key hν]
  congr 1
  exact ext_of_charFun_of_secondCountable (funext fun t ↦ by rw [hchar hμ, hchar hν, h])

/-- **Cramér–Wold device on `ℝ` or `ℂ`.** Two finite measures on an `RCLike` field `𝕜` are equal
if, for every `w : 𝕜`, their images under the real projection `z ↦ re (w * z)` agree. -/
theorem ext_of_map_re_mul {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    {μ ν : Measure 𝕜} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : 𝕜, μ.map (fun z ↦ RCLike.re (w * z)) = ν.map (fun z ↦ RCLike.re (w * z))) :
    μ = ν := by
  refine ext_of_map_dual fun L ↦ ?_
  -- `L` is a real projection.
  rw [← funext L.re_extendRCLike_one_mul, h]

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
