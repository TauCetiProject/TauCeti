/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Absolute continuity of Poisson laws on a window

For intensity measures `ν₀` and `ν₁` that are finite on a window `W`, the Poisson law
`TauCeti.poissonConfigLaw ν₁ W` on finite configurations is absolutely continuous with respect to
`TauCeti.poissonConfigLaw ν₀ W` exactly when `ν₁.restrict W ≪ ν₀.restrict W`. The intensities may
have atoms, and `W` need not be measurable.

If `ν₁.restrict W ≪ ν₀.restrict W`, then every product of `ν₁.restrict W` is absolutely
continuous with respect to the product of `ν₀.restrict W`, and the Poisson laws are sums of images
of these products with positive weights. Conversely, the event that some point of the
configuration lies in a set `A` is null for the Poisson law of `μ` on `W` exactly when
`μ.restrict W A = 0`, since the term of one-point configurations charges it with a positive
multiple of `μ.restrict W A`; so a set separating the intensities gives an event separating the
laws.

## Main results

* `TauCeti.poissonConfigLaw_setOf_exists_mem_eq_zero_iff`: for `μ W ≠ ∞`, this event is null for
  `poissonConfigLaw μ W` exactly when `μ.restrict W A = 0`.
* `TauCeti.poissonConfigLaw_absolutelyContinuous_of_restrict`,
  `TauCeti.absolutelyContinuous_restrict_of_poissonConfigLaw`: the two implications, each with the
  one finiteness hypothesis it needs.
* `TauCeti.poissonConfigLaw_absolutelyContinuous_iff`: the equivalence.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998.
* P. Brémaud, *Point Process Calculus in Time and Space: An Introduction with Applications*,
  Probability Theory and Stochastic Modelling 98, Springer, 2020: compare Theorem 3.5.4, p. 95,
  for Poisson processes on a general space.
-/

public section

open MeasureTheory Set
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*}

variable [MeasurableSpace S]

/-- If `μ.restrict W A = 0`, then almost no configuration of the Poisson law of `μ` on `W` has a
point in `A`. -/
theorem poissonConfigLaw_setOf_exists_mem_eq_zero (μ : Measure S) (W : Set S) {A : Set S}
    (hA : μ.restrict W A = 0) : poissonConfigLaw μ W {x | ∃ u ∈ x, u ∈ A} = 0 := by
  by_cases hW : μ W = ∞
  · rw [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW, FunLike.coe_zero, Pi.zero_apply]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  obtain ⟨t, hAt, htm, ht⟩ := exists_measurable_superset_of_null hA
  have hsub : {x : Finset S | ∃ u ∈ x, u ∈ A} ⊆ {x | ∃ u ∈ x, u ∈ t} :=
    fun x ⟨u, hu, huA⟩ ↦ ⟨u, hu, hAt huA⟩
  refine measure_mono_null hsub ?_
  rw [poissonConfigLaw_apply μ W (measurableSet_setOf_exists_mem_config htm), tsum_eq_zero_iff]
  refine fun n ↦ mul_eq_zero_of_right _ ?_
  rw [toConfig_preimage_setOf_exists_mem]
  exact measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ ht

/-- On a window of finite measure, if almost no configuration of the Poisson law of `μ` on `W` has
a point in `A`, then `μ.restrict W A = 0`. -/
theorem restrict_eq_zero_of_poissonConfigLaw_setOf_exists_mem {μ : Measure S} {W A : Set S}
    (hW : μ W ≠ ∞) (h : poissonConfigLaw μ W {x | ∃ u ∈ x, u ∈ A} = 0) :
    μ.restrict W A = 0 := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  -- A tuple of length one with its entry in `A` has a configuration with a point in `A`.
  have hsub : MeasurableEquiv.funUnique (Fin 1) S ⁻¹' A ⊆
      toConfig ⁻¹' {x : Finset S | ∃ u ∈ x, u ∈ A} := fun x hx ↦
    ⟨x default, (mem_toConfig x _).2 ⟨default, rfl⟩, hx⟩
  rw [← (measurePreserving_funUnique (μ.restrict W) (Fin 1)).measure_preimage_equiv A]
  exact measure_mono_null hsub (pi_preimage_toConfig_eq_zero_of_poissonConfigLaw hW h 1)

/-- On a window of finite measure, almost no configuration of the Poisson law of `μ` on `W` has a
point in `A` exactly when `μ.restrict W A = 0`. -/
theorem poissonConfigLaw_setOf_exists_mem_eq_zero_iff {μ : Measure S} {W A : Set S}
    (hW : μ W ≠ ∞) : poissonConfigLaw μ W {x | ∃ u ∈ x, u ∈ A} = 0 ↔ μ.restrict W A = 0 :=
  ⟨restrict_eq_zero_of_poissonConfigLaw_setOf_exists_mem hW,
    poissonConfigLaw_setOf_exists_mem_eq_zero μ W⟩

variable {ν₀ ν₁ : Measure S} {W : Set S}

/-- If `ν₁.restrict W ≪ ν₀.restrict W` and `ν₀ W` is finite, then the Poisson law of `ν₁` on `W`
is absolutely continuous with respect to that of `ν₀`. -/
theorem poissonConfigLaw_absolutelyContinuous_of_restrict (h₀ : ν₀ W ≠ ∞)
    (h : ν₁.restrict W ≪ ν₀.restrict W) : poissonConfigLaw ν₁ W ≪ poissonConfigLaw ν₀ W := by
  by_cases h₁ : ν₁ W = ∞
  · rw [poissonConfigLaw_eq_zero_of_measure_eq_top ν₁ h₁]
    exact Measure.AbsolutelyContinuous.zero _
  have : IsFiniteMeasure (ν₀.restrict W) := isFiniteMeasure_restrict.2 h₀
  have : IsFiniteMeasure (ν₁.restrict W) := isFiniteMeasure_restrict.2 h₁
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  rw [poissonConfigLaw_apply ν₁ W hs, tsum_eq_zero_iff]
  exact fun n ↦ mul_eq_zero_of_right _ (Measure.AbsolutelyContinuous.pi (fun _ ↦ h)
    (pi_preimage_toConfig_eq_zero_of_poissonConfigLaw h₀ hs0 n))

/-- If the Poisson law of `ν₁` on `W` is absolutely continuous with respect to that of `ν₀` and
`ν₁ W` is finite, then `ν₁.restrict W ≪ ν₀.restrict W`. -/
theorem absolutelyContinuous_restrict_of_poissonConfigLaw (h₁ : ν₁ W ≠ ∞)
    (h : poissonConfigLaw ν₁ W ≪ poissonConfigLaw ν₀ W) : ν₁.restrict W ≪ ν₀.restrict W :=
  fun _ hA ↦ restrict_eq_zero_of_poissonConfigLaw_setOf_exists_mem h₁
    (h (poissonConfigLaw_setOf_exists_mem_eq_zero ν₀ W hA))

/-- **Absolute continuity of Poisson laws on a window.** For intensity measures `ν₀` and `ν₁`
that are finite on `W`, the Poisson law of `ν₁` on `W` is absolutely continuous with respect to
that of `ν₀` if and only if `ν₁.restrict W ≪ ν₀.restrict W`. -/
theorem poissonConfigLaw_absolutelyContinuous_iff (h₀ : ν₀ W ≠ ∞) (h₁ : ν₁ W ≠ ∞) :
    poissonConfigLaw ν₁ W ≪ poissonConfigLaw ν₀ W ↔ ν₁.restrict W ≪ ν₀.restrict W :=
  ⟨absolutelyContinuous_restrict_of_poissonConfigLaw h₁,
    poissonConfigLaw_absolutelyContinuous_of_restrict h₀⟩

end TauCeti
