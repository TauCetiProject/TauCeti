/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Independent families on an atomless standard Borel space

Mathlib's `ProbabilityTheory.exists_hasLaw_indepFun` builds independent random variables with
prescribed laws on the product space of those laws. When only countably many standard Borel laws
are prescribed, such a family already lives on any fixed atomless standard Borel probability
space, for instance the unit interval with Lebesgue measure: the countable product of the laws is
again a standard Borel probability law, and it is the image of the atomless space under a
measurable map (`MeasureTheory.Measure.exists_measurePreserving_of_nullSingleton`). The
coordinates of that map are the required random variables.

This lets constructions that need an independent sequence, such as Gaussian sequences spanning
Hilbert spaces inside `Lᵖ`, be carried out inside the `Lᵖ` space of one fixed atomless measure.

## Main results

* `MeasureTheory.Measure.exists_hasLaw_iIndepFun_of_nullSingleton`: on an atomless standard Borel
  probability space, any countable family of standard Borel probability laws is the family of
  laws of an independent family of measurable random variables.
* `MeasureTheory.Measure.exists_hasLaw_iIndepFun_Lp_of_nullSingleton`: the same for a law with
  finite `p`-th moment on a normed group, with the random variables taken as elements of `Lᵖ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **Independent families on an atomless space.** On an atomless standard Borel probability space
`(Ω, P)`, every countable family of probability laws `μ i` on standard Borel spaces is the family
of laws of an independent family of measurable random variables `X i : Ω → 𝓧 i`. -/
theorem exists_hasLaw_iIndepFun_of_nullSingleton {Ω ι : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P]
    [NullSingletonClass P] {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)]
    [∀ i, StandardBorelSpace (𝓧 i)] (μ : ∀ i, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (μ i)] :
    ∃ X : ∀ i, Ω → 𝓧 i, (∀ i, Measurable (X i)) ∧ (∀ i, HasLaw (X i) (μ i) P) ∧
      iIndepFun X P := by
  obtain ⟨T, hT⟩ := exists_measurePreserving_of_nullSingleton P (infinitePi μ)
  have hX (i : ι) : MeasurePreserving (fun ω ↦ T ω i) P (μ i) :=
    (measurePreserving_eval_infinitePi μ i).comp hT
  refine ⟨fun i ω ↦ T ω i, fun i ↦ (hX i).measurable, fun i ↦ (hX i).hasLaw, ?_⟩
  rw [iIndepFun_iff_hasLaw_Pi_infinitePi (fun i ↦ (hX i).hasLaw) hT.measurable.aemeasurable]
  exact hT.hasLaw

/-- **Independent copies in `Lᵖ`.** On an atomless standard Borel probability space `(Ω, P)`, a
law `γ` on a standard Borel normed group with finite `p`-th moment is the common law of an
independent family `g i ∈ Lᵖ(P)` indexed by any countable type. -/
theorem exists_hasLaw_iIndepFun_Lp_of_nullSingleton {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (ι : Type*) [Countable ι] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [StandardBorelSpace E] {p : ℝ≥0∞} (γ : Measure E) [IsProbabilityMeasure γ]
    (hγ : MemLp id p γ) :
    ∃ g : ι → Lp E p P, iIndepFun (fun i ↦ (g i : Ω → E)) P ∧ ∀ i, HasLaw (g i) γ P := by
  obtain ⟨X, -, hX, hind⟩ := exists_hasLaw_iIndepFun_of_nullSingleton P fun _ : ι ↦ γ
  exact ⟨fun i ↦ ((hX i).memLp hγ).toLp _,
    hind.congr fun i ↦ ((hX i).memLp hγ).coeFn_toLp.symm,
    fun i ↦ (hX i).congr ((hX i).memLp hγ).coeFn_toLp⟩

end MeasureTheory.Measure
