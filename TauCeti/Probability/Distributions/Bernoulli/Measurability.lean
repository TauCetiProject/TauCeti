/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Parameter measurability for the Bernoulli distribution

The Bernoulli measure `Ber(x, y, p)` depends measurably on its two atoms and its success
probability jointly, so measurable parameter maps produce measurable measure-valued Bernoulli
families, in particular kernels. The same holds for finite products of Bernoulli measures with
almost everywhere measurable parameters, so the probability of an event under such a product is
an integrable function of the parameter.

## Main statements

* `Measurable.bernoulliMeasure`: a Bernoulli family with measurable parameters is measurable.
* `TauCeti.Probability.aemeasurable_pi_bernoulliMeasure`: a finite product of Bernoulli families
  with a.e. measurable parameters is a.e. measurable.
* `TauCeti.Probability.integrable_measureReal_pi_bernoulliMeasure`: the probability of an event
  under such a product is integrable for every finite measure on the parameters.
-/

public section

open MeasureTheory ProbabilityTheory

/-- **The Bernoulli family is measurable in its parameters**: if the atoms `x`, `y` and the
success probability `p` depend measurably on `a`, then so does `Ber(x a, y a, p a)`. -/
@[fun_prop]
theorem Measurable.bernoulliMeasure {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    {x y : α → X} {p : α → unitInterval} (hx : Measurable x) (hy : Measurable y)
    (hp : Measurable p) : Measurable fun a => Ber(x a, y a, p a) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [bernoulliMeasure_def, add_apply, smul_apply, Measure.dirac_apply' _ hs]
  fun_prop (disch := exact hs)

namespace TauCeti.Probability

variable {ι Θ : Type*} {α : ι → Type*} [Fintype ι] [MeasurableSpace Θ]
  [∀ i, MeasurableSpace (α i)] {π : Measure Θ} {x y : Θ → ∀ i, α i} {p : Θ → ι → unitInterval}

/-- A finite product of Bernoulli measures is almost everywhere measurable in a parameter `θ` if
the atoms `x θ i`, `y θ i` and the success probabilities `p θ i` are. -/
theorem aemeasurable_pi_bernoulliMeasure (hx : ∀ i, AEMeasurable (fun θ ↦ x θ i) π)
    (hy : ∀ i, AEMeasurable (fun θ ↦ y θ i) π) (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) :
    AEMeasurable (fun θ ↦ Measure.pi fun i ↦ Ber(x θ i, y θ i, p θ i)) π := by
  have h (i : ι) : Measurable fun z : α i × α i × unitInterval ↦
      (⟨Ber(z.1, z.2.1, z.2.2), inferInstance⟩ : ProbabilityMeasure (α i)) :=
    (measurable_fst.bernoulliMeasure measurable_snd.fst measurable_snd.snd).subtype_mk
  exact TauCeti.MeasureTheory.aemeasurable_probabilityMeasure_pi_toMeasure _
    fun i ↦ (h i).comp_aemeasurable ((hx i).prodMk ((hy i).prodMk (hp i)))

/-- The probability of a measurable event under a finite product of Bernoulli measures with almost
everywhere measurable parameters is integrable for every finite measure on the parameters. -/
theorem integrable_measureReal_pi_bernoulliMeasure [IsFiniteMeasure π]
    (hx : ∀ i, AEMeasurable (fun θ ↦ x θ i) π) (hy : ∀ i, AEMeasurable (fun θ ↦ y θ i) π)
    (hp : ∀ i, AEMeasurable (fun θ ↦ p θ i) π) {s : Set (∀ i, α i)} (hs : MeasurableSet s) :
    Integrable (fun θ ↦ (Measure.pi fun i ↦ Ber(x θ i, y θ i, p θ i)).real s) π :=
  memLp_one_iff_integrable.1 <| memLp_of_bounded
    (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
    ((Measure.measurable_coe hs).comp_aemeasurable
      (aemeasurable_pi_bernoulliMeasure hx hy hp)).ennreal_toReal.aestronglyMeasurable 1

end TauCeti.Probability
