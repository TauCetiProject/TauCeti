/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.RademacherProjection
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Walsh coefficients of a finite observation

Conditioning a Banach-valued function on a uniformly distributed Boolean observation
preserves its integrals against every observed Walsh character. Thus the Walsh
coefficients of the conditional expectation's factor on the cube are exactly these
integrals. This identifies the first-order projection on any probability space with
the pullback of the finite-cube Rademacher projection, even for inputs depending on
information outside the observed signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.3, pp. 309–311.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace TauCeti

/-- A vector-valued Walsh coefficient is the integral against the corresponding
character under uniform probability on the Boolean cube. -/
theorem walshCoeff_eq_integral (g : (ι → ZMod 2) → E) (S : Finset ι) :
    walshCoeff g S = ∫ x, walsh S x • g x ∂uniformOn Set.univ := by
  rw [walshCoeff_eq_inv_card_smul_sum, Probability.integral_uniformOn_univ]

/-- Factoring the conditional expectation through a uniform Boolean observation
preserves all observed Walsh coefficients. The original function may depend on more
than the observation. -/
theorem walshCoeff_eq_integral_of_condExp_eq_comp
    {r : Ω → (ι → ZMod 2)} (hr : MeasurePreserving r μ (uniformOn Set.univ))
    {f : Ω → E} (hf : Integrable f μ) {g : (ι → ZMod 2) → E}
    (hg : μ[f | MeasurableSpace.comap r inferInstance] = g ∘ r) (S : Finset ι) :
    walshCoeff g S = ∫ ω, walsh S (r ω) • f ω ∂μ := by
  have : IsProbabilityMeasure (μ.map r) := hr.map_eq.symm ▸ inferInstance
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hr.aemeasurable
  have hm : MeasurableSpace.comap r inferInstance ≤ mΩ := hr.measurable.comap_le
  have hs : StronglyMeasurable[MeasurableSpace.comap r inferInstance]
      (fun ω ↦ walsh S (r ω)) :=
    (StronglyMeasurable.of_discrete : StronglyMeasurable (walsh S)).comp_measurable
      (comap_measurable r)
  have hsf : Integrable ((fun ω ↦ walsh S (r ω)) • f) μ :=
    hf.bdd_smul 1 (hs.mono hm).aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  rw [walshCoeff_eq_integral, ← hr.map_eq,
    integral_map hr.measurable.aemeasurable (.of_discrete :
      AEStronglyMeasurable (fun x ↦ walsh S x • g x) (μ.map r))]
  calc
    _ = ∫ ω, walsh S (r ω) • μ[f | MeasurableSpace.comap r inferInstance] ω ∂μ := by
      rw [hg]; rfl
    _ = ∫ ω, μ[(fun ω ↦ walsh S (r ω)) • f |
        MeasurableSpace.comap r inferInstance] ω ∂μ :=
      integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left
        hs.aestronglyMeasurable hsf hf).symm
    _ = _ := integral_condExp hm

end TauCeti

open TauCeti

/-- The first-order projection of a function pulled back along a uniform Boolean observation
is the pullback of its Rademacher projection, pointwise. -/
theorem ProbabilityTheory.HasLaw.sum_walsh_smul_integral_comp_eq_rademacherProjection
    {r : Ω → (ι → ZMod 2)} (hr : HasLaw r (uniformOn Set.univ) μ)
    (g : (ι → ZMod 2) → E) (ω : Ω) :
    ∑ i, walsh {i} (r ω) • ∫ η, walsh {i} (r η) • g (r η) ∂μ =
      rademacherProjection g (r ω) := by
  rw [rademacherProjection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [walshCoeff_eq_integral]
  exact congrArg (walsh {i} (r ω) • ·)
    (hr.integral_comp (f := fun x ↦ walsh {i} x • g x) .of_discrete)

namespace MeasureTheory.MeasurePreserving

/-- A bound for the Rademacher projection on the cube holds along every uniform Boolean
observation, with the same constant, even for inputs depending on additional randomness. -/
theorem eLpNorm_sum_walsh_smul_integral_le_of_rademacherProjection_bound
    {r : Ω → (ι → ZMod 2)} (hr : MeasurePreserving r μ (uniformOn Set.univ))
    {p C : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ g : (ι → ZMod 2) → E, eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
      C * eLpNorm g p (uniformOn Set.univ)) {f : Ω → E} (hf : Integrable f μ) :
    eLpNorm (fun ω ↦ ∑ i, walsh {i} (r ω) •
      ∫ η, walsh {i} (r η) • f η ∂μ) p μ ≤ C * eLpNorm f p μ := by
  obtain ⟨g, -, hg⟩ :=
    (stronglyMeasurable_condExp : StronglyMeasurable[MeasurableSpace.comap r inferInstance]
      (μ[f | MeasurableSpace.comap r inferInstance])).exists_eq_measurable_comp
  have hcoeff (i : ι) := walshCoeff_eq_integral_of_condExp_eq_comp hr hf hg {i}
  have heq : (fun ω ↦ ∑ i, walsh {i} (r ω) •
      ∫ η, walsh {i} (r η) • f η ∂μ) = rademacherProjection g ∘ r := by
    ext ω
    simp only [Function.comp_apply, rademacherProjection_apply, hcoeff]
  rw [heq, eLpNorm_comp_measurePreserving .of_discrete hr]
  refine (hC g).trans ?_
  gcongr
  rw [← eLpNorm_comp_measurePreserving (.of_discrete : AEStronglyMeasurable g _) hr, ← hg]
  exact eLpNorm_condExp_le_eLpNorm f hp

end MeasureTheory.MeasurePreserving
