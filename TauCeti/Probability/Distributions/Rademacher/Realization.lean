/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Rademacher.Moment
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import Mathlib.Probability.IdentDistribIndep

/-!
# Independent realizations of Rademacher moments

A finite sum with independent real Rademacher coefficients has the same law as the signed
sum on the uniform cube. Consequently its extended Lᵖ seminorm is the finite-average
`rademacherMoment` for every positive finite exponent, including exponents below one.
Kahane's moment comparison therefore applies on any realization of the signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Chapter 6, §6.2.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- Casting a uniformly distributed integer unit to the reals gives the Rademacher law. -/
theorem hasLaw_intCast_units_uniformOn :
    HasLaw (fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ)) rademacherMeasure (uniformOn Set.univ) := by
  have hu : (uniformOn Set.univ : Measure ℤˣ) =
      (1 / 2 : ℝ≥0) • Measure.dirac (-1) + (1 / 2 : ℝ≥0) • Measure.dirac 1 := by
    apply Measure.ext_of_singleton
    intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      norm_num [uniformOn_univ]
  refine ⟨.of_discrete, ?_⟩
  rw [hu, Measure.map_add _ _ .of_discrete,
    Measure.map_smul _ (.of_discrete : AEMeasurable _ _),
    Measure.map_smul _ (.of_discrete : AEMeasurable _ _)]
  simpa using rademacherMeasure_eq.symm

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} {r : ι → Ω → ℝ}

/-- A sum with independent Rademacher coefficients has the law of the uniform signed sum.
The target may be nonseparable and incomplete. -/
theorem identDistrib_sum_smul_of_rademacherMeasure
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hind : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ) (x : ι → E) :
    IdentDistrib (fun ω ↦ ∑ i, r i ω • x i)
      (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) μ (uniformOn Set.univ) := by
  classical
  have hc : iIndepFun (fun i (ε : ι → ℤˣ) ↦ ((ε i : ℤ) : ℝ))
      (uniformOn Set.univ) := by
    rw [TauCeti.Probability.uniformOn_univ_pi]
    exact iIndepFun_pi (fun _ ↦ (.of_discrete :
      AEMeasurable (fun ε : ℤˣ ↦ ((ε : ℤ) : ℝ)) (uniformOn Set.univ)))
  have hl (i : ι) : HasLaw (fun ε : ι → ℤˣ ↦ ((ε i : ℤ) : ℝ))
      TauCeti.Probability.rademacherMeasure (uniformOn Set.univ) := by
    rw [TauCeti.Probability.uniformOn_univ_pi]
    exact TauCeti.Probability.hasLaw_intCast_units_uniformOn.comp
      (measurePreserving_eval (fun _ : ι ↦ (uniformOn Set.univ : Measure ℤˣ)) i).hasLaw
  have hj := IdentDistrib.pi (fun i ↦
    ⟨(hr i).aemeasurable, (hl i).aemeasurable, (hr i).map_eq.trans (hl i).map_eq.symm⟩)
      hind hc
  have hF : Continuous (fun z : ι → ℝ ↦ ∑ i, z i • x i) := by fun_prop
  simpa only [Function.comp_def, Units.smul_def, Int.cast_smul_eq_zsmul] using
    hj.comp hF.measurable

variable [DecidableEq ι]

/-- The Lᵖ seminorm of any independent fair-sign realization is the finite-cube moment,
for every positive finite real exponent. -/
theorem eLpNorm_sum_smul_eq_ofReal_rademacherMoment
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hind : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ)
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal p) μ =
      ENNReal.ofReal (TauCeti.rademacherMoment p x) := by
  classical
  borelize E
  exact ((hind.identDistrib_sum_smul_of_rademacherMeasure hr x).eLpNorm_eq
    (.ofReal p)).trans (TauCeti.eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp x)

omit [DecidableEq ι] in
/-- Kahane's comparison for independent Rademacher coefficients on an arbitrary realization. -/
theorem eLpNorm_sum_smul_le_kahaneConst_mul_of_rademacherMeasure
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hind : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure μ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal q) μ ≤
      (TauCeti.kahaneConst p q : ℝ≥0∞) *
        eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal p) μ := by
  classical
  rw [hind.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr hq,
    hind.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hr hp,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (TauCeti.rademacherMoment_le_kahaneConst_mul hp hq x)

end ProbabilityTheory.iIndepFun
