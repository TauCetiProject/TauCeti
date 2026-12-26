/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Random norms and averages over the sign cube

Let `E` be a normed space over `𝕜 = ℝ` or `ℂ`. The random norm of a finite tuple in `E` with
independent random signs, regarded as coefficients in `𝕜`, is the Rademacher moment
`K_p(x) = (𝔼_ε ‖∑ i, εᵢ xᵢ‖ ^ p) ^ (1 / p)`, a finite average that does not involve the scalar field
(`MeasureTheory.Measure.lawNorm_map_ofReal_rademacherMeasure`).

Multiplying the independent coefficients of a unit law, that is a uniform sign for `𝕜 = ℝ` and a
uniform phase for `𝕜 = ℂ`, by independent signs does not change their joint law. Hence a bound for
the Rademacher moments of all rescaled tuples `zᵢ • xᵢ` with `|zᵢ| = 1` bounds the random norm of
`x` with the unit law
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le`). In this way
estimates that are proved for signs, by an argument over the integers, hold for the unit law of
either field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 E ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ}

/-- The random norm with independent signs, as coefficients in `𝕜`, is the Rademacher moment. -/
theorem lawNorm_map_ofReal_rademacherMeasure (hp : 0 < p) (x : ι → E) :
    (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)).lawNorm (.ofReal p) x =
      ENNReal.ofReal (rademacherMoment p x) := by
  have hm : Measurable (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal.measurable
  have : IsProbabilityMeasure (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) :=
    (isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hsum : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  have hcast : Measurable (fun z : ι → ℝ ↦ fun i ↦ (z i : 𝕜)) := by fun_prop
  -- The real structure on `E` is used only to quote the formula for real coefficients.
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  rw [lawNorm_def, ← Measure.pi_map_pi (fun _ : ι ↦ hm.aemeasurable),
    eLpNorm_map_measure hsum.aestronglyMeasurable hcast.aemeasurable,
    ← eLpNorm_sum_smul_pi_rademacherMeasure_eq hp x]
  -- By definition of the restricted structure, `t • v = (t : 𝕜) • v` for real `t`.
  rfl

/-- **From signs to unit laws.** If the Rademacher moments of all tuples `zᵢ • xᵢ` with `|zᵢ| = 1`
are at most `M`, then so is the random norm of `x` with a unit law. -/
theorem IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le {ν : Measure 𝕜}
    [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) (hp : 0 < p) {M : ℝ} (x : ι → E)
    (h : ∀ z : ι → 𝕜, (∀ i, ‖z i‖ = 1) → rademacherMoment p (fun i ↦ z i • x i) ≤ M) :
    ν.lawNorm (.ofReal p) x ≤ ENNReal.ofReal M := by
  have hm : Measurable (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal.measurable
  have : IsProbabilityMeasure (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) :=
    (isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hunit : ∀ᵐ c ∂rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜), ‖c‖ = 1 := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_norm measurable_const)]
    simpa using isUnitLaw_rademacherMeasure.ae_norm_eq_one
  rw [lawNorm_eq_eLpNorm_lawNorm_smul hν.symmetricLaw hunit x]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal M)
    (measurable_lawNorm_smul x).aestronglyMeasurable ?_).trans_eq (by simp)
  have hae : ∀ᵐ z ∂Measure.pi fun _ : ι ↦ ν, ∀ i, ‖z i‖ = 1 := ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hν.ae_norm_eq_one
  filter_upwards [hae] with z hz
  rw [eNorm_eq_self, lawNorm_map_ofReal_rademacherMeasure hp]
  exact ENNReal.ofReal_le_ofReal (h z hz)

end MeasureTheory.Measure
