/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Moment
public import TauCeti.Probability.Distributions.Rademacher.Int
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Probability.RandomSums.Realization

/-!
# Realizations of Rademacher moments

The product of the real Rademacher laws gives the same positive finite moment as the
uniform cube of integer signs. Consequently, a sum with any independent realization of
real Rademacher coefficients has exactly the finite-average `TauCeti.rademacherMoment`.
The identities include exponents below one and require neither completeness nor a
measurable-space structure on the target. They allow finite-average moment estimates to
be applied directly to random sums on an arbitrary probability space. In the language of
coefficient laws, `MeasureTheory.Measure.lawNorm_rademacherMeasure` says that the random norm
`rademacherMeasure.lawNorm` is the Rademacher moment; at exponent two it is the Rademacher
second moment (`MeasureTheory.Measure.lawNorm_rademacherMeasure_two`). At every exponent,
including `∞`, the product law may be replaced by the uniform cube of integer signs
(`TauCeti.eLpNorm_sum_smul_pi_rademacherMeasure_eq_eLpNorm_units`).

The product-law calculation uses the uniform law on sign vectors from
`TauCeti.Probability.Distributions.Rademacher.Int`, and the cube moment identity from
`TauCeti.Probability.Distributions.Rademacher.Moment`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, pp. 18–26.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti.Probability

namespace TauCeti

/-- The extended seminorm of a sum with coefficients drawn from the product of real Rademacher
laws equals that of the same sum over the uniform cube of integer signs, at every exponent,
including `∞`. -/
theorem eLpNorm_sum_smul_pi_rademacherMeasure_eq_eLpNorm_units
    {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ENNReal) (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) p (Measure.pi fun _ : ι ↦ rademacherMeasure) =
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ((ε i : ℤ) : ℝ) • x i) p (uniformOn Set.univ) := by
  classical
  have hmap : (uniformOn (Set.univ : Set (ι → ℤˣ))).map (fun ε i ↦ ((ε i : ℤ) : ℝ)) =
      Measure.pi (fun _ : ι ↦ rademacherMeasure) := by
    simpa only [← Finset.coe_univ, Finset.uniformOn_coe_finset_eq_uniformOfFinset] using
      uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure (ι := ι)
  have hsum : Continuous (fun z : ι → ℝ ↦ ∑ i, z i • x i) := by fun_prop
  rw [← hmap]
  simpa only [Function.comp_def] using
    eLpNorm_map_measure hsum.aestronglyMeasurable Measurable.of_discrete.aemeasurable

/-- The extended seminorm on the product of real Rademacher laws is the finite-average
Rademacher moment at every positive finite exponent, including those below one. -/
theorem eLpNorm_sum_smul_pi_rademacherMeasure_eq
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) (.ofReal p)
      (Measure.pi fun _ : ι ↦ rademacherMeasure) =
        ENNReal.ofReal (rademacherMoment p x) := by
  rw [eLpNorm_sum_smul_pi_rademacherMeasure_eq_eLpNorm_units]
  simpa only [Int.cast_smul_eq_zsmul, Units.smul_def] using
    eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment hp x

/-- The second moment of a sum with independent real Rademacher coefficients is the
finite-average Rademacher second moment. -/
theorem eLpNorm_two_sum_smul_pi_rademacherMeasure_eq
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (x : ι → E) :
    eLpNorm (fun z : ι → ℝ ↦ ∑ i, z i • x i) 2 (Measure.pi fun _ : ι ↦ rademacherMeasure) =
      ENNReal.ofReal (rademacherSecondMoment x) := by
  simpa [rademacherMoment_two] using eLpNorm_sum_smul_pi_rademacherMeasure_eq two_pos x

/-- The random norm with independent real Rademacher coefficients is the finite-average
Rademacher moment at every positive finite exponent. -/
theorem _root_.MeasureTheory.Measure.lawNorm_rademacherMeasure
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    rademacherMeasure.lawNorm (.ofReal p) x = ENNReal.ofReal (rademacherMoment p x) := by
  rw [Measure.lawNorm_def, eLpNorm_sum_smul_pi_rademacherMeasure_eq hp x]

/-- The random `L²` norm with independent real Rademacher coefficients is the Rademacher second
moment. -/
theorem _root_.MeasureTheory.Measure.lawNorm_rademacherMeasure_two
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ι → E) :
    rademacherMeasure.lawNorm 2 x = ENNReal.ofReal (rademacherSecondMoment x) := by
  rw [← rademacherMoment_two, ← Measure.lawNorm_rademacherMeasure two_pos, ENNReal.ofReal_ofNat]

end TauCeti

/-- A finite sum with independent real Rademacher coefficients has exactly the
finite-average Rademacher moment. The coefficients may be only a.e. measurable;
no integrability assumption is needed. -/
theorem ProbabilityTheory.iIndepFun.eLpNorm_sum_smul_eq_ofReal_rademacherMoment
    {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {r : ι → Ω → ℝ} (hi : iIndepFun r μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ)
    {p : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (fun ω ↦ ∑ i, r i ω • x i) (.ofReal p) μ =
      ENNReal.ofReal (TauCeti.rademacherMoment p x) := by
  rw [hi.eLpNorm_sum_smul_eq_lawNorm hr, Measure.lawNorm_rademacherMeasure hp]
