/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Renewal.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
import TauCeti.Analysis.Asymptotics.RegularVariation.TailFunction
import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
import TauCeti.Analysis.CompletelyMonotone.Laplace.Tauberian
import TauCeti.MeasureTheory.Measure.Real

/-!
# The integrated renewal theorem for regularly varying gap tails

When the tail of a gap law on `ℝ≥0` is regularly varying with index `-α` for `0 ≤ α < 1`,
the mass of its renewal measure on `[0, x]` times the gap tail at `x` tends to
`(Γ(1 + α) Γ(1 - α))⁻¹`. In particular the renewal mass function is regularly varying with
index `α`, giving its scaling under dilation.

Summing the Laplace transforms of the convolution powers gives the reciprocal of one minus
the gap transform. The Abelian estimate for the gap transform and Karamata's Tauberian theorem
then give the renewal asymptotic.

## References

* S. Resnick, *Heavy-Tail Phenomena: Probabilistic and Statistical Modeling*, Springer (2007),
  equations (7.64)–(7.65).
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped NNReal Topology

namespace MeasureTheory.Measure

/-- The exponential kernel is integrable against the renewal measure of a finite measure whenever
the gap transform at the nonnegative parameter is less than one. -/
theorem integrable_exp_neg_mul_renewalMeasure (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {t : ℝ} (ht : 0 ≤ t) (hF : laplaceTransform F t < 1) :
    Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * p))) F.renewalMeasure := by
  rw [renewalMeasure_def]
  refine integrable_sum_measure (fun n ↦ integrable_exp_neg_mul (F.convolutionPower n) ht) ?_
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← laplaceTransform_apply,
    laplaceTransform_convolutionPower]
  exact (hasSum_geometric_of_lt_one (laplaceTransform_nonneg F t) hF).summable

/-- At a nonnegative parameter where the gap transform is less than one, the Laplace transform
of the renewal measure is the geometric sum of the gap transform. -/
theorem laplaceTransform_renewalMeasure (F : Measure ℝ≥0) [IsFiniteMeasure F]
    {t : ℝ} (ht : 0 ≤ t) (hF : laplaceTransform F t < 1) :
    laplaceTransform F.renewalMeasure t = (1 - laplaceTransform F t)⁻¹ := by
  have hint := F.integrable_exp_neg_mul_renewalMeasure ht hF
  rw [renewalMeasure_def] at hint
  rw [laplaceTransform_apply, renewalMeasure_def, integral_sum_measure hint]
  simp only [← laplaceTransform_apply, laplaceTransform_convolutionPower,
    tsum_geometric_of_lt_one (laplaceTransform_nonneg F t) hF]

/-- **The integrated renewal theorem.** If the tail of a probability law `F` on `ℝ≥0` is
regularly varying with index `-α`, `α < 1`, the product of its renewal mass on `[0, x]` and its
tail at `x` tends to `(Γ(1 + α) Γ(1 - α))⁻¹`. -/
theorem tendsto_renewalMeasure_Iic_mul_tailFn (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {α : ℝ} (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    Tendsto (fun x : ℝ≥0 ↦ F.renewalMeasure.real (Iic x) * tailFn F x) atTop
      (𝓝 (Real.Gamma (1 + α) * Real.Gamma (1 - α))⁻¹) := by
  have htail : 0 < F ({0} : Set ℝ≥0)ᶜ := by
    have hset : {p : ℝ≥0 | 0 < (p : ℝ)} = ({0} : Set ℝ≥0)ᶜ := by
      ext p
      simp [pos_iff_ne_zero]
    rw [← hset, ← measureReal_pos_iff, ← tailFn_def]
    exact hF.pos_of_antitone (antitone_tailFn F) 0
  have hlt {t : ℝ} (ht : 0 < t) : laplaceTransform F t < 1 := by
    simpa only [probReal_univ] using F.laplaceTransform_lt_measureReal_univ ht htail
  have hΓ := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  have hAbel := (tendsto_one_sub_laplaceTransform_div_tailFn F hα hF).comp
    tendsto_inv_atTop_nhdsGT_zero
  have hLaplace : Tendsto
      (fun x : ℝ ↦ laplaceTransform F.renewalMeasure x⁻¹ / (tailFn F x)⁻¹)
      atTop (𝓝 (Real.Gamma (1 - α))⁻¹) := by
    refine (hAbel.inv₀ hΓ.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have ht := inv_pos.mpr hx
    simp only [Function.comp_apply, inv_inv, inv_div,
      F.laplaceTransform_renewalMeasure ht.le (hlt ht), inv_div_inv]
  have hvar : IsRegularlyVarying α (fun x ↦ (tailFn F x)⁻¹) := by simpa using hF.inv
  have hmass := hvar.tendsto_massFunction_div
    (fun _ ht ↦ F.integrable_exp_neg_mul_renewalMeasure ht.le (hlt ht)) hLaplace
  have hcoe : Tendsto (fun x : ℝ≥0 ↦ (x : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  simpa only [Function.comp_def, massFunction_coe, div_eq_mul_inv, inv_inv, mul_inv,
    mul_comm (Real.Gamma (1 - α))⁻¹] using hmass.comp hcoe

/-- The renewal mass function is regularly varying with index `α` when the gap tail is regularly
varying with index `-α`, `α < 1`. -/
theorem isRegularlyVarying_massFunction_renewalMeasure
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {α : ℝ}
    (hα : α < 1) (hF : IsRegularlyVarying (-α) (tailFn F)) :
    IsRegularlyVarying α (massFunction F.renewalMeasure) := by
  have hvar : IsRegularlyVarying α (fun x ↦ (tailFn F x)⁻¹) := by simpa using hF.inv
  have hα₀ : 0 ≤ α := hvar.nonneg_of_monotoneOn (x₀ := 0) fun x _ y _ hxy ↦
    inv_anti₀ (hF.pos_of_antitone (antitone_tailFn F) y) (antitone_tailFn F hxy)
  have hΓ₁ := Real.Gamma_pos_of_pos (zero_lt_one.trans_le (le_add_of_nonneg_right hα₀))
  have hΓ₂ := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  refine hvar.of_tendsto_div ?_ (inv_pos.mpr (mul_pos hΓ₁ hΓ₂))
  refine ((F.tendsto_renewalMeasure_Iic_mul_tailFn hα hF).comp
    Real.tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← massFunction_coe, Real.coe_toNNReal _ hx, div_inv_eq_mul]

end MeasureTheory.Measure
