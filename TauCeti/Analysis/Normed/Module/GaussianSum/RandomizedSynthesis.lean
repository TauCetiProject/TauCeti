/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Synthesis
public import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.PiLp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Randomized scalar synthesis in spaces of Gaussian cotype two

Independent centered coefficients make arbitrary square-integrable scalar columns orthogonal.
Consequently the spatial `L²` norm of their randomized vector sum is bounded by the Gaussian
cotype-two constant, the largest scalar column norm, and the Gaussian second moment of the
vector tuple. No scalar synthesis bound or orthogonality of the original columns is needed.

The coefficient law may be any centered real probability law of finite second moment; its
`L²` norm appears as an additional factor. For real signs this factor is one. The spatial
measure is arbitrary, and the vector space need not be complete. These estimates allow scalar
columns to be treated using only their individual sizes in Gaussian comparison arguments.
The vector estimate uses `HasGaussianCotype.eLpNorm_sum_smul_le` on the product of the
spatial space and the coefficient space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–73.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {C A : ℝ≥0}

private theorem eLpNorm_randomized_sum_smul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ι → Ω → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (fun z : Ω × (ι → ℝ) ↦ f i z.1 * z.2 i)
      (μ.prod (Measure.pi fun _ : ι ↦ ν))) (x : ι → E) :
    eLpNorm (fun z : Ω × (ι → ℝ) ↦ ∑ i, (f i z.1 * z.2 i) • x i) 2
        (μ.prod (Measure.pi fun _ : ι ↦ ν)) =
      eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hF i).smul_const (x i))]
  have heq (ω : Ω) (z : ι → ℝ) :
      (∑ i, (f i ω * z i) • x i) = ∑ i, z i • (f i ω • x i) := by
    simp only [smul_smul, mul_comm]
  simp_rw [heq]
  simp only [← Measure.lawNorm_def]

/-- In a space of Gaussian cotype two, the randomized synthesis of arbitrary scalar `L²`
columns is bounded by `C · A · ‖id‖₂ · G₂(x)`: the Gaussian cotype-two constant, the
largest column `L²` norm, the coefficient law’s `L²` norm, and the Gaussian second moment
of the vector tuple. Any centered real coefficient law with finite second moment is allowed.
No finiteness assumption on the spatial measure is required. -/
theorem HasGaussianCotype.eLpNorm_lawNorm_smul_le (hE : HasGaussianCotype E 2 C)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (h0 : ∫ z, z ∂ν = 0) {f : ι → Ω → ℝ}
    (hA : ∀ i, eLpNorm (f i) 2 μ ≤ A) (x : ι → E) :
    eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • x i)) 2 μ ≤
      C * A * eLpNorm id 2 ν * ENNReal.ofReal (gaussianSecondMoment x) := by
  classical
  have hf (i : ι) : MemLp (f i) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
      ((hA i).trans_lt ENNReal.coe_lt_top)
  let : MeasurableSpace ι := ⊤
  let P := Measure.pi fun _ : ι ↦ ν
  let F : ι → Ω × (ι → ℝ) → ℝ := fun i z ↦ f i z.1 * z.2 i
  have hz (i : ι) : MemLp (fun z : ι → ℝ ↦ z i) 2 P :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  have hF (i : ι) : MemLp (F i) 2 (μ.prod P) := (hf i).mul_prod (hz i)
  have hscalar (a : EuclideanSpace ℝ ι) :
      eLpNorm (fun z ↦ ∑ i, F i z * a i) 2 (μ.prod P) ≤
        (A * (eLpNorm id 2 ν).toNNReal : ℝ≥0) * ENNReal.ofReal ‖a‖ := by
    have heq : eLpNorm (fun z ↦ ∑ i, F i z * a i) 2 (μ.prod P) =
        eLpNorm (fun ω ↦ ν.lawNorm 2 (fun i ↦ f i ω • a i)) 2 μ := by
      simpa only [smul_eq_mul] using eLpNorm_randomized_sum_smul
        (fun i ↦ (hF i).aestronglyMeasurable) (fun i ↦ a i)
    rw [heq]
    rw [eLpNorm_lawNorm_two_smul hν h0 (fun i ↦ (hf i).aestronglyMeasurable)]
    have hb : eLpNorm (fun i ↦ eLpNorm (f i) 2 μ * ‖a i‖ₑ) 2 Measure.count ≤
        A * ENNReal.ofReal ‖a‖ := by
      simpa only [eLpNorm_count_eq_enorm_toLp, eNorm_eq_self, WithLp.toLp_ofLp,
        ofReal_norm] using eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
          (μ := Measure.count) (f := fun i ↦ eLpNorm (f i) 2 μ * ‖a i‖ₑ) .of_discrete
          (g := fun i ↦ a i) (.of_forall fun i ↦ by
            simpa only [eNorm_eq_self] using mul_le_mul' (hA i) (le_refl ‖a i‖ₑ))
    simpa only [ENNReal.coe_mul, ENNReal.coe_toNNReal hν.eLpNorm_ne_top,
      mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_left hb (eLpNorm id 2 ν)
  have hb := hE.eLpNorm_sum_smul_le hF x hscalar
  rw [eLpNorm_randomized_sum_smul (fun i ↦ (hF i).aestronglyMeasurable)] at hb
  simpa only [ENNReal.coe_mul,
    ENNReal.coe_toNNReal hν.eLpNorm_ne_top, mul_assoc] using hb

/-- In a space of Gaussian cotype two with constant `C`, if each real scalar column `f i`
has `L²` norm at most `A`, then the spatial `L²` norm of
`ω ↦ rademacherSecondMoment (fun i ↦ f i ω • x i)` is at most
`C * A * gaussianSecondMoment x`. The vectors may also lie in a complex normed space,
using its underlying real normed-space structure. -/
theorem HasGaussianCotype.eLpNorm_rademacherSecondMoment_smul_le
    [DecidableEq ι] (hE : HasGaussianCotype E 2 C) {f : ι → Ω → ℝ}
    (hA : ∀ i, eLpNorm (f i) 2 μ ≤ A) (x : ι → E) :
    eLpNorm (fun ω ↦ ENNReal.ofReal (rademacherSecondMoment (fun i ↦ f i ω • x i))) 2 μ ≤
      C * A * ENNReal.ofReal (gaussianSecondMoment x) := by
  simpa only [Measure.lawNorm_rademacherMeasure_two,
    Measure.isUnitLaw_rademacherMeasure.eLpNorm_id two_ne_zero, mul_one] using
    hE.eLpNorm_lawNorm_smul_le (Measure.isUnitLaw_rademacherMeasure.memLp_id 2)
      Probability.integral_id_rademacherMeasure hA x

end TauCeti
