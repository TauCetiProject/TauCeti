/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic
import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Randomized
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Probability.Distributions.Rademacher.Realization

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
These are the real cotype specializations of the randomized synthesis estimates in
`TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Randomized`.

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
  have hc := TypeCotype.cot_gaussianReal_two_le_iff_hasGaussianCotype.mpr hE
  have hb := Measure.isStandardGaussianLaw_gaussianReal.eLpNorm_lawNorm_smul_le_cot_mul_lawNorm
    hν h0 hA x
  rw [Measure.lawNorm_gaussianReal_two] at hb
  exact hb.trans (by gcongr)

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
