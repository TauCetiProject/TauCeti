/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Gaussian
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Normed.Module.TypeCotype.SecondMoment
import TauCeti.Data.ENNReal.Mul

/-!
# Real Gaussian cotype bounds for scalar synthesis

For a finite family of real functions `f i`, write `Sx = ∑ i, f i • x i`.
A scalar upper bound `A` and Gaussian cotype two with constant `C` give
`‖Sx‖₂ ≤ C * A * gaussianSecondMoment x` on arbitrary measure spaces.
The extended seminorm bound implies the real-valued bound for square-integrable columns.

These are the real cotype specializations of the standard Gaussian synthesis estimates in
`TauCeti.Analysis.Normed.Module.TypeCotype.Synthesis.Gaussian`. For the reverse estimate use
`MeasureTheory.Measure.IsStandardGaussianLaw.mul_lawNorm_le_tau_mul_eLpNorm_sum_smul`
with `MeasureTheory.Measure.isStandardGaussianLaw_gaussianReal` and rewrite by
`MeasureTheory.Measure.lawNorm_gaussianReal_two`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–71.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {C : ℝ≥0}

/-- The extended-seminorm form of the Gaussian cotype synthesis estimate.
Only the upper scalar synthesis bound is needed. -/
theorem HasGaussianCotype.eLpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (x : ι → E) {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace ℝ ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖) :
    eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤
      C * A * ENNReal.ofReal (gaussianSecondMoment x) := by
  have hc := TypeCotype.cot_gaussianReal_two_le_iff_hasGaussianCotype.mpr hE
  have hb := isStandardGaussianLaw_gaussianReal.eLpNorm_sum_smul_le_cot_mul_lawNorm x h
  rw [lawNorm_gaussianReal_two] at hb
  exact hb.trans (mul_le_mul' (mul_le_mul' hc le_rfl) le_rfl)

/-- A scalar `L²` synthesis bound gives the corresponding vector-valued bound
in a space of Gaussian cotype two. The measure can be arbitrary, the index type
can be empty, and completeness of the vector space is not required. -/
theorem HasGaussianCotype.lpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : EuclideanSpace ℝ ι,
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖) :
    lpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤ C * A * gaussianSecondMoment x := by
  lift A to ℝ≥0 using hA
  have hscalar (a : EuclideanSpace ℝ ι) :
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖ := by
    have hm : MemLp (fun ω ↦ ∑ i, f i ω * a i) 2 μ :=
      memLp_finsetSum _ fun i _ ↦ (hf i).mul_const (a i)
    rw [← ofReal_lpNorm hm, ENNReal.ofReal_le_coe_mul_ofReal_iff (norm_nonneg _)]
    exact h a
  have hb := hE.eLpNorm_sum_smul_le x hscalar
  simpa only [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (gaussianSecondMoment_nonneg x)] using
    ENNReal.toReal_mono (by finiteness) hb

end TauCeti
