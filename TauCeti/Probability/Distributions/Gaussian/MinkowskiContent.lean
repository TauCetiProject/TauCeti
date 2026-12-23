/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Dilation
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Thickening
import TauCeti.Probability.Distributions.Gaussian.PrekopaLeindler

/-!
# Existence of outer Gaussian Minkowski content

For a closed convex set containing a ball about the origin, the mass of its closed
neighborhood has a finite right derivative at radius zero. This supplies a well-defined
outer Gaussian Minkowski content without requiring smoothness or boundedness of the set.
The content is nonnegative, and each such ball radius times the content is bounded by the
derivative of the mass under dilation.

Log-concavity of neighborhood mass makes its logarithmic secant slopes monotone.
The dilation comparison bounds these slopes from above, giving a finite limit.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Ann. Probab. **27** (1999), 1922–1938, proof of Theorem 1.
-/

public section

open Filter Metric MeasureTheory ProbabilityTheory Set Topology
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {C : Set E} {w : ℝ}

/-- The standard Gaussian mass of the closed neighborhoods of a closed convex set containing
a ball about the origin has a finite right derivative at radius zero. -/
theorem Convex.differentiableWithinAt_measureReal_stdGaussian_cthickening
    (hC : Convex ℝ C) (hclosed : IsClosed C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C) :
    DifferentiableWithinAt ℝ (fun r ↦ (stdGaussian E).real (Metric.cthickening r C)) (Ici 0) 0 := by
  have hne : C.Nonempty := ⟨0, hball (mem_ball_self hw)⟩
  have hpos : 0 < stdGaussian E C :=
    (measure_ball_pos (stdGaussian E) (0 : E) hw).trans_le (measure_mono hball)
  have hreal : 0 < (stdGaussian E).real C :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have heq (r : ℝ) (hr : 0 ≤ r) : Metric.cthickening r C = {x | infDist x C ≤ r} := by
    ext x
    exact ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hne) hr
  have hzero : {x | infDist x C ≤ 0} = C := by
    rw [← heq 0 le_rfl, cthickening_zero, hclosed.closure_eq]
  have hc := hC.concaveOn_log_measureReal_infDist
    (fun _ hθ₀ hθ₁ ↦ TauCeti.Probability.hasPrekopaLeindler_stdGaussian E hθ₀ hθ₁) hpos
  let k : ℝ → ℝ := fun r ↦ 1 + 2 * r / w
  have hk : HasDerivAt k (2 / w) 0 := by
    simpa [k] using (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const w).const_add 1
  have hdilate := TauCeti.Probability.hasDerivAt_measureReal_smul_set_stdGaussian one_pos C
  have hd := hdilate.comp_of_eq 0 hk (by simp [k])
  have hg := hd.log (by simpa [k] using hreal.ne')
  have hf : DifferentiableWithinAt ℝ
      (fun r ↦ Real.log ((stdGaussian E).real {x | infDist x C ≤ r})) (Ici 0) 0 := by
    apply hc.differentiableWithinAt_Ici_of_eventuallyLE hg.hasDerivWithinAt
    · simp [k, hzero]
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [← heq r hr.le]
      apply Real.log_le_log
      · exact hreal.trans_le (measureReal_mono (self_subset_cthickening C))
      · exact measureReal_mono (hC.cthickening_subset_smul hw hball
          (h := r) (h' := 2 * r) (by positivity) (by linarith))
  have hm (r : ℝ) : 0 < (stdGaussian E).real (Metric.cthickening r C) :=
    hreal.trans_le (measureReal_mono (self_subset_cthickening C))
  apply hf.exp.congr_of_eventuallyEq_of_mem _ (by simp)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 ≤ r)
  rw [← heq r hr, Real.exp_log (hm r)]

/-- The outer Gaussian Minkowski content of a closed convex set containing a centered ball
exists, is nonnegative, and is bounded by its dilation derivative divided by the ball radius. -/
theorem Convex.exists_hasDerivWithinAt_measureReal_stdGaussian_cthickening
    (hC : Convex ℝ C) (hclosed : IsClosed C) (hw : 0 < w) (hball : ball (0 : E) w ⊆ C) :
    ∃ D : ℝ, HasDerivWithinAt (fun r ↦ (stdGaussian E).real (Metric.cthickening r C)) D (Ici 0) 0 ∧
      0 ≤ D ∧ w * D ≤ ∫ y in C, ((Module.finrank ℝ E : ℝ) - ‖y‖ ^ 2) ∂stdGaussian E := by
  have hd := (hC.differentiableWithinAt_measureReal_stdGaussian_cthickening
    hclosed hw hball).hasDerivWithinAt
  refine ⟨_, hd, ?_, hC.mul_le_integral_of_hasDerivWithinAt_stdGaussian_cthickening hw hball hd⟩
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 hd))
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [slope_def_field, sub_zero, cthickening_zero, hclosed.closure_eq]
  exact div_nonneg (sub_nonneg.2 (measureReal_mono (self_subset_cthickening C))) hr.le
