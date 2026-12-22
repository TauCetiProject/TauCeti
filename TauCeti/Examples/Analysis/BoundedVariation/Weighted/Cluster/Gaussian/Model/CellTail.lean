/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.CellTail
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Checks: Gaussian tail bound for the model cells

* At the apex `0` the tail bound reads `γ(Ω^m_i) ≤ 1 − Φ(0) = 1/2`, for every `q ≥ 2`.
* Moving the apex along the cell ray, `x_t = t (q e_i − (1, …, 1))`, the `i`-th coordinate
  `t (q − 1)` tends to `∞`, and the measure of the cell `x_t + Ω^m_i` tends to `0`.
-/

public section

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory TauCeti
open scoped Topology

namespace TauCeti.Examples.GaussianModelCellTail

/-- At the apex `0` every model cell has standard Gaussian measure at most `1/2`. -/
example {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    (stdGaussian (simplexTangent (Fin q))).real (modelCell q i) ≤ 1 / 2 := by
  have h := measureReal_stdGaussian_translatedModelCell_le hq 0 i
  have hΦ := Probability.cdf_gaussianReal_zero_one_neg 0
  rw [neg_zero] at hΦ
  simp only [translatedModelCell_zero, ZeroMemClass.coe_zero, PiLp.zero_apply, mul_zero] at h
  linarith

/-- Moving the apex to infinity along the cell ray sends the measure of the cell to `0`. -/
example {q : ℕ} (hq : 2 ≤ q) (i : Fin q) :
    Tendsto (fun t : ℝ =>
      (stdGaussian (simplexTangent (Fin q))).real (translatedModelCell (t • modelCellRay i) i))
      atTop (𝓝 0) := by
  have hq1 : (0 : ℝ) < q - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  refine tendsto_measureReal_stdGaussian_translatedModelCell hq i ?_
  have h : (fun t : ℝ => (t • modelCellRay i).val i) = fun t : ℝ => t * ((q : ℝ) - 1) := by
    funext t
    simp [modelCellRay_apply]
  rw [h]
  exact tendsto_id.atTop_mul_const hq1

end TauCeti.Examples.GaussianModelCellTail
