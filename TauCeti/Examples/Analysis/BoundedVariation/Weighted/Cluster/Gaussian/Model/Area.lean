/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.Cluster.Gaussian.Model.Area
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Checks: model interface areas for two cells

For `q = 2` the tangent space `simplexTangent (Fin 2)` is a line, with unit vector
`u = (e_0 − e_1)/√2` (`TauCeti.modelInterfaceNormal 1 0`), and the closed face of the model
cluster with apex `x` is the single point `x`. The zero-dimensional Hausdorff measure counts
points, so the model interface area is the Gaussian density at `x`:
`A^m_01(x) = φ(‖x‖)`, and `A^m_01(t u) = φ(t)`, with `φ = gaussianPDFReal 0 1`.
-/

public section

noncomputable section

open Set MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Pointwise

namespace TauCeti.Examples.GaussianModelArea

/-- For two cells the closed face of the model cluster with apex `x` is the point `x`. -/
theorem vadd_modelInterface_two (x : simplexTangent (Fin 2)) :
    x +ᵥ modelInterface 2 0 1 = {x} := by
  ext z
  rw [mem_vadd_modelInterface, mem_modelInterface, mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    have hs := mem_simplexTangent.1 (z - x).property
    rw [Fin.sum_univ_two] at hs
    rw [← sub_eq_zero]
    ext k
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Submodule.coe_zero, PiLp.zero_apply] <;>
      linarith
  · rintro rfl
    simp

/-- For two cells, the model interface area at `x` is `φ(‖x‖)`. -/
theorem modelInterfaceArea_two (x : simplexTangent (Fin 2)) :
    modelInterfaceArea 2 0 1 x = ENNReal.ofReal (gaussianPDFReal 0 1 ‖x‖) := by
  have hdim : Module.finrank ℝ (simplexTangent (Fin 2)) = 1 := by
    rw [finrank_simplexTangent, Fintype.card_fin]
  rw [modelInterfaceArea_def, vadd_modelInterface_two, lintegral_singleton, Nat.sub_self,
    euclideanHausdorffMeasure_zero_apply, encard_singleton, ENat.toENNReal_one, mul_one,
    exp_neg_gaussianWeight_of_norm_eq rfl, hdim, gaussianPDFReal_def]
  congr 1
  beta_reduce
  rw [Nat.cast_one, neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, NNReal.coe_one,
    mul_one, sub_zero, neg_div, mul_one]

/-- `A^m_01(t u) = φ(t)` along the unit vector `u = (e_0 − e_1)/√2`. -/
example (t : ℝ) :
    modelInterfaceArea 2 0 1 (t • modelInterfaceNormal 1 0) =
      ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
  rw [modelInterfaceArea_two, norm_smul, ← Submodule.norm_coe,
    norm_modelInterfaceNormal (by decide), mul_one,
    Real.norm_eq_abs]
  simp [gaussianPDFReal_def, sq_abs]

end TauCeti.Examples.GaussianModelArea
