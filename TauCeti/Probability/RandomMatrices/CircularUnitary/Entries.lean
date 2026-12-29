/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# Rows and columns of a Haar-random unitary matrix

A column of a Haar-random unitary matrix `U ∈ U(n)` is a uniform point of the unit sphere of `ℂ ^ n`
and so is the conjugate of a row. The squared absolute values of the entries of a column, or of a
row, are therefore a uniform point of the simplex: their joint law is the Dirichlet law with all
concentrations equal to one.

## Main results

* `TauCeti.Probability.map_norm_sq_col_haarProb_unitaryGroup`: the law of the squared absolute
  values in a column.
* `TauCeti.Probability.map_norm_sq_row_haarProb_unitaryGroup`: the law of the squared absolute
  values in a row.

## References

* F. Hiai and D. Petz, *The Semicircle Law, Free Random Variables and Entropy*, Mathematical
  Surveys and Monographs 77, American Mathematical Society, 2000, §4.2.
-/

public section

open MeasureTheory ProbabilityTheory Metric

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared moduli of a family of entries vary continuously with the unitary matrix. -/
theorem continuous_norm_sq_unitaryGroup {𝕜 κ : Type*} [RCLike 𝕜] (r c : κ → ι) :
    Continuous fun U : Matrix.unitaryGroup ι 𝕜 ↦
      WithLp.toLp 2 fun j ↦ ‖(U : Matrix ι ι 𝕜) (r j) (c j)‖ ^ 2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun j ↦ (continuous_subtypeVal.matrix_elem (r j) (c j)).norm.pow 2

/-- The squared absolute values of the entries of a column of a Haar-random unitary matrix have the
Dirichlet law with all concentrations equal to one, the uniform law on the simplex. -/
theorem map_norm_sq_col_haarProb_unitaryGroup (j : ι) :
    (haarProb (Matrix.unitaryGroup ι ℂ)).map
        (fun U : Matrix.unitaryGroup ι ℂ ↦ WithLp.toLp 2 fun i ↦ ‖(U : Matrix ι ι ℂ) i j‖ ^ 2) =
      dirichletMeasure fun _ : ι ↦ 1 := by
  let x : sphere (0 : EuclideanSpace ℂ ι) 1 := ⟨EuclideanSpace.single j 1, by simp⟩
  have hx : Measurable (· • x : Matrix.unitaryGroup ι ℂ → sphere (0 : EuclideanSpace ℂ ι) 1) :=
    measurable_smul_const x
  rw [← map_norm_sq_uniformSphereMeasure, ← map_smul_haarProb_unitaryGroup x,
    Measure.map_map (by fun_prop) hx]
  congr 1 with U i
  simp [x]

/-- The squared absolute values of the entries of a row of a Haar-random unitary matrix have the
Dirichlet law with all concentrations equal to one, the uniform law on the simplex. -/
theorem map_norm_sq_row_haarProb_unitaryGroup (i : ι) :
    (haarProb (Matrix.unitaryGroup ι ℂ)).map
        (fun U : Matrix.unitaryGroup ι ℂ ↦ WithLp.toLp 2 fun j ↦ ‖(U : Matrix ι ι ℂ) i j‖ ^ 2) =
      dirichletMeasure fun _ : ι ↦ 1 := by
  have hcont := continuous_norm_sq_unitaryGroup (𝕜 := ℂ) (fun j ↦ j) (fun _ ↦ i)
  -- The row `i` of `U` is the conjugate of the column `i` of `U⁻¹`, which is also Haar-random.
  have h := map_norm_sq_col_haarProb_unitaryGroup i
  rw [← Measure.map_inv_eq_self (haarProb (Matrix.unitaryGroup ι ℂ)),
    Measure.map_map hcont.measurable measurable_inv] at h
  simpa [Function.comp_def, Matrix.star_apply] using h

end TauCeti.Probability
