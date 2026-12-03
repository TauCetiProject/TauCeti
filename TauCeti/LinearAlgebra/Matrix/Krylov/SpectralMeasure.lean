/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Vector spectral measure of a Hermitian matrix

Using `Matrix.IsHermitian.eigenvectorBasis` and `MeasureTheory.Measure.dirac`, we construct
`Matrix.IsHermitian.spectralMeasure` on the real eigenvalues of a Hermitian matrix and compute its
total mass in `Matrix.IsHermitian.spectralMeasure_univ`.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- The spectral measure of a Hermitian matrix `A` at a vector `b`: at each eigenvalue, sum the
squared norms of the coordinates of `b` in the corresponding orthonormal eigenvectors. -/
noncomputable def spectralMeasure (hA : A.IsHermitian) (b : EuclideanSpace 𝕜 ι) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr b i‖ ^ 2) • Measure.dirac (hA.eigenvalues i)

/-- The defining weighted Dirac sum for the spectral measure. -/
theorem spectralMeasure_eq_sum_dirac (hA : A.IsHermitian) (b : EuclideanSpace 𝕜 ι) :
    hA.spectralMeasure b =
      ∑ i, ENNReal.ofReal (‖hA.eigenvectorBasis.repr b i‖ ^ 2) •
        Measure.dirac (hA.eigenvalues i) := by
  rw [spectralMeasure]

/-- The total mass of the spectral measure at `b` is the squared norm of `b`. -/
@[simp]
theorem spectralMeasure_univ (hA : A.IsHermitian) (b : EuclideanSpace 𝕜 ι) :
    hA.spectralMeasure b Set.univ = ENNReal.ofReal (‖b‖ ^ 2) := by
  have hnorm : ∑ i, ‖hA.eigenvectorBasis.repr b i‖ ^ 2 = ‖b‖ ^ 2 := by
    simpa only [OrthonormalBasis.repr_apply_apply] using
      hA.eigenvectorBasis.sum_sq_norm_inner_right b
  rw [spectralMeasure_eq_sum_dirac, ← hnorm, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]

end Matrix.IsHermitian
