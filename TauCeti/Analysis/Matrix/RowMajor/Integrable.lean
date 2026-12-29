/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of finite maxima of bilinear forms on reshaped matrices
-/

public section

open MeasureTheory Finset EuclideanSpace
open scoped RealInnerProductSpace

/-- The maximum of finitely many bilinear forms `⟪vₚ, G uₚ⟫` of an integrable random
matrix `G` is integrable. -/
theorem MeasureTheory.Integrable.sup'_inner_toEuclideanLin_toMatrix
    {Ω ι m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [Fintype m] [Fintype n] [Nonempty ι] [DecidableEq n]
    {X : Ω → EuclideanSpace ℝ (m × n)} (hX : Integrable X μ)
    (u : ι → EuclideanSpace ℝ n) (v : ι → EuclideanSpace ℝ m) :
    Integrable (fun ω ↦ univ.sup' univ_nonempty fun p ↦
      ⟪v p, (toMatrix (X ω)).toEuclideanLin (u p)⟫) μ := by
  refine integrable_finset_sup' univ_nonempty fun p _ ↦ ?_
  simp only [Matrix.inner_toEuclideanLin_eq_sum_prod, toMatrix_apply]
  exact integrable_finsetSum _ fun q _ ↦
    (integrable_piLp_iff.1 hX q).const_mul _
