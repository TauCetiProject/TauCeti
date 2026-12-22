/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SkewHermitian
import TauCeti.Analysis.Matrix.SkewAdjoint
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Reindex
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Haar.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Reindexing the Cayley measure of a unitary group

Let `A` be a Hermitian complex matrix indexed by `n`, and let `e : n ≃ m`. Reindexing the matrices
along `e` is an isomorphism from `U(A) = Matrix.unitaryGroupOf A` onto the unitary group of the
reindexed form (`Matrix.unitaryGroupOf.reindexContinuousMulEquiv`), and in Cayley coordinates it is
the reindexing `Matrix.reindexSkewAdjoint` of skew-Hermitian matrices. It preserves the Cayley
density, so it carries the Cayley measure of `A` built from `μ` to the Cayley measure of the
reindexed form built from the image of `μ`.

`Matrix.unitaryGroupOf.map_transport_cayleyMeasure` compares the Cayley measures of two congruent
forms with the same index type. Here the index type changes, for instance from a sum type to
`Fin r`.

## Main results

* `Matrix.unitaryGroupOf.cayleyDensity_reindexSkewAdjoint`,
  `Matrix.unitaryGroupOf.reindexSkewAdjoint_mem_cayleyChartSource_iff`: the density and the source
  of the chart are preserved.
* `Matrix.unitaryGroupOf.cayleyChart_reindexSkewAdjoint`,
  `Matrix.unitaryGroupOf.cayleyChartUnitary_reindexSkewAdjoint`: the chart commutes with reindexing.
* `Matrix.unitaryGroupOf.map_reindexContinuousMulEquiv_cayleyMeasure`: the image of the Cayley
  measure.
* `Matrix.map_reindexSkewAdjoint_refl`, `Matrix.map_reindexSkewAdjoint_map_reindexSkewAdjoint`:
  reindexing measures on skew-Hermitian matrices along the identity, and along a composite.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Matrix

variable {n m p : Type*}

/-- A measure on skew-Hermitian matrices is unchanged by reindexing along the identity. -/
theorem map_reindexSkewAdjoint_refl (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) :
    μ.map (reindexSkewAdjoint ℝ (Equiv.refl n)) = μ := by
  rw [reindexSkewAdjoint_refl]
  exact Measure.map_id

/-- Reindexing a measure on skew-Hermitian matrices along `e` and then along `e'` is reindexing it
along `e.trans e'`. -/
@[simp]
theorem map_reindexSkewAdjoint_map_reindexSkewAdjoint [Finite n] [Finite m] [Finite p]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) (e : n ≃ m) (e' : m ≃ p) :
    (μ.map (reindexSkewAdjoint ℝ e)).map (reindexSkewAdjoint ℝ e') =
      μ.map (reindexSkewAdjoint ℝ (e.trans e')) := by
  rw [Measure.map_map (continuous_reindexSkewAdjoint (R := ℝ) (α := ℂ) e').measurable
    (continuous_reindexSkewAdjoint (R := ℝ) (α := ℂ) e).measurable, ← reindexSkewAdjoint_trans]
  rfl

end Matrix

namespace Matrix.unitaryGroupOf

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℂ}

/-- Reindexing carries `1 + c A⁻¹ S` to the same expression for the reindexed matrices. -/
private theorem one_add_smul_inv_mul_reindexSkewAdjoint (e : n ≃ m) (A : Matrix n n ℂ) (c : ℂ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    1 + c • ((A.submatrix e.symm e.symm)⁻¹ * (reindexSkewAdjoint ℝ e S : Matrix m m ℂ)) =
      (1 + c • (A⁻¹ * (S : Matrix n n ℂ))).submatrix e.symm e.symm := by
  rw [coe_reindexSkewAdjoint_apply, inv_submatrix_equiv, submatrix_mul_equiv]
  simp [submatrix_add, submatrix_smul]

/-- Reindexing carries `1 - A⁻¹ S / 2` to the same expression for the reindexed matrices. -/
private theorem one_sub_smul_inv_mul_reindexSkewAdjoint (e : n ≃ m) (A : Matrix n n ℂ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    1 - (2 : ℂ)⁻¹ • ((A.submatrix e.symm e.symm)⁻¹ * (reindexSkewAdjoint ℝ e S : Matrix m m ℂ)) =
      (1 - (2 : ℂ)⁻¹ • (A⁻¹ * (S : Matrix n n ℂ))).submatrix e.symm e.symm := by
  simpa only [neg_smul, ← sub_eq_add_neg] using
    one_add_smul_inv_mul_reindexSkewAdjoint e A (-(2 : ℂ)⁻¹) S

/-- Reindexing preserves the Cayley density. -/
@[simp]
theorem cayleyDensity_reindexSkewAdjoint (e : n ≃ m) (A : Matrix n n ℂ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyDensity (A.submatrix e.symm e.symm) (reindexSkewAdjoint ℝ e S) = cayleyDensity A S := by
  rw [cayleyDensity_def, cayleyDensity_def, one_sub_smul_inv_mul_reindexSkewAdjoint,
    det_submatrix_equiv_self, Fintype.card_congr e]

/-- Reindexing preserves the source of the Cayley chart. -/
@[simp]
theorem reindexSkewAdjoint_mem_cayleyChartSource_iff (e : n ≃ m)
    {S : skewAdjoint.submodule ℝ (Matrix n n ℂ)} :
    reindexSkewAdjoint ℝ e S ∈ cayleyChartSource (A.submatrix e.symm e.symm) ↔
      S ∈ cayleyChartSource A := by
  rw [mem_cayleyChartSource, mem_cayleyChartSource, one_sub_smul_inv_mul_reindexSkewAdjoint,
    isUnit_submatrix_equiv]

/-- The Cayley chart commutes with reindexing. -/
@[simp]
theorem cayleyChart_reindexSkewAdjoint (e : n ≃ m) (A : Matrix n n ℂ)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyChart (A.submatrix e.symm e.symm) (reindexSkewAdjoint ℝ e S) =
      (cayleyChart A S).submatrix e.symm e.symm := by
  rw [cayleyChart_eq, cayleyChart_eq, one_sub_smul_inv_mul_reindexSkewAdjoint,
    one_add_smul_inv_mul_reindexSkewAdjoint, inv_submatrix_equiv, submatrix_mul_equiv]

/-- The group-valued Cayley chart commutes with reindexing. -/
@[simp]
theorem cayleyChartUnitary_reindexSkewAdjoint (hA : A.IsHermitian) (e : n ≃ m)
    (S : skewAdjoint.submodule ℝ (Matrix n n ℂ)) :
    cayleyChartUnitary (A.submatrix e.symm e.symm) (reindexSkewAdjoint ℝ e S) =
      reindexContinuousMulEquiv e A (cayleyChartUnitary A S) := by
  by_cases hS : S ∈ cayleyChartSource A
  · apply unitaryGroupOf.ext
    rw [coe_reindexContinuousMulEquiv_apply, coe_cayleyChartUnitary hA hS,
      coe_cayleyChartUnitary (hA.submatrix e.symm)
        ((reindexSkewAdjoint_mem_cayleyChartSource_iff e).2 hS), cayleyChart_reindexSkewAdjoint]
  · rw [cayleyChartUnitary_of_notMem hS, map_one, cayleyChartUnitary_of_notMem
      (mt (reindexSkewAdjoint_mem_cayleyChartSource_iff e).1 hS)]

variable [MeasurableSpace (unitaryGroupOf A)] [BorelSpace (unitaryGroupOf A)]

/-- **Reindexing the Cayley measure.** The reindexing of unitary groups along `e : n ≃ m` carries
the Cayley measure of `A` built from `μ` to the Cayley measure of the reindexed form built from the
image of `μ`. -/
theorem map_reindexContinuousMulEquiv_cayleyMeasure (hA : A.IsHermitian) (e : n ≃ m)
    [MeasurableSpace (unitaryGroupOf (A.submatrix e.symm e.symm))]
    [BorelSpace (unitaryGroupOf (A.submatrix e.symm e.symm))]
    (μ : Measure (skewAdjoint.submodule ℝ (Matrix n n ℂ))) :
    (cayleyMeasure A μ).map (reindexContinuousMulEquiv e A) =
      cayleyMeasure (A.submatrix e.symm e.symm) (μ.map (reindexSkewAdjoint ℝ e)) := by
  have hρ : Measurable (reindexSkewAdjoint ℝ e) :=
    (continuous_reindexSkewAdjoint (R := ℝ) (α := ℂ) e).measurable
  have hA' : (A.submatrix e.symm e.symm).IsHermitian := hA.submatrix e.symm
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hG : Measurable fun S : skewAdjoint.submodule ℝ (Matrix m m ℂ) ↦
      cayleyDensity (A.submatrix e.symm e.symm) S *
        F (cayleyChartUnitary (A.submatrix e.symm e.symm) S) :=
    measurable_cayleyDensity.mul (hF.comp (measurable_cayleyChartUnitary hA'))
  rw [lintegral_map hF (map_continuous (reindexContinuousMulEquiv e A)).measurable,
    lintegral_cayleyMeasure _ hA, lintegral_cayleyMeasure _ hA',
    lintegral_map hG hρ]
  simp only [cayleyDensity_reindexSkewAdjoint, cayleyChartUnitary_reindexSkewAdjoint hA]

end Matrix.unitaryGroupOf
