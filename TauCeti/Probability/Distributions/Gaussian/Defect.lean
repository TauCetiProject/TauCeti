/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Defect-operator completion of a Gaussian contraction

For a contraction `D : F →L[ℝ] E` between finite-dimensional real inner product spaces,
adding an independent standard Gaussian transformed by the defect operator
`CFC.sqrt (1 - D ∘L D.adjoint)` to the image under `D` gives a standard Gaussian on `E`.
The identity `ContinuousLinearMap.map_add_defect_stdGaussian` includes singular contractions
and zero-dimensional spaces. For the scalar contraction `a • id`, `|a| ≤ 1`, it says that
`a X + √(1 - a²) Y` is standard Gaussian for independent standard Gaussian vectors `X` and `Y`
(`TauCeti.Probability.map_smul_add_sqrt_smul_stdGaussian`); with `a = e^{-t}` this is the
invariance of the standard Gaussian law under the Ornstein–Uhlenbeck (Mehler) transition.

## References

* G. Pisier, *Factorization of Linear Operators and Geometry of Banach Spaces*,
  §3, Lemma 3.5, pp. 33–37.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A contraction of a standard Gaussian becomes standard Gaussian after adding an independent
standard Gaussian transformed by its defect operator. -/
theorem map_add_defect_stdGaussian (D : F →L[ℝ] E) (hD : ‖D‖ ≤ 1) :
    ((stdGaussian F).prod (stdGaussian E)).map
      (D.comp (.fst ℝ F E) + (CFC.sqrt (1 - D ∘L D.adjoint)).comp (.snd ℝ F E)) =
      stdGaussian E := by
  have hdefect : 0 ≤ (1 : E →L[ℝ] E) - D ∘L D.adjoint :=
    sub_nonneg.mpr (D.self_comp_adjoint_le_one_iff.mpr hD)
  let S : E →L[ℝ] E := CFC.sqrt (1 - D ∘L D.adjoint)
  have hS : IsSelfAdjoint S :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (1 - D ∘L D.adjoint))).isSelfAdjoint
  have hSq (z : E) : ‖D.adjoint z‖ ^ 2 + ‖S z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (S z),
      inner_sqrt_apply_sqrt_apply_eq_inner hdefect]
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, comp_apply,
      ← D.adjoint_inner_right, real_inner_self_eq_norm_sq]
    ring
  apply Measure.ext_of_charFun
  funext z
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_map, charFunDual_prod,
    charFun_eq_charFunDual_toDualMap]
  have hinl : ((InnerProductSpace.toDualMap ℝ E z).comp
      (D.comp (.fst ℝ F E) + S.comp (.snd ℝ F E))).comp (.inl ℝ F E) =
      innerSL ℝ (D.adjoint z) := by
    ext w
    simp [InnerProductSpace.toDualMap_apply_apply, adjoint_inner_left]
  have hinr : ((InnerProductSpace.toDualMap ℝ E z).comp
      (D.comp (.fst ℝ F E) + S.comp (.snd ℝ F E))).comp (.inr ℝ F E) =
      innerSL ℝ (S z) := by
    ext w
    simp only [comp_apply, add_apply, inr_apply, map_zero, zero_add,
      InnerProductSpace.toDualMap_apply_apply, innerSL_apply_apply, coe_snd', coe_fst']
    exact (hS.isSymmetric z w).symm
  rw [hinl, hinr, charFunDual_stdGaussian, charFunDual_stdGaussian,
    charFunDual_stdGaussian, ← Complex.exp_add]
  simp only [innerSL_apply_norm, LinearIsometry.norm_map]
  congr 1
  norm_cast
  linarith [hSq z]

end ContinuousLinearMap

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mehler's interpolation.** For `|a| ≤ 1` and independent standard Gaussian vectors `X` and
`Y`, the vector `a X + √(1 - a²) Y` is again standard Gaussian. This is the defect completion
`ContinuousLinearMap.map_add_defect_stdGaussian` of the scalar contraction `a • id`. -/
theorem map_smul_add_sqrt_smul_stdGaussian {a : ℝ} (ha : |a| ≤ 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun q ↦ a • q.1 + √(1 - a ^ 2) • q.2) =
      stdGaussian E := by
  let D : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have ha2 : 0 ≤ 1 - a ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one a).2 ha)
  have hD : ‖D‖ ≤ 1 := (norm_smul_le a (ContinuousLinearMap.id ℝ E)).trans <| by
    rw [Real.norm_eq_abs]
    exact (mul_le_mul ha ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hS : CFC.sqrt (1 - D ∘L D.adjoint) = √(1 - a ^ 2) • ContinuousLinearMap.id ℝ E := by
    have h1 : 1 - D ∘L D.adjoint = algebraMap ℝ≥0 (E →L[ℝ] E) (1 - a ^ 2).toNNReal := by
      ext x
      simp only [map_smul, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_smulₛₗ,
        RingHom.id_apply, ContinuousLinearMap.comp_id, smul_smul, sub_apply,
        one_apply_eq_self, smul_apply,
        ContinuousLinearMap.id_apply, Algebra.algebraMap_eq_smul_one, NNReal.smul_def,
        Real.coe_toNNReal _ ha2, D]
      module
    rw [h1, CFC.sqrt_algebraMap]
    ext x
    simp only [Algebra.algebraMap_eq_smul_one, NNReal.smul_def, Real.coe_sqrt,
      Real.coe_toNNReal _ ha2, smul_apply,
      one_apply_eq_self, ContinuousLinearMap.id_apply]
  have h := D.map_add_defect_stdGaussian hD
  rw [hS] at h
  convert h using 2
  funext q
  simp [D]

/-- The integral form of `TauCeti.Probability.map_smul_add_sqrt_smul_stdGaussian`:
`E f(a X + √(1 - a²) Y) = E f(X)` for `|a| ≤ 1` and independent standard Gaussian vectors `X` and
`Y`. -/
theorem integral_comp_smul_add_sqrt_smul_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : ℝ} (ha : |a| ≤ 1) {f : E → F}
    (hf : AEStronglyMeasurable f (stdGaussian E)) :
    ∫ q, f (a • q.1 + √(1 - a ^ 2) • q.2) ∂(stdGaussian E).prod (stdGaussian E) =
      ∫ x, f x ∂stdGaussian E := by
  rw [← map_smul_add_sqrt_smul_stdGaussian (E := E) ha] at hf ⊢
  rw [integral_map (by fun_prop) hf, map_smul_add_sqrt_smul_stdGaussian ha]

end TauCeti.Probability
