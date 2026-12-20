/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Defect-operator completion of a Gaussian contraction

For a contraction `D : F →L[ℝ] E` between finite-dimensional real inner product spaces,
adding an independent standard Gaussian transformed by the defect operator
`CFC.sqrt (1 - D ∘L D.adjoint)` to the image under `D` gives a standard Gaussian on `E`.
The identity `ContinuousLinearMap.map_add_defect_stdGaussian` includes singular contractions
and zero-dimensional spaces. For the scalar contraction `a • id`, `|a| ≤ 1`, it says that
`a X + √(1 - a²) Y` is standard Gaussian for independent standard Gaussian vectors `X` and `Y`.
This scalar case holds for every centred Gaussian measure `μ` on a separable Banach space, by
rotation invariance of `μ.prod μ`
(`ProbabilityTheory.IsGaussian.map_smul_add_sqrt_smul_eq_self`); with `a = e^{-t}` it is the
invariance of a centred Gaussian law under the Ornstein–Uhlenbeck (Mehler) transition.

## References

* G. Pisier, *Factorization of Linear Operators and Geometry of Banach Spaces*,
  §3, Lemma 3.5, pp. 33–37.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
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

namespace ProbabilityTheory.IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- **Mehler's interpolation.** For a centred Gaussian measure `μ`, `|a| ≤ 1` and independent
vectors `X` and `Y` with law `μ`, the vector `a X + √(1 - a²) Y` again has law `μ`. This is the
first coordinate of the rotation of angle `arccos a`, under which `μ.prod μ` is invariant
(`ProbabilityTheory.IsGaussian.map_rotation_eq_self`). -/
theorem map_smul_add_sqrt_smul_eq_self (hμ : μ[id] = 0) {a : ℝ} (ha : |a| ≤ 1) :
    (μ.prod μ).map (fun q ↦ a • q.1 + √(1 - a ^ 2) • q.2) = μ := by
  have hf : (fun q : E × E ↦ a • q.1 + √(1 - a ^ 2) • q.2) =
      Prod.fst ∘ ContinuousLinearMap.rotation (Real.arccos a) := by
    funext q
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply,
      Real.cos_arccos (abs_le.1 ha).1 (abs_le.1 ha).2, Real.sin_arccos]
  rw [hf, ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation _).continuous.measurable,
    map_rotation_eq_self hμ, Measure.map_fst_prod, measure_univ, one_smul]

/-- The integral form of `ProbabilityTheory.IsGaussian.map_smul_add_sqrt_smul_eq_self`:
`E f(a X + √(1 - a²) Y) = E f(X)` for `|a| ≤ 1` and independent vectors `X` and `Y` with the same
centred Gaussian law `μ`. -/
theorem integral_comp_smul_add_sqrt_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hμ : μ[id] = 0) {a : ℝ} (ha : |a| ≤ 1) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    ∫ q, f (a • q.1 + √(1 - a ^ 2) • q.2) ∂μ.prod μ = ∫ x, f x ∂μ := by
  have h := map_smul_add_sqrt_smul_eq_self hμ ha
  rw [← h] at hf
  rw [← integral_map (by fun_prop) hf, h]

end ProbabilityTheory.IsGaussian
