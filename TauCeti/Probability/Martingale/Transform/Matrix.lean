/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Basic
public import TauCeti.Probability.Martingale.Difference.Matrix

/-!
# Scalar matrices of finite martingale transforms

On a finite discrete sample space with a finite measure, a scalar transform of the conditional
expectations of a terminal function agrees almost everywhere with a scalar matrix applied to
that function at a fixed horizon.
The matrix depends on the horizon, measure, filtration and coefficients, and is independent of the
Banach fibre. This permits interpolating the same finite transform between different fibres
and exponents.

The matrix identity allows arbitrary sample-dependent coefficients. Interpolation uses
endpoint bounds for the fixed transform and does not require predictability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
-/

public section

open MeasureTheory Finset

namespace MeasureTheory.Filtration

variable {K 𝕜 E : Type*}
  {mK : MeasurableSpace K}
  [Semiring 𝕜] [Algebra ℝ 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- The scalar matrix coefficients of a finite conditional-expectation transform, including
its initial conditional expectation. They are independent of the Banach fibre. -/
noncomputable def scalarTransformCoeff (F : Filtration ℕ mK) (μ : Measure K)
    (v : ℕ → K → 𝕜) (n : ℕ) (x y : K) : 𝕜 :=
  ∑ j ∈ range (n + 1), v j x * algebraMap ℝ 𝕜 (TauCeti.diffCoeff μ F j x y)

/-- The coefficients are the weighted sum of the conditional-difference matrices. -/
theorem scalarTransformCoeff_def (F : Filtration ℕ mK) (μ : Measure K)
    (v : ℕ → K → 𝕜) (n : ℕ) (x y : K) :
    F.scalarTransformCoeff μ v n x y =
      ∑ j ∈ range (n + 1), v j x * algebraMap ℝ 𝕜 (TauCeti.diffCoeff μ F j x y) :=
  (rfl)

/-- On a finite discrete sample space with a finite measure, a scalar martingale transform
acts by a matrix independent of the Banach fibre.
The initial conditional expectation is included, and arbitrary sample-dependent scalar
coefficients are allowed. The identity holds almost everywhere, including for measures
with zero-mass atoms. -/
theorem ae_scalarTransform_condExp_eq_sum_smul [Fintype K] [DiscreteMeasurableSpace K]
    (F : Filtration ℕ mK) (μ : Measure K) [IsFiniteMeasure μ] (v : ℕ → K → 𝕜) (n : ℕ) (g : K → E) :
    TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n =ᵐ[μ]
      fun x ↦ ∑ y, F.scalarTransformCoeff μ v n x y • g y := by
  filter_upwards [TauCeti.ae_sum_diffCoeff_smul_eq (ν := μ) (F := F) (fun _ ↦ g)]
    with x hx
  simp only [TauCeti.scalarTransform_eq_sum_jumpDiff, scalarTransformCoeff_def,
    sum_smul, mul_smul, algebraMap_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← smul_sum, hx j, TauCeti.condDiff_eq_jumpDiff]

end MeasureTheory.Filtration

namespace MeasureTheory.Filtration

variable {K 𝕜 : Type*} {mK : MeasurableSpace K}
  [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]

/-- Almost everywhere, a column of the transform matrix is the transform of the conditional
expectations of the singleton indicator at that column's index. -/
theorem ae_scalarTransformCoeff_eq [Finite K] [DiscreteMeasurableSpace K]
    (F : Filtration ℕ mK) (μ : Measure K) [IsFiniteMeasure μ]
    (v : ℕ → K → 𝕜) (n : ℕ) (y : K) :
    (fun x ↦ F.scalarTransformCoeff μ v n x y) =ᵐ[μ]
      TauCeti.scalarTransform v (fun j ↦ μ[Set.indicator {y} (fun _ ↦ (1 : 𝕜)) | F j]) n := by
  classical
  let _ := Fintype.ofFinite K
  filter_upwards [F.ae_scalarTransform_condExp_eq_sum_smul μ v n
    (Set.indicator {y} (fun _ ↦ (1 : 𝕜)))] with x hx
  simpa [Set.indicator_apply, Set.mem_singleton_iff, smul_eq_mul, mul_ite] using hx.symm

end MeasureTheory.Filtration
