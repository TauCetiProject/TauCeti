/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.ScalarTransform
public import TauCeti.Probability.Martingale.TypeCotype.Matrix

/-!
# Scalar matrices of finite martingale transforms

On a finite discrete measure space, a scalar transform of the conditional expectations of
a terminal function is a scalar matrix applied to that function. The matrix depends on the
measure, filtration and coefficients, and is independent of the Banach fibre. This permits
interpolating the same finite transform between different fibres and exponents.

The coefficients may depend on the sample point. Predictability is needed for martingale
estimates, but not for this matrix identity.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
-/

public section

open MeasureTheory Finset

namespace MeasureTheory.Filtration

variable {K 𝕜 E : Type*} [Fintype K] [DecidableEq K]
  {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  [Ring 𝕜] [Algebra ℝ 𝕜]
  [NormedAddCommGroup E] [Module 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- A finite scalar martingale transform acts by a matrix independent of the Banach fibre.
The initial conditional expectation is included, and arbitrary sample-dependent scalar
coefficients are allowed. The identity holds almost everywhere, including for measures
with zero-mass atoms. -/
theorem ae_scalarTransform_condExp_eq_sum_smul (F : Filtration ℕ mK)
    (μ : Measure K) [IsFiniteMeasure μ] (v : ℕ → K → 𝕜) (n : ℕ) (g : K → E) :
    TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n =ᵐ[μ]
      fun x ↦ ∑ y, (∑ j ∈ range (n + 1),
        v j x * algebraMap ℝ 𝕜 (TauCeti.diffCoeff μ F j x y)) • g y := by
  filter_upwards [TauCeti.ae_sum_diffCoeff_smul_eq (ν := μ) (F := F) (fun _ ↦ g)]
    with x hx
  have hsum : ∑ j ∈ range (n + 1), v j x • TauCeti.condDiff μ F g j x =
      TauCeti.scalarTransform v (fun j ↦ μ[g | F j]) n x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, TauCeti.condDiff_succ, TauCeti.scalarTransform_succ]
  rw [← hsum]
  simp only [sum_smul, mul_smul, algebraMap_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by rw [← smul_sum, hx j]

end MeasureTheory.Filtration
