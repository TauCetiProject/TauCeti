/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Geometry.MeasureTheory.DilationInvariant
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Radial

/-!
# The weight of a stationary cone

Let `V` be a stationary `k`-varifold on a finite-dimensional real inner product space `E`, and
`x ∈ E`. If the position vector `y - x` lies in the plane `P` for `V`-almost every `(y, P)`, then
the weight of `V` is invariant under the dilations about `x`: all the blow-ups `‖V‖_{x,r}`, `r > 0`,
agree with the translate of `‖V‖` that takes `x` to `0`
(`Euclidean.IsStationary.blowUp_weight_eq_map_sub`).

The hypothesis holds over a ball `B_ρ(x)` when the mass ratio `σ⁻ᵏ ‖V‖(B_σ(x))` is constant for
`0 < σ ≤ ρ`, the case of equality in the monotonicity formula
(`Euclidean.IsStationary.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq`). Conversely,
if it holds for `V`-almost every `(y, P)`, then the mass ratio is constant over all radii
(`Euclidean.IsStationary.zpow_mul_weight_real_ball_eq`).

Only the weight is shown to be invariant, not the varifold with its planes.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 19.3 and §42.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {x : E} {r : ℝ}

/-- **The weight of a stationary cone is dilation invariant.** Let `V` be a stationary varifold on
`E` such that `y - x` lies in the plane `P` for `V`-almost every `(y, P)`. Then every blow-up
`‖V‖_{x,r}`, `r > 0`, of its weight is the translate of `‖V‖` that takes `x` to `0`; that is,
`‖V‖(x + r A) = rᵏ ‖V‖(x + A)` for every set `A`, by
`MeasureTheory.Measure.measure_vadd_smul_of_blowUp_eq_map_sub`. -/
theorem IsStationary.blowUp_weight_eq_map_sub {V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)}
    [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hcone : ∀ᵐ p ∂V, (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x) (hr : 0 < r) :
    (weight V).blowUp k x r = (weight V).map (· - x) := by
  have : IsFiniteMeasureOnCompacts (weight V) :=
    ⟨fun K hK ↦ weight_lt_top_of_isCompact hK (by simp)⟩
  refine Measure.blowUp_eq_map_sub_of_forall_integral_fderiv (fun φ hφ hφc ↦ ?_) hr
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hcont : Continuous fun y ↦ fderiv ℝ φ y (y - x) :=
    (hφ₁.continuous_fderiv one_ne_zero).clm_apply (by fun_prop)
  rw [← hV.mul_integral_weight_add_integral_radial_fderiv_eq_zero x ⟨φ, hφ₁, hφc, by simp⟩,
    integral_weight hcont.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hcone] with p hp
  simp [hp]

end Euclidean
