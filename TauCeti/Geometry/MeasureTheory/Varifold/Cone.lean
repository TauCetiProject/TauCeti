/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
import TauCeti.Geometry.MeasureTheory.DilationInvariant
import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Radial
import TauCeti.Geometry.MeasureTheory.Varifold.Monotonicity.Identity

/-!
# Stationary varifolds with constant mass ratio

Let `V` be a stationary `k`-varifold on an open set `W` of a finite-dimensional real inner product
space `E`, and `x ∈ E`. By the monotonicity identity the mass ratio `ρ⁻ᵏ ‖V‖(B_ρ(x))` is
non-decreasing in `ρ`. This file treats the case of equality.

* If the mass ratio is constant on `(0, ρ]`, then the position vector `y - x` lies in the plane
  `P` for `V`-almost every `(y, P)` over the ball `B_ρ(x)`
  (`Euclidean.IsStationary.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq`). The
  converse is `Euclidean.IsStationary.zpow_mul_weight_real_ball_eq`.
* If `W = E` and `y - x ∈ P` for `V`-almost every `(y, P)`, then the weight of `V` is invariant
  under the dilations about `x`: all the blow-ups `‖V‖_{x,r}` agree with the translate of `‖V‖`
  that takes `x` to `0` (`Euclidean.IsStationary.blowUp_weight_eq_map_sub`).

Only the weight is shown to be invariant, not the varifold with its planes.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 19.3 and §42.
-/

public section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {x : E} {r ρ : ℝ}

/-- **Equality in the monotonicity formula.** If `V` is stationary, the closed ball of radius `ρ`
about `x` lies in `W` and the mass ratio `σ⁻ᵏ ‖V‖(B_σ(x))` is the same for all `0 < σ ≤ ρ`, then
`y - x` lies in the plane `P` for `V`-almost every `(y, P)` with `|y - x| < ρ`. -/
theorem IsStationary.ae_apply_sub_eq_sub_of_forall_zpow_mul_weight_real_ball_eq {W : Opens E}
    {V : Measure (W × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V] (hV : IsStationary V)
    (hρW : closedBall x ρ ⊆ W)
    (h : ∀ σ ∈ Ioo 0 ρ, σ ^ (-(k : ℤ)) * (weight V).real (ball x σ) =
      ρ ^ (-(k : ℤ)) * (weight V).real (ball x ρ)) :
    ∀ᵐ p ∂V, ‖(p.1 : E) - x‖ < ρ → (p.2 : E →L[ℝ] E) (p.1 - x) = p.1 - x := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · exact ae_of_all _ fun p hp ↦ absurd ((norm_nonneg _).trans_lt hp) hρ.not_gt
  have hint := hV.integrableOn_zpow_mul_norm_sub_apply_sq hρW
  -- The normal terms over the annuli `{σ ≤ r < ρ}` vanish, hence so does the one over the ball.
  have hzero : ∫ p in {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ},
      ‖(p.1 : E) - x‖ ^ (-(k : ℤ) - 2) *
        ‖(p.1 : E) - x - (p.2 : E →L[ℝ] E) (p.1 - x)‖ ^ 2 ∂V = 0 := by
    refine tendsto_nhds_unique (tendsto_setIntegral_zpow_mul_norm_sub_apply_sq hint)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hρ] with σ hσ
    rw [← hV.monotonicity_identity hσ.1 hσ.2.le hρW, h σ hσ, sub_self]
  have hmeas : MeasurableSet {p : W × grassmannian ℝ E k | ‖(p.1 : E) - x‖ < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p ↦ by positivity) hint,
    EventuallyEq, ae_restrict_iff' hmeas] at hzero
  filter_upwards [hzero] with p hp hpρ
  by_cases hx : (p.1 : E) - x = 0
  · simp [hx]
  · have := (mul_eq_zero.1 (hp hpρ)).resolve_left (zpow_ne_zero _ (norm_ne_zero_iff.2 hx))
    exact (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))).symm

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
