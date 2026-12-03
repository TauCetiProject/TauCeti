/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Schur functions on the unit disc

`IsSchurFunction` describes holomorphic functions from the open unit disc to the closed unit disc.
We prove `IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one` using
`Complex.eq_const_of_exists_max` and `norm_iteratedDeriv_le_of_isSchurFunction` using
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` on smaller concentric discs.
-/

public section

open Filter Metric Set
open scoped Topology

namespace TauCeti

/-- A complex function is a Schur function if it is holomorphic on `ball 0 1` and maps that disc
into `closedBall 0 1`; see Simon, *OPUC on one foot*, (2.5). -/
structure IsSchurFunction (f : ℂ → ℂ) : Prop where
  /-- A Schur function is holomorphic on the open unit disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- A Schur function maps the open unit disc into `closedBall 0 1`. -/
  mapsTo : MapsTo f (ball 0 1) (closedBall 0 1)

/-- A Schur function with `‖f 0‖ = 1` is constant on the open unit disc. -/
theorem IsSchurFunction.norm_apply_le_one {f : ℂ → ℂ} (hf : IsSchurFunction f) {z : ℂ}
    (hz : z ∈ ball 0 1) : ‖f z‖ ≤ 1 := by
  exact mem_closedBall_zero_iff.mp (hf.mapsTo hz)

theorem IsSchurFunction.eqOn_const_of_norm_apply_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (h₀ : ‖f 0‖ = 1) :
    EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  have hmem : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := by
    refine isMaxOn_iff.mpr fun z hz ↦ ?_
    simpa only [Function.comp_apply, h₀] using hf.norm_apply_le_one hz
  exact Complex.eq_const_of_exists_max hf.differentiableOn hmem hmax

/-- The norm of the `n`-th derivative of a Schur function at zero is at most `n.factorial`. -/
theorem norm_iteratedDeriv_le_of_isSchurFunction {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  have hlim : Tendsto (fun r : ℝ ↦ ‖iteratedDeriv n f 0‖ * r ^ n)
      (𝓝[<] (1 : ℝ)) (𝓝 ‖iteratedDeriv n f 0‖) := by
    have hcont : Continuous (fun r : ℝ ↦ ‖iteratedDeriv n f 0‖ * r ^ n) := by fun_prop
    simpa only [one_pow, mul_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hd : DiffContOnCl ℂ f (ball 0 r) :=
    hf.differentiableOn.diffContOnCl_ball (closedBall_subset_ball hr.2)
  have hbound (z : ℂ) (hz : z ∈ sphere 0 r) : ‖f z‖ ≤ 1 :=
    hf.norm_apply_le_one (sphere_subset_ball hr.2 hz)
  have hCauchy : ‖iteratedDeriv n f 0‖ ≤ n.factorial * 1 / r ^ n :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1 hd hbound
  simpa only [mul_one] using (le_div_iff₀ (pow_pos hr.1 n)).mp hCauchy

end TauCeti
