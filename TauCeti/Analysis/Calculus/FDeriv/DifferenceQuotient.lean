/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sequential difference quotients

For a function `f` from a real normed space to a real normed space, a point `x` and a direction
`v`, the difference quotients `(n + 1) • (f (x + v / (n + 1)) - f x)`, `n : ℕ`, sample the
directional derivative of `f` at `x` along the sequence of steps `1 / (n + 1)`. Being a countable
family, they keep measurability in parameters: a limit of them is measurable where a derivative need
not obviously be.

## Main results

* `DifferentiableAt.tendsto_natCast_add_one_smul_sub`: at a point of differentiability the
  difference quotients converge to `Df(x) v`, by Mathlib's `HasFDerivAt.lim`.
* `LipschitzOnWith.norm_le_of_tendsto_natCast_add_one_smul_sub`: a limit of the difference
  quotients along `v` of a function `L`-Lipschitz near `x` has norm at most `L ‖v‖`.
-/

public section

open Filter
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {x : E}

/-- At a point of differentiability of `f`, the difference quotients
`(n + 1) • (f (x + v / (n + 1)) - f x)` converge to `Df(x) v`. -/
theorem DifferentiableAt.tendsto_natCast_add_one_smul_sub (hf : DifferentiableAt ℝ f x) (v : E) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 (fderiv ℝ f x v)) := by
  have hc : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) + 1‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr' (.of_forall fun n ↦
      (Real.norm_of_nonneg (by positivity)).symm)
  exact hf.hasFDerivAt.lim v hc

/-- A limit of the difference quotients `(n + 1) • (f (x + v / (n + 1)) - f x)` along a vector
`v`, of a function `f` that is `L`-Lipschitz on a neighbourhood `s` of `x`, has norm at most
`L ‖v‖`. -/
theorem LipschitzOnWith.norm_le_of_tendsto_natCast_add_one_smul_sub {L : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith L f s) (hs : s ∈ 𝓝 x) {v : E} {c : F}
    (hc : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 c)) :
    ‖c‖ ≤ L * ‖v‖ := by
  have hshift : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
  refine le_of_tendsto hc.norm ((hshift.eventually_mem hs).mono fun n hn ↦ ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : ‖f (x + ((n : ℝ) + 1)⁻¹ • v) - f x‖ ≤ L * (((n : ℝ) + 1)⁻¹ * ‖v‖) := by
    simpa [dist_eq_norm, norm_smul, abs_of_pos hn1] using
      hf.dist_le_mul _ hn x (mem_of_mem_nhds hs)
  rw [norm_smul, Real.norm_of_nonneg hn1.le]
  calc ((n : ℝ) + 1) * ‖f (x + ((n : ℝ) + 1)⁻¹ • v) - f x‖
      ≤ ((n : ℝ) + 1) * (L * (((n : ℝ) + 1)⁻¹ * ‖v‖)) := by gcongr
    _ = L * ‖v‖ := by field_simp
