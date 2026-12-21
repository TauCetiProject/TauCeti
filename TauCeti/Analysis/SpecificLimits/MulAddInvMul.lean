/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real

/-!
# Reweighting two nonnegative terms by `r` and `r⁻¹`

If the weights `rᵢ` tend to `1` and the sums `aᵢ + bᵢ` of nonnegative terms tend to `L`, then the
reweighted sums `rᵢ aᵢ + rᵢ⁻¹ bᵢ` tend to `L` as well. The error is at most
`(|rᵢ - 1| + |rᵢ⁻¹ - 1|)(aᵢ + bᵢ)`. This is the form in which an expression such as
`s ψ² + ψ'² / s` is compared at two asymptotically equivalent scales `s`.

## Main results

* `TauCeti.tendsto_mul_add_inv_mul`: if `rᵢ → 1` and `aᵢ + bᵢ → L` with `aᵢ, bᵢ ≥ 0`, then
  `rᵢ aᵢ + rᵢ⁻¹ bᵢ → L`.
-/

public section

open Filter Topology

namespace TauCeti

/-- If `rᵢ → 1` and `aᵢ + bᵢ → L` with `aᵢ, bᵢ` eventually nonnegative, then
`rᵢ aᵢ + rᵢ⁻¹ bᵢ → L`. -/
theorem tendsto_mul_add_inv_mul {α : Type*} {l : Filter α} {r a b : α → ℝ} {L : ℝ}
    (hr : Tendsto r l (𝓝 1)) (ha : ∀ᶠ i in l, 0 ≤ a i) (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hab : Tendsto (fun i ↦ a i + b i) l (𝓝 L)) :
    Tendsto (fun i ↦ r i * a i + (r i)⁻¹ * b i) l (𝓝 L) := by
  have hr' : Tendsto (fun i ↦ (r i)⁻¹) l (𝓝 1) := by
    simpa using hr.inv₀ one_ne_zero
  have hε : Tendsto (fun i ↦ (|r i - 1| + |(r i)⁻¹ - 1|) * (a i + b i)) l (𝓝 0) := by
    have := ((hr.sub_const 1).abs.add (hr'.sub_const 1).abs).mul hab
    rwa [sub_self, abs_zero, add_zero, zero_mul] at this
  have hdiff : Tendsto (fun i ↦ r i * a i + (r i)⁻¹ * b i - (a i + b i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hε
    filter_upwards [ha, hb] with i hai hbi
    rw [Real.norm_eq_abs]
    calc |r i * a i + (r i)⁻¹ * b i - (a i + b i)| =
          |(r i - 1) * a i + ((r i)⁻¹ - 1) * b i| := by
          congr 1
          ring
      _ ≤ |r i - 1| * a i + |(r i)⁻¹ - 1| * b i := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hai, abs_of_nonneg hbi]
      _ ≤ _ := by nlinarith [abs_nonneg (r i - 1), abs_nonneg ((r i)⁻¹ - 1)]
  simpa using hdiff.add hab

end TauCeti
