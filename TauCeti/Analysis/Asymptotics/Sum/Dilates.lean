/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power decay of sums of dilates

If `f(x) = O(x^r)` as `x → ∞`, then a sum of dilates `∑ᵢ cᵢ f(x aᵢ)` is again `O(x^r)`, provided
that the dilation parameters `aᵢ` are bounded below by a positive constant and `∑ᵢ ‖cᵢ‖ aᵢ^r`
converges. For `aₙ = n` and `r < -1` this covers `∑ f(n x)` and its alternating variant.

## Main results

* `Asymptotics.IsBigO.tsum_smul_comp_mul_right`: the bound for a sum of dilates.
-/

public section

open Filter

/-- If `f(x) = O(x^r)` as `x → ∞`, the dilation parameters `a i` are bounded below by `δ > 0`, and
`∑ ‖c i‖ (a i)^r` converges, then `∑ c i • f(x a i) = O(x^r)` as `x → ∞`. -/
theorem Asymptotics.IsBigO.tsum_smul_comp_mul_right {ι 𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℝ → E} {r δ : ℝ} {a : ι → ℝ} {c : ι → 𝕜}
    (hf : f =O[atTop] fun x : ℝ ↦ x ^ r) (hδ : 0 < δ) (ha : ∀ i, δ ≤ a i)
    (hc : Summable fun i ↦ ‖c i‖ * a i ^ r) :
    (fun x : ℝ ↦ ∑' i, c i • f (x * a i)) =O[atTop] fun x : ℝ ↦ x ^ r := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  refine .of_bound (C * ∑' i, ‖c i‖ * a i ^ r) ?_
  filter_upwards [eventually_ge_atTop (T / δ), eventually_gt_atTop 0] with x hx hx₀
  rw [Real.norm_of_nonneg (by positivity), mul_right_comm]
  refine tsum_of_norm_bounded (hc.hasSum.mul_left (C * x ^ r)) fun i ↦ ?_
  have hai : 0 < a i := hδ.trans_le (ha i)
  have hle : T ≤ x * a i := ((div_le_iff₀ hδ).mp hx).trans (by gcongr; exact ha i)
  calc ‖c i • f (x * a i)‖ ≤ ‖c i‖ * ‖f (x * a i)‖ := norm_smul_le _ _
    _ ≤ ‖c i‖ * (C * ‖(x * a i) ^ r‖) := by gcongr; exact hT _ hle
    _ = C * x ^ r * (‖c i‖ * a i ^ r) := by
      rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow hx₀.le hai.le]
      ring
