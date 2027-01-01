/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.PSeries.Shifted

/-!
# Power decay of sums of dilates

If `f(x) = O(x^r)` as `x → ∞`, then a sum of dilates `∑ᵢ cᵢ f(x aᵢ)` is again `O(x^r)`, provided
that the dilation parameters `aᵢ` are bounded below by a positive constant and `∑ᵢ ‖cᵢ‖ aᵢ^r`
converges. For `aₙ = n` and `r < -1` this covers `∑ f(n x)` and its alternating variant.

## Main results

* `Asymptotics.IsBigO.tsum_smul_comp_mul_right`: the bound for a sum of dilates.
* `ContinuousOn.tsum_comp_nat_add_one_mul`: `∑ f((n + 1) x)` is continuous on `(0, ∞)` if `f` is
  and `f(x) = O(x^r)` as `x → ∞` with `r < -1`.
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

/-- A sum of positive dilates of a continuous function of growth `O(x^r)` is continuous
on the positive half-line if the dilations are bounded away from zero and their `r`-th
powers are summable. -/
theorem ContinuousOn.tsum_comp_mul_left {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} {r δ : ℝ} {a : ι → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    (h : f =O[atTop] fun x : ℝ ↦ x ^ r) (hδ : 0 < δ) (ha : ∀ i, δ ≤ a i)
    (hs : Summable fun i ↦ a i ^ r) :
    ContinuousOn (fun x : ℝ ↦ ∑' i, f (a i * x)) (Set.Ioi 0) := by
  intro x (hx : 0 < x)
  obtain ⟨u, hu, hux⟩ := exists_between hx
  have hsub : Set.Ici (δ * u) ⊆ Set.Ioi 0 := fun y hy ↦ (mul_pos hδ hu).trans_le hy
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_principal.mp
    (h.isBigO_principal_Ici_of_continuousOn (hf.mono hsub)
      (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hsub hy).ne')
      fun y hy ↦ (norm_pos_iff.mpr (Real.rpow_pos_of_pos (hsub hy) r).ne').ne')
  have hp : ContinuousOn (fun y : ℝ ↦ y ^ r) (Set.Icc u (x + 1)) :=
    continuousOn_id.rpow_const fun y hy ↦ Or.inl (hu.trans_le hy.1).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hai (i) := hδ.trans_le (ha i)
  have hcont (i) : ContinuousOn (fun y ↦ f (a i * y)) (Set.Icc u (x + 1)) :=
    hf.comp (by fun_prop) fun y hy ↦ mul_pos (hai i) (hu.trans_le hy.1)
  refine (continuousOn_tsum hcont ((hs.mul_right B).mul_left |C|) ?_).continuousAt
    (Icc_mem_nhds hux (by linarith)) |>.continuousWithinAt
  intro i y hy
  have hy₀ := hu.trans_le hy.1
  refine (hC (a i * y) (mul_le_mul (ha i) hy.1 hu.le (hai i).le)).trans ?_
  rw [Real.mul_rpow (hai i).le hy₀.le, norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (hai i).le r)]
  exact mul_le_mul (le_abs_self C)
    (mul_le_mul_of_nonneg_left (hB y hy) (Real.rpow_nonneg (hai i).le r))
    (mul_nonneg (Real.rpow_nonneg (hai i).le r) (norm_nonneg _)) (abs_nonneg C)

/-- If `f` is continuous on `(0, ∞)` and `f(x) = O(x^r)` as `x → ∞` with `r < -1`, then
`∑ f((n + 1) x)` is continuous on `(0, ∞)`. -/
theorem ContinuousOn.tsum_comp_nat_add_one_mul {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℝ → E} {r : ℝ} (hf : ContinuousOn f (Set.Ioi 0)) (h : f =O[atTop] fun x : ℝ ↦ x ^ r)
    (hr : r < -1) : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, f ((n + 1) * x)) (Set.Ioi 0) := by
  refine hf.tsum_comp_mul_left h one_pos (fun n : ℕ ↦ le_add_of_nonneg_left
    (Nat.cast_nonneg n)) ?_
  simpa using Real.summable_nat_add_rpow_iff (a := 1).mpr hr
