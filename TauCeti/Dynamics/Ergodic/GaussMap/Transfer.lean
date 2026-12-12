/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transfer operators for the Gauss map

The Lebesgue density transfer sums the inverse branches with their absolute Jacobians.
Multiplying the input and output by `1 + x` gives the normalized operator, whose weights
telescope to one. The branch indexed by `n` corresponds to the positive digit `n + 1`.

## Reference

Peng Sun, *A Generalization of Gauss-Kuzmin-Lévy Theorem*, Theorem 2, at p = 1.
-/

@[expose] public section

open Set Filter Topology

namespace TauCeti

/-- The transfer operator for densities with respect to Lebesgue measure. -/
noncomputable def gaussDensityTransfer (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, f (1 / (n + 1 + x)) / (n + 1 + x)^2

namespace Gauss

/-- Inverse branch corresponding to the positive digit `n + 1`. -/
noncomputable def v (n : ℕ) (x : ℝ) : ℝ := 1 / (n + 1 + x)

/-- Probability of selecting inverse branch `n` under the normalized transfer. -/
noncomputable def w (n : ℕ) (x : ℝ) : ℝ :=
  (1 + x) / ((n + 1 + x) * (n + 2 + x))

end Gauss

/-- Normalized transfer, acting by a weighted average over inverse branches on the unit interval. -/
noncomputable def normalizedGaussTransfer (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, Gauss.w n x * g (Gauss.v n x)

end TauCeti

namespace TauCeti.Gauss

/-- Every inverse branch maps the closed unit interval into itself. -/
theorem v_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : v n x ∈ Icc 0 1 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hp : 0 < (n : ℝ) + 1 + x := by linarith only [hn, hx.1]
  exact ⟨one_div_nonneg.mpr hp.le, (div_le_iff₀ hp).mpr (by linarith only [hn, hx.1])⟩

/-- The normalized branch weights are nonnegative on the unit interval. -/
theorem w_nonneg (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ w n x := by
  have hx' := hx.1
  unfold w
  positivity

/-- Exact mass of the first `N` branches, including the empty prefix. -/
theorem sum_range_w (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∑ n ∈ Finset.range N, w n x = 1 - (1+x)/((N : ℝ)+1+x) := by
  have hx' := hx.1
  induction N with
  | zero =>
    simp [show 1+x ≠ 0 by linarith]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, w, Nat.cast_succ]
    rw [show (N : ℝ)+1+1+x = N+2+x by ring]
    have h₁ : (N : ℝ)+1+x ≠ 0 := by positivity
    have h₂ : (N : ℝ)+2+x ≠ 0 := by positivity
    field_simp
    ring

/-- The normalized weights give a probability distribution over the branches. -/
theorem hasSum_w {x : ℝ} (hx : x ∈ Icc 0 1) : HasSum (fun n ↦ w n x) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ w_nonneg n hx) 1).mpr
  simp_rw [sum_range_w _ hx]
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ)+1+x) atTop atTop :=
    tendsto_atTop_add_const_right _ x
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := 1+x)).div_atTop hden)

/-- A continuous observable on the interval has absolutely summable weighted branch values. -/
theorem summable_w_mul_comp {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) : Summable (fun n ↦ w n x * g (v n x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Summable.of_norm_bounded ((hasSum_w hx).summable.mul_right C) fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (w_nonneg n hx)]
  exact mul_le_mul_of_nonneg_left (hC _ (v_mem_Icc n hx)) (w_nonneg n hx)

/-- The contribution of a single inverse branch to the Lebesgue density transfer. -/
noncomputable def branch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  f (v n x) / ((n : ℝ)+1+x)^2

/-- A summable majorant independent of the point in the unit interval. -/
theorem branch_bound {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, ‖branch f n x‖ ≤ B n := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hs : Summable (fun n : ℕ ↦ 1/((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine ⟨_, hs.mul_left C, ?_⟩
  intro n x hx
  have hx0 := hx.1
  simp only [branch, norm_div, Real.norm_of_nonneg (sq_nonneg _), mul_one_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hx0) 2)).trans
      (div_le_div_of_nonneg_right (hC _ (v_mem_Icc n hx)) (by positivity))

/-- Each inverse branch contribution is continuous on the closed interval. -/
theorem continuousOn_branch {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (n : ℕ) :
    ContinuousOn (branch f n) (Icc 0 1) := by
  have h (x : ℝ) (hx : x ∈ Icc 0 1) : (n : ℝ) + 1 + x ≠ 0 := by
    have := hx.1
    positivity
  have hv : ContinuousOn (v n) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) h
  exact (hf.comp hv (fun _ hx ↦ v_mem_Icc n hx)).div
    ((continuousOn_const.add continuousOn_id).pow 2) (fun x hx ↦ pow_ne_zero 2 (h x hx))

/-- The density transfer series converges on the closed interval. -/
theorem summable_branch {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc 0 1) : Summable (fun n ↦ branch f n x) := by
  obtain ⟨B, hB, h⟩ := branch_bound hf
  exact Summable.of_norm_bounded hB (fun n ↦ h n x hx)

/-- The density transfer preserves continuity on the closed unit interval. -/
theorem density_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (gaussDensityTransfer f) (Icc 0 1) := by
  obtain ⟨B, hB, h⟩ := branch_bound hf
  exact continuousOn_tsum (continuousOn_branch hf) hB h

/-- Multiplication by `1 + x` intertwines the two transfer operators. -/
theorem transfer_conjugate (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    normalizedGaussTransfer (fun t ↦ (1+t)*f t) x = (1+x)*gaussDensityTransfer f x := by
  unfold normalizedGaussTransfer gaussDensityTransfer
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hx0 := hx.1
  unfold w v
  have h₁ : (n : ℝ)+1+x ≠ 0 := by positivity
  have h₂ : (n : ℝ)+2+x ≠ 0 := by positivity
  field_simp
  ring

end TauCeti.Gauss
