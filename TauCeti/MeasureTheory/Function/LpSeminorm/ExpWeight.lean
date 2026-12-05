/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# `Lᵖ` functions with an exponential weight bounded below

For a weight `w` bounded below, multiplying by `exp w` can only make a function larger, up to the
constant `exp (inf w)`. So a weighted `Lᵖ` condition `exp w • f ∈ Lᵖ` is at least as strong as
`f ∈ Lᵖ`, and it forces every limit of `f` along a filter of sets of infinite measure to vanish.

## Main results

* `TauCeti.memLp_of_memLp_exp_smul`: if `w` is bounded below and `exp w • f ∈ Lᵖ`, then
  `f ∈ Lᵖ`.
* `TauCeti.eq_zero_of_tendsto_of_memLp_exp_smul`: if `w` is bounded below, `exp w • f ∈ Lᵖ` for
  `0 < p < ∞`, and `f` converges along a filter all of whose sets have infinite measure, then the
  limit is `0`. No measurability of `f` is needed.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {w : α → ℝ} {f : α → F}

/-- **A weight bounded below only improves integrability.** If `w` is bounded below and
`exp w • f` is in `Lᵖ`, so is `f`. -/
theorem memLp_of_memLp_exp_smul (hbdd : BddBelow (range w)) (hf : AEStronglyMeasurable f μ)
    (hexp : MemLp (fun x ↦ Real.exp (w x) • f x) p μ) : MemLp f p μ := by
  obtain ⟨m, hm⟩ := hbdd
  refine hexp.of_le_mul (c := Real.exp (-m)) hf (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
  have hmx : m ≤ w x := hm ⟨x, rfl⟩
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith))

/-- **Limits of weighted `Lᵖ` functions vanish.** Let `w` be a weight bounded below and `f` a
function with `exp w • f` in `Lᵖ`, for `0 < p < ∞`. If `f` converges along a filter `l` all of
whose sets have infinite measure, such as `atTop` or `atBot` on `ℝ`, its limit is `0`. -/
theorem eq_zero_of_tendsto_of_memLp_exp_smul (hbdd : BddBelow (range w))
    (hf : MemLp (fun x ↦ Real.exp (w x) • f x) p μ) (hp0 : p ≠ 0) (hp : p ≠ ∞) {l : Filter α}
    (hl : ∀ S ∈ l, μ S = ∞) {L : F} (hfL : Tendsto f l (𝓝 L)) : L = 0 := by
  -- Otherwise `‖exp w • f‖ ^ p > (exp m ‖L‖ / 2) ^ p` on a set of `l`, for a lower bound `m` of
  -- `w`, which is not integrable.
  obtain ⟨m, hm⟩ := hbdd
  by_contra hL
  have hL2 : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.2 hL)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hS : {x | (Real.exp m * (‖L‖ / 2)) ^ p.toReal < ‖Real.exp (w x) • f x‖ ^ p.toReal} ∈ l := by
    filter_upwards [(tendsto_order.1 hfL.norm).1 _ (half_lt_self (norm_pos_iff.2 hL))] with x hx
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.rpow_lt_rpow (by positivity)
      (mul_lt_mul' (Real.exp_le_exp.2 (hm ⟨x, rfl⟩)) hx hL2.le (Real.exp_pos _)) hp'
  exact ((hf.integrable_norm_rpow hp0 hp).measure_gt_lt_top (by positivity)).ne (hl _ hS)

end TauCeti
