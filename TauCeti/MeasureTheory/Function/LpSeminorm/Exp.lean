/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The exponential in `Lᵖ`

The function `exp t - 1` vanishes at `0` and is Lipschitz on every bounded interval, with
`|exp t - 1| ≤ exp M |t|` for `|t| ≤ M` (`TauCeti.abs_exp_sub_one_le_mul_exp_abs`). Hence
`exp f - 1` lies in `Lᵖ` whenever `f` does and `f` is essentially bounded
(`MeasureTheory.MemLp.exp_sub_one`). This is the form in which exponential nonlinearities,
such as the one in Taubes's reduced vortex equation, are first shown to be integrable once a
solution is known to be bounded.

For a weight `w` bounded below, multiplying by `exp w` can only make a function larger, up to the
constant `exp (inf w)`. So a weighted `Lᵖ` condition `exp w • f ∈ Lᵖ` is at least as strong as
`f ∈ Lᵖ`, and it forces every limit of `f` along a filter of sets of infinite measure to vanish.

## Main results

* `MeasureTheory.MemLp.exp_sub_one`: if `f ∈ Lᵖ` and `|f| ≤ M` almost everywhere, then
  `exp f - 1 ∈ Lᵖ`.
* `MeasureTheory.MemLp.isFiniteMeasure_of_integrable_exp_mul`: if `f ∈ Lᵖ`, `p ≠ 0`, and
  `exp (t f)` is integrable for some real `t`, then the measure is finite.
* `TauCeti.memLp_of_memLp_exp_smul`: if `w` is bounded below and `exp w • f ∈ Lᵖ`, then
  `f ∈ Lᵖ`.
* `TauCeti.eq_zero_of_tendsto_of_memLp_exp_smul`: if `w` is bounded below, `exp w • f ∈ Lᵖ` for
  `0 < p < ∞`, and `f` converges along a filter all of whose sets have infinite measure, then the
  limit is `0`. No measurability of `f` is needed.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ENNReal} {f : α → ℝ}

/-- If `f ∈ Lᵖ` and `|f| ≤ M` almost everywhere, then `exp f - 1 ∈ Lᵖ`, since
`|exp f - 1| ≤ exp M |f|`. -/
theorem MemLp.exp_sub_one (hf : MemLp f p μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |f x| ≤ M) :
    MemLp (fun x ↦ Real.exp (f x) - 1) p μ := by
  refine (hf.const_mul (Real.exp M)).of_le
    ((Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable).sub
      aestronglyMeasurable_const) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos M), mul_comm]
  exact (TauCeti.abs_exp_sub_one_le_mul_exp_abs (f x)).trans (by gcongr)

/-- If `f ∈ Lᵖ` for some `p ≠ 0` and `exp (t f)` is integrable for some real `t`, then the measure
is finite. -/
theorem MemLp.isFiniteMeasure_of_integrable_exp_mul {t : ℝ} (hf : MemLp f p μ) (hp : p ≠ 0)
    (hexp : Integrable (fun x ↦ Real.exp (t * f x)) μ) : IsFiniteMeasure μ where
  -- Outside a set of finite measure `|f|` is bounded, so the exponential is bounded below.
  measure_univ_lt_top := by
    obtain ⟨C, hC⟩ : ∃ C : ℝ, μ {x | C < ‖f x‖} < ⊤ := by
      rcases eq_or_ne p ⊤ with rfl | hp'
      · exact ⟨lpNorm f ⊤ μ, (measure_eq_zero_iff_ae_notMem.2 <|
          (ae_le_lpNorm_exponent_top hf).mono fun _ ↦ not_lt.2).trans_lt ENNReal.zero_lt_top⟩
      · refine ⟨1, (measure_mono fun x hx ↦ ?_).trans_lt (hf.meas_ge_lt_top hp hp' one_ne_zero)⟩
        exact NNReal.coe_le_coe.1 (mem_ofPred.1 hx).le
    refine (measure_mono fun x _ ↦ ?_).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨hC, hexp.measure_norm_ge_lt_top (Real.exp_pos (-(|t| * C)))⟩))
    rcases lt_or_ge C ‖f x‖ with h | h
    · exact .inl h
    · refine .inr ((Real.exp_le_exp.2 (neg_le_of_abs_le ?_)).trans (Real.le_norm_self _))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg t)

end MeasureTheory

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
