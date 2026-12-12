/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# `Lᵖ` functions on short intervals

A function `f ∈ Lᵖ(μ)` with `1 ≤ p < ∞` has uniformly small `Lᵖ` seminorm on sets of small
measure (`MeasureTheory.MemLp.eLpNorm_indicator_le`). For a measure `μ ≤ volume` on `ℝ`, such as
Lebesgue measure restricted to an interval, this file records the form of this fact used for
equations in time: the seminorm of `f` on every interval of length at most some `δ > 0` is at most
`ε` (`MeasureTheory.MemLp.exists_pos_eLpNorm_indicator_le_of_subset_Icc`).

The `L¹` distance between the function `f = 𝟙_{(a, b)} c`, equal to `c` on the open interval
`(a, b)` and to `0` elsewhere, and its translate `f (· + t)` is computed exactly: for `a ≤ b` it is
`‖f (· + t) - f‖_{L¹} = 2 min |t| (b - a) ‖c‖`, and `0` if `b ≤ a`
(`TauCeti.eLpNorm_indicator_Ioo_comp_add_sub`). Dividing by `|t|`, the difference quotient
`t⁻¹ • (f (· + t) - f)` has `L¹` norm `2 min |t| (b - a) ‖c‖ / |t|`
(`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub`). This is at most `2 ‖c‖` for every `t`
(`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le`), with equality when
`0 < |t| ≤ b - a` (`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_of_abs_le`).
-/

public section

namespace MeasureTheory.MemLp

open Set
open scoped ENNReal

/-- **`Lᵖ` functions are small on short intervals.** Let `μ ≤ volume` be a measure on `ℝ` and
`f ∈ Lᵖ(μ)` with `1 ≤ p < ∞`. For every `ε > 0` there is `δ > 0` such that `‖1_s f‖_{Lᵖ(μ)} ≤ ε`
for every measurable subset `s` of an interval `[a, b]` with `b - a ≤ δ`. -/
theorem exists_pos_eLpNorm_indicator_le_of_subset_Icc {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} (hμ : μ ≤ volume) {f : ℝ → F} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s : Set ℝ⦄ ⦃a b : ℝ⦄, MeasurableSet s → s ⊆ Icc a b → b - a ≤ δ →
      eLpNorm (s.indicator f) p μ ≤ ε := by
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hf.eLpNorm_indicator_le hp hp' hε
  obtain ⟨δ, hδ, hδδ₀⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ₀
  refine ⟨δ, NNReal.coe_pos.2 (ENNReal.coe_pos.1 hδ), fun s a b hs hsab hab ↦
    hsmall s hs.nullMeasurableSet ((hμ s).trans ((measure_mono hsab).trans ?_))⟩
  rw [Real.volume_Icc]
  exact (ENNReal.ofReal_le_ofReal hab).trans (ENNReal.ofReal_coe_nnreal.trans_le hδδ₀.le)

end MeasureTheory.MemLp

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal

variable {F : Type*} [NormedAddCommGroup F] {a b : ℝ}

/-- The function equal to `c` on `(a, b)` and to `0` elsewhere differs from its translate by `t`
by `2 min |t| (b - a) ‖c‖` in `L¹` when `a ≤ b`. If `b ≤ a`, both functions vanish and the
right-hand side is `0`. -/
theorem eLpNorm_indicator_Ioo_comp_add_sub (c : F) (t : ℝ) :
    eLpNorm (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x) 1 volume =
      ‖c‖ₑ * ENNReal.ofReal (2 * min |t| (b - a)) := by
  have htr : (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
      (Ioo a b).indicator (fun _ => c) x) =
      (Ioo (a - t) (b - t)).indicator (fun _ => c) - (Ioo a b).indicator (fun _ => c) := by
    ext x
    simp only [Pi.sub_apply, indicator_apply, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]
  rw [htr, eLpNorm_indicator_sub_indicator _ nullMeasurableSet_Ioo nullMeasurableSet_Ioo,
    eLpNorm_indicator_const (nullMeasurableSet_Ioo.symmDiff nullMeasurableSet_Ioo) one_ne_zero
      ENNReal.one_ne_top, volume_Ioo_sub_sub_symmDiff_Ioo]
  simp

variable [NormedSpace ℝ F]

/-- The difference quotient `t⁻¹ • (f (· + t) - f)` of the function `f` equal to `c` on `(a, b)`
and to `0` elsewhere has `L¹` norm `2 min |t| (b - a) ‖c‖ / |t|` when `a ≤ b`, and `0` if `b ≤ a`
or `t = 0`. -/
theorem eLpNorm_inv_smul_indicator_Ioo_comp_add_sub (c : F) (t : ℝ) :
    eLpNorm (fun x => t⁻¹ • ((Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x)) 1 volume =
      ‖c‖ₑ * ENNReal.ofReal (2 * min |t| (b - a) / |t|) := by
  refine (eLpNorm_const_smul t⁻¹ (fun x => (Ioo a b).indicator (fun _ => c) (x + t) -
      (Ioo a b).indicator (fun _ => c) x) 1 volume).trans ?_
  simp only [eLpNorm_indicator_Ioo_comp_add_sub, ← ofReal_norm, ← ENNReal.ofReal_mul, norm_nonneg,
    norm_inv, Real.norm_eq_abs, inv_nonneg, abs_nonneg]
  ring_nf

/-- **The difference quotients of an interval indicator are bounded in `L¹`.** The function `f`
equal to `c` on `(a, b)` and to `0` elsewhere satisfies `‖t⁻¹ • (f (· + t) - f)‖_{L¹} ≤ 2 ‖c‖` for
every real `t`, with equality when `0 < |t| ≤ b - a`
(`TauCeti.eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_of_abs_le`). -/
theorem eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_le (c : F) (t : ℝ) :
    eLpNorm (fun x => t⁻¹ • ((Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x)) 1 volume ≤ 2 * ‖c‖ₑ := by
  rw [eLpNorm_inv_smul_indicator_Ioo_comp_add_sub, mul_comm (2 : ℝ≥0∞), ← ENNReal.ofReal_ofNat 2]
  gcongr
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [div_le_iff₀ (abs_pos.2 ht)]
  linarith [min_le_left |t| (b - a)]

/-- **The bound on the difference quotients of an interval indicator is attained.** If
`0 < |t| ≤ b - a`, the function `f` equal to `c` on `(a, b)` and to `0` elsewhere satisfies
`‖t⁻¹ • (f (· + t) - f)‖_{L¹} = 2 ‖c‖`. -/
theorem eLpNorm_inv_smul_indicator_Ioo_comp_add_sub_of_abs_le (c : F) {t : ℝ} (ht : t ≠ 0)
    (htab : |t| ≤ b - a) :
    eLpNorm (fun x => t⁻¹ • ((Ioo a b).indicator (fun _ => c) (x + t) -
        (Ioo a b).indicator (fun _ => c) x)) 1 volume = 2 * ‖c‖ₑ := by
  rw [eLpNorm_inv_smul_indicator_Ioo_comp_add_sub, min_eq_left htab,
    mul_div_cancel_right₀ _ (abs_ne_zero.2 ht), ENNReal.ofReal_ofNat, mul_comm]

end TauCeti
