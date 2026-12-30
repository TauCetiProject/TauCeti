/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.InformationTheory.FDivergence.MixtureFun
import Mathlib.Tactic.FieldSimp

/-!
# Worked examples: slopes at infinity and mixture functions

These examples compute the slope at infinity of the functions of three classical divergences. It is
the weight that the divergence gives to the part of the first measure singular to the second one.

* For total variation, `|1 - x|` has slope `1`, and its mixture function is `|1 - 2 p|` on `[0, 1]`.
* For the Kullback–Leibler divergence, `x * log x + 1 - x` has slope `∞`: the divergence of `μ` from
  `ν` is infinite if `μ` is not absolutely continuous.
* For the squared Hellinger distance, `(√x - 1) ^ 2` has slope `1`.

Each function has the value `∞` at `∞`, its limit there, so that it is continuous on `[0, ∞]`. The
slope at infinity does not depend on this value.
-/

public section

open Filter InformationTheory Set
open scoped ENNReal Topology

namespace TauCeti.MixtureFunExamples

/-! ### Total variation -/

/-- The function `x ↦ |1 - x|` of total variation, with the value `∞` at `∞`. -/
noncomputable def absFun (x : ℝ≥0∞) : ℝ≥0∞ :=
  if x = ∞ then ∞ else ENNReal.ofReal |1 - x.toReal|

/-- At a finite point, `absFun` is given by its formula. -/
theorem absFun_ofReal {x : ℝ} (hx : 0 ≤ x) :
    absFun (ENNReal.ofReal x) = ENNReal.ofReal |1 - x| := by
  simp [absFun, ENNReal.toReal_ofReal hx]

theorem derivAtTop_absFun : derivAtTop absFun = 1 := by
  have h : recessionConstant (fun x ↦ |1 - x|) = ((1 : ℝ) : EReal) := by
    refine recessionConstant_eq_of_tendsto
      ((tendsto_sub_div_sub_atTop_iff (c := 0) (a := 1)).1 (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_gt_atTop 1] with s hs
    rw [sub_zero, abs_sub_comm, abs_of_pos (sub_pos.2 hs), div_self (sub_pos.2 hs).ne']
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := fun x ↦ |1 - x|), h]
  · rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one]
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact absFun_ofReal hx

/-- The mixture function of `x ↦ |1 - x|` is `p ↦ |1 - 2 p|` on `[0, 1]`. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mixtureFun absFun (ENNReal.ofReal p) = ENNReal.ofReal |1 - 2 * p| := by
  rcases hp1.eq_or_lt with rfl | hp
  · norm_num [derivAtTop_absFun]
  have hq : 0 < 1 - p := sub_pos.2 hp
  rw [mixtureFun_of_add_eq_one (q := ENNReal.ofReal (1 - p))
      (by rw [← ENNReal.ofReal_add hp0 hq.le, add_sub_cancel, ENNReal.ofReal_one])
      (ENNReal.ofReal_pos.2 hq).ne', ← ENNReal.ofReal_div_of_pos hq,
    absFun_ofReal (div_nonneg hp0 hq.le), ← ENNReal.ofReal_mul hq.le]
  nth_rw 1 [← abs_of_pos hq]
  rw [← abs_mul]
  congr 2
  field_simp
  ring

/-! ### The Kullback–Leibler divergence -/

example : derivAtTop (fun x ↦ if x = ∞ then ∞ else ENNReal.ofReal (klFun x.toReal)) = ∞ := by
  have h : recessionConstant klFun = ⊤ := by
    refine recessionConstant_eq_of_tendsto
      ((tendsto_sub_div_sub_atTop_iff (c := 1) (a := 0)).1 ?_)
    refine (EReal.tendsto_coe_atTop.comp
      (tendsto_atTop_add_const_right atTop (-1) Real.tendsto_log_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [Function.comp_apply, klFun_apply]
    congr 1
    field_simp
    ring
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := klFun), h, EReal.toENNReal_top]
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp [ENNReal.toReal_ofReal hx]

/-! ### The squared Hellinger distance -/

example :
    derivAtTop (fun x ↦ if x = ∞ then ∞ else ENNReal.ofReal ((√x.toReal - 1) ^ 2)) = 1 := by
  have h : recessionConstant (fun x ↦ (√x - 1) ^ 2) = ((1 : ℝ) : EReal) := by
    refine recessionConstant_eq_of_tendsto (EReal.tendsto_coe.2 ?_)
    have hlim : Tendsto (fun s : ℝ ↦ (1 - (√s)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_sub 1).pow 2
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h0 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    nth_rw 3 [← Real.sq_sqrt hs.le]
    field_simp
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := fun x ↦ (√x - 1) ^ 2), h]
  · rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one]
  · filter_upwards [eventually_ge_atTop 0] with x hx
    simp [ENNReal.toReal_ofReal hx]

end TauCeti.MixtureFunExamples
