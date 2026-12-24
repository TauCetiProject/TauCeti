/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The hyperbolic tangent of an extended real number

The hyperbolic tangent `Real.tanh` has the limits `±1` at `±∞`, so it extends to a continuous,
strictly increasing and odd function `EReal.tanh : EReal → ℝ` with values in `[-1, 1]`. It takes
the values `1` and `-1` only at `⊤` and `⊥`. Unlike `EReal.toReal` it is continuous and injective,
so it turns extended real parameters, such as time separations which may be infinite, into real
coordinates.

## Main definitions

* `EReal.tanh`: the hyperbolic tangent, with `tanh ⊤ = 1` and `tanh ⊥ = -1`.

## Main results

* `EReal.tanh_strictMono`, `EReal.continuous_tanh`, `EReal.tanh_neg`: it is strictly increasing,
  continuous and odd.
* `EReal.tanh_lt_tanh_iff`, `EReal.tanh_le_tanh_iff`, `EReal.tanh_inj`: it preserves and reflects
  the order, and its sign is that of its argument (`EReal.tanh_pos_iff` and its variants).
* `EReal.abs_tanh_le_one`, `EReal.tanh_eq_one_iff`, `EReal.tanh_eq_neg_one_iff`: its values lie in
  `[-1, 1]`, and the endpoints are the values at `⊤` and `⊥`.
-/

public section

open Filter Topology

namespace EReal

/-- The **hyperbolic tangent** of an extended real number, with `tanh ⊤ = 1` and `tanh ⊥ = -1`. -/
noncomputable def tanh (d : EReal) : ℝ := EReal.rec (-1) Real.tanh 1 d

@[simp]
theorem tanh_bot : tanh ⊥ = -1 :=
  (rfl)

@[simp]
theorem tanh_top : tanh ⊤ = 1 :=
  (rfl)

@[simp]
theorem tanh_coe (x : ℝ) : tanh x = Real.tanh x :=
  (rfl)

@[simp]
theorem tanh_zero : tanh 0 = 0 := by
  rw [← coe_zero, tanh_coe, Real.tanh_zero]

@[simp]
theorem tanh_neg (d : EReal) : tanh (-d) = -tanh d := by
  induction d using EReal.rec with
  | bot => simp
  | top => simp
  | coe x => rw [← coe_neg, tanh_coe, tanh_coe, Real.tanh_neg]

theorem tanh_strictMono : StrictMono tanh := by
  intro d e h
  induction d using EReal.rec with
  | top => exact absurd h not_top_lt
  | bot =>
    induction e using EReal.rec with
    | bot => exact absurd h (lt_irrefl _)
    | top => norm_num
    | coe y => simpa using Real.neg_one_lt_tanh y
  | coe x =>
    induction e using EReal.rec with
    | bot => exact absurd h not_lt_bot
    | top => simpa using Real.tanh_lt_one x
    | coe y => simpa using Real.tanh_strictMono (EReal.coe_lt_coe_iff.1 h)

theorem tanh_le_one (d : EReal) : tanh d ≤ 1 :=
  tanh_top ▸ tanh_strictMono.monotone le_top

theorem neg_one_le_tanh (d : EReal) : -1 ≤ tanh d :=
  tanh_bot ▸ tanh_strictMono.monotone bot_le

theorem abs_tanh_le_one (d : EReal) : |tanh d| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_tanh d, tanh_le_one d⟩

@[simp]
theorem tanh_eq_one_iff {d : EReal} : tanh d = 1 ↔ d = ⊤ := by
  rw [← tanh_top, tanh_strictMono.injective.eq_iff]

@[simp]
theorem tanh_eq_neg_one_iff {d : EReal} : tanh d = -1 ↔ d = ⊥ := by
  rw [← tanh_bot, tanh_strictMono.injective.eq_iff]

section Order

variable {d e : EReal}

@[simp]
theorem tanh_lt_tanh_iff : tanh d < tanh e ↔ d < e :=
  tanh_strictMono.lt_iff_lt

@[simp]
theorem tanh_le_tanh_iff : tanh d ≤ tanh e ↔ d ≤ e :=
  tanh_strictMono.le_iff_le

@[simp]
theorem tanh_inj : tanh d = tanh e ↔ d = e :=
  tanh_strictMono.injective.eq_iff

@[simp]
theorem tanh_eq_zero_iff : tanh d = 0 ↔ d = 0 := by
  rw [← tanh_zero, tanh_inj]

@[simp]
theorem tanh_pos_iff : 0 < tanh d ↔ 0 < d := by
  rw [← tanh_zero, tanh_lt_tanh_iff]

@[simp]
theorem tanh_nonneg_iff : 0 ≤ tanh d ↔ 0 ≤ d := by
  rw [← tanh_zero, tanh_le_tanh_iff]

@[simp]
theorem tanh_neg_iff : tanh d < 0 ↔ d < 0 := by
  rw [← tanh_zero, tanh_lt_tanh_iff]

@[simp]
theorem tanh_nonpos_iff : tanh d ≤ 0 ↔ d ≤ 0 := by
  rw [← tanh_zero, tanh_le_tanh_iff]

end Order

@[fun_prop]
theorem continuous_tanh : Continuous tanh := by
  refine continuous_iff_continuousAt.2 fun d ↦ ?_
  induction d using EReal.rec with
  | coe x =>
    rw [ContinuousAt, nhds_coe, tendsto_map'_iff]
    exact Real.continuous_tanh.continuousAt
  | top =>
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ .of_forall fun e ↦ (tanh_le_one e).trans_lt
      ha⟩
    obtain ⟨x, hx⟩ := (Real.tendsto_tanh_atTop.eventually_const_lt ha).exists
    filter_upwards [lt_mem_nhds (coe_lt_top x)] with e he
    exact hx.trans (tanh_strictMono he)
  | bot =>
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun e ↦ ha.trans_le (neg_one_le_tanh e),
      fun a ha ↦ ?_⟩
    obtain ⟨x, hx⟩ := (Real.tendsto_tanh_atBot.eventually_lt_const ha).exists
    filter_upwards [gt_mem_nhds (bot_lt_coe x)] with e he
    exact (tanh_strictMono he).trans hx

end EReal
