/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Topology.EMetricSpace.Weak
public import TauCeti.InformationTheory.FDivergence.MixtureFun
import Mathlib.Tactic.FieldSimp
import TauCeti.InformationTheory.Hellinger.Fun.Basic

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

/-- The function `x ↦ |1 - x|` of total variation, with the value `∞` at `∞`, is the extended
distance to `1`. At a finite point it is given by its formula. -/
theorem edist_one_ofReal {x : ℝ} (hx : 0 ≤ x) :
    edist 1 (ENNReal.ofReal x) = ENNReal.ofReal |1 - x| := by
  rw [← ENNReal.coe_one, ENNReal.ofReal, ENNReal.edist_coe, edist_dist, NNReal.dist_eq,
    NNReal.coe_one, Real.coe_toNNReal x hx]

theorem derivAtTop_edist_one : derivAtTop (edist 1) = 1 := by
  have h : recessionConstant (fun x ↦ |1 - x|) = ((1 : ℝ) : EReal) := by
    refine recessionConstant_eq_of_tendsto
      ((tendsto_sub_div_sub_atTop_iff (c := 0) (a := 1)).1 (tendsto_const_nhds.congr' ?_))
    filter_upwards [eventually_gt_atTop 1] with s hs
    rw [sub_zero, abs_sub_comm, abs_of_pos (sub_pos.2 hs), div_self (sub_pos.2 hs).ne']
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := fun x ↦ |1 - x|), h]
  · rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one]
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact edist_one_ofReal hx

/-- The mixture function of `x ↦ |1 - x|` is `p ↦ |1 - 2 p|` on `[0, 1]`. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mixtureFun (edist 1) (ENNReal.ofReal p) = ENNReal.ofReal |1 - 2 * p| := by
  rcases hp1.eq_or_lt with rfl | hp
  · norm_num [derivAtTop_edist_one]
  have hq : 0 < 1 - p := sub_pos.2 hp
  rw [mixtureFun_of_add_eq_one (q := ENNReal.ofReal (1 - p))
      (by rw [← ENNReal.ofReal_add hp0 hq.le, add_sub_cancel, ENNReal.ofReal_one])
      (ENNReal.ofReal_pos.2 hq).ne', ← ENNReal.ofReal_div_of_pos hq,
    edist_one_ofReal (div_nonneg hp0 hq.le), ← ENNReal.ofReal_mul hq.le]
  nth_rw 1 [← abs_of_pos hq]
  rw [← abs_mul]
  congr 2
  field_simp
  ring

/-! ### The Kullback–Leibler divergence -/

example : derivAtTop (fun x ↦ if x = ∞ then ∞ else ENNReal.ofReal (klFun x.toReal)) = ∞ := by
  have h : recessionConstant klFun = ⊤ :=
    tendsto_nhds_unique convexOn_klFun.tendsto_rightDeriv_recessionConstant
      (EReal.tendsto_coe_atTop.comp tendsto_rightDeriv_klFun_atTop)
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := klFun), h, EReal.toENNReal_top]
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp [ENNReal.toReal_ofReal hx]

/-! ### The squared Hellinger distance -/

example :
    derivAtTop (fun x ↦ if x = ∞ then ∞ else ENNReal.ofReal ((√x.toReal - 1) ^ 2)) = 1 := by
  have h : recessionConstant (fun x ↦ (√x - 1) ^ 2) = ((1 : ℝ) : EReal) := by
    refine recessionConstant_eq_of_tendsto (EReal.tendsto_coe.2 ?_)
    have hlim := tendsto_hellingerFun_div_atTop_of_lt_one (a := 1 / 2) (by norm_num)
    rw [show (1 / 2 / (1 - 1 / 2) : ℝ) = 1 by norm_num] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [hellingerFun_one_half hs]
  rw [derivAtTop_eq_toENNReal_recessionConstant (φ := fun x ↦ (√x - 1) ^ 2), h]
  · rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one]
  · filter_upwards [eventually_ge_atTop 0] with x hx
    simp [ENNReal.toReal_ofReal hx]

end TauCeti.MixtureFunExamples
