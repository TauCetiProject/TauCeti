/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.FloorPow

/-!
# Growth of the geometric sequence `⌊c ^ j⌋₊`

For `c > 1`, the integer parts `⌊c ^ j⌋₊` of a geometric sequence are the block endpoints of
blocking arguments such as Kolmogorov's proof of the law of the iterated logarithm. This file
records how they grow: consecutive terms have ratio tending to `c`, and `log ⌊c ^ j⌋₊`
is eventually at least `j * a` for every `a < log c`, so it grows at least linearly in `j` with any
rate below `log c`. It complements Mathlib's
`Mathlib.Analysis.SpecificLimits.FloorPow`.

## Main results

* `TauCeti.tendsto_nat_floor_pow_div_nat_floor_pow_succ`: `⌊c ^ j⌋₊ / ⌊c ^ (j + 1)⌋₊ → c⁻¹`;
* `TauCeti.eventually_mul_le_log_nat_floor_pow`: for `a < log c`, eventually
  `j * a ≤ log ⌊c ^ j⌋₊`.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- For `c > 1`, the ratio `⌊c ^ j⌋₊ / ⌊c ^ (j + 1)⌋₊` of consecutive integer parts of a geometric
sequence tends to `c⁻¹`. -/
theorem tendsto_nat_floor_pow_div_nat_floor_pow_succ {c : ℝ} (hc : 1 < c) :
    Tendsto (fun j : ℕ ↦ (⌊c ^ j⌋₊ : ℝ) / ⌊c ^ (j + 1)⌋₊) atTop (𝓝 c⁻¹) := by
  have ha : Tendsto (fun j : ℕ ↦ (⌊c ^ j⌋₊ : ℝ) / c ^ j) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hc)
  have h := (ha.div ((tendsto_add_atTop_iff_nat 1).2 ha) one_ne_zero).mul_const c⁻¹
  rw [div_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt hc).comp
    (tendsto_add_atTop_nat 1))).eventually_gt_atTop 0] with j hj
  have hc0 : c ≠ 0 := by positivity
  have hj' : (⌊c ^ (j + 1)⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  rw [Pi.div_apply]
  field_simp
  ring

/-- For `c > 1` and `a < log c`, eventually `j * a ≤ log ⌊c ^ j⌋₊`: the logarithms of the integer
parts of a geometric sequence grow at least linearly with any rate below `log c`. -/
theorem eventually_mul_le_log_nat_floor_pow {c a : ℝ} (hc : 1 < c) (ha : a < log c) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) * a ≤ log ⌊c ^ j⌋₊ := by
  have h1 : 0 < 1 - c⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hc)
  have hj : Tendsto (fun j : ℕ ↦ (j : ℝ) * (log c - a)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 ha)
  filter_upwards [hj.eventually_ge_atTop (-log (1 - c⁻¹))] with j hj
  have hpos : 0 < c ^ j := pow_pos (zero_lt_one.trans hc) j
  calc (j : ℝ) * a ≤ log (1 - c⁻¹) + j * log c := by linarith
    _ = log ((1 - c⁻¹) * c ^ j) := by rw [log_mul h1.ne' hpos.ne', log_pow]
    _ ≤ log ⌊c ^ j⌋₊ := log_le_log (by positivity) (mul_pow_le_nat_floor_pow hc j)

end TauCeti
