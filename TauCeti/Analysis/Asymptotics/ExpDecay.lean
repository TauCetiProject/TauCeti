/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds

/-!
# Continuous functions with exponential decay

`TauCeti.HasExpDecay r h` means that `h` is continuous on `ℝ` and `h u = O(exp (-r * u))`
as `u → +∞`. It imposes no bound at `-∞`. The rate `r` can be any real number, but the
bound forces decay only when `r > 0`. Unlike `TauCeti.IsSmoothExpDecay`, this predicate
requires no derivative bounds.

For `r > 0` and `c > 0`, the bound gives an integrable Gaussian majorant in `t` for the
parabolic average `∫ t in Ioi 0, h (c * (x + t ^ 2))`. The same bound on the derivative
of `h` allows differentiation under the integral sign.

## Main results

* `TauCeti.HasExpDecay.zero`, `TauCeti.HasExpDecay.add`, `TauCeti.HasExpDecay.const_smul`,
  `TauCeti.HasExpDecay.neg`, `TauCeti.HasExpDecay.sub`: these functions form a linear space.
* `TauCeti.HasExpDecay.mono`: a decay bound persists at any smaller rate.
* `TauCeti.HasExpDecay.pow_smul`, `TauCeti.HasExpDecay.id_smul`: lowering the rate strictly
  allows multiplication by any natural power of the argument.
* `TauCeti.HasExpDecay.tendsto`: a positive decay rate implies convergence to zero.
-/

public section

open Asymptotics Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {r : ℝ}

/-- `h : ℝ → E` is continuous and `O(exp (-r * u))` at `+∞`. -/
structure HasExpDecay (r : ℝ) (h : ℝ → E) : Prop where
  /-- A function with exponential decay is continuous. -/
  continuous : Continuous h
  /-- The exponential bound at positive infinity. -/
  isBigO : h =O[atTop] fun u ↦ Real.exp (-r * u)

/-- The zero function has exponential decay at every rate. -/
@[simp]
theorem HasExpDecay.zero : HasExpDecay r (0 : ℝ → E) :=
  ⟨continuous_const, isBigO_zero _ _⟩

/-- Exponential decay is preserved by addition. -/
theorem HasExpDecay.add {g h : ℝ → E} (hg : HasExpDecay r g) (hh : HasExpDecay r h) :
    HasExpDecay r fun u ↦ g u + h u :=
  ⟨hg.continuous.add hh.continuous, hg.isBigO.add hh.isBigO⟩

/-- Exponential decay is preserved by multiplication by a constant. -/
theorem HasExpDecay.const_smul [NormedSpace ℝ E] {h : ℝ → E} (hh : HasExpDecay r h) (a : ℝ) :
    HasExpDecay r fun u ↦ a • h u :=
  ⟨hh.continuous.const_smul a, hh.isBigO.const_smul_left a⟩

/-- Exponential decay is preserved by negation. -/
theorem HasExpDecay.neg {h : ℝ → E} (hh : HasExpDecay r h) : HasExpDecay r fun u ↦ -h u :=
  ⟨hh.continuous.neg, hh.isBigO.neg_left⟩

/-- Exponential decay is preserved by subtraction. -/
theorem HasExpDecay.sub {g h : ℝ → E} (hg : HasExpDecay r g) (hh : HasExpDecay r h) :
    HasExpDecay r fun u ↦ g u - h u :=
  ⟨hg.continuous.sub hh.continuous, hg.isBigO.sub hh.isBigO⟩

/-- A function with exponential decay at positive rate tends to `0` at `+∞`. -/
theorem HasExpDecay.tendsto {h : ℝ → E} (hh : HasExpDecay r h) (hr : 0 < r) :
    Tendsto h atTop (𝓝 0) := by
  apply hh.isBigO.trans_tendsto
  simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hr)

/-- Exponential decay at rate `b` implies exponential decay at every rate `r ≤ b`. -/
theorem HasExpDecay.mono {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h) (hr : r ≤ b) :
    HasExpDecay r h :=
  ⟨hh.continuous, hh.isBigO.trans (HurwitzKernelBounds.isBigO_exp_neg_mul_of_le hr)⟩

/-- At any strictly smaller rate, exponential decay absorbs any natural power of the argument. -/
theorem HasExpDecay.pow_smul [NormedSpace ℝ E] {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h)
    (hr : r < b) (n : ℕ) : HasExpDecay r fun u ↦ u ^ n • h u := by
  refine ⟨(continuous_id.pow n).smul hh.continuous, ?_⟩
  refine ((isLittleO_pow_exp_pos_mul_atTop n (sub_pos.mpr hr)).isBigO.smul
    hh.isBigO).congr_right ?_
  intro u
  rw [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- At any strictly smaller rate, exponential decay absorbs multiplication by the argument. -/
theorem HasExpDecay.id_smul [NormedSpace ℝ E] {h : ℝ → E} {b : ℝ} (hh : HasExpDecay b h)
    (hr : r < b) : HasExpDecay r fun u ↦ u • h u := by
  simpa only [pow_one] using hh.pow_smul hr 1

end TauCeti
