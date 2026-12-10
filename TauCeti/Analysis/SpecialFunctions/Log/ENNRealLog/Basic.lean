/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Scaled logarithms of extended nonnegative reals

At a nonnegative multiplier `e`, the scaled logarithm `x ↦ e * log x` from `ℝ≥0∞` to `EReal` is
monotone. Exponential rates `e * log (μ A)`, as in large deviations, are therefore monotone in the
set `A`. Along a filter, with multipliers `ε i`, the upper and lower limits of the scaled
logarithms `ε i * log (u i)` are the logarithms of the upper and lower limits of the powers
`u i ^ ε i`; this turns estimates of exponential rates into estimates in `ℝ≥0∞`. Since
`0 * log x = 0`, a negative limsup of `ε i * log (u i)` forces the multipliers `ε i` to be
eventually positive.

## Main results

* `TauCeti.ENNReal.coe_mul_log_monotone`: the scaled logarithm is monotone.
* `TauCeti.ENNReal.coe_mul_log_ofReal_exp_div_mul`: the scaled logarithm turns a factor
  `exp (r / e)` into the summand `r`.
* `TauCeti.ENNReal.limsup_coe_mul_log`, `TauCeti.ENNReal.liminf_coe_mul_log`: the upper and lower
  limits of scaled logarithms as logarithms of upper and lower limits of powers.
* `TauCeti.ENNReal.limsup_coe_mul_log_mono`, `TauCeti.ENNReal.liminf_coe_mul_log_mono`: the upper
  and lower limits of scaled logarithms are monotone in the sequence.
* `TauCeti.ENNReal.eventually_pos_of_limsup_coe_mul_log_lt_zero`: a negative limsup of scaled
  logarithms forces eventually positive multipliers.
* `TauCeti.ENNReal.coe_le_liminf_inv_succ_mul_log`: an eventual lower bound
  `c * exp ((n + 1) b)`, `c > 0`, gives `b ≤ liminf (n + 1)⁻¹ log`.

The last lemma is adapted, with AI assistance (Claude), from the proof of the Cramér lower bound
in B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>), file
`CKMA/Probability/LargeDeviations/CramerLowerBound.lean`.
-/

public section

open Filter
open scoped ENNReal NNReal

namespace TauCeti.ENNReal

/-- At a nonnegative multiplier `e`, the scaled logarithm `x ↦ e * log x` is monotone. -/
theorem coe_mul_log_monotone (e : ℝ≥0) :
    Monotone fun x : ℝ≥0∞ => ((e : ℝ) : EReal) * ENNReal.log x :=
  fun _ _ h => mul_le_mul_of_nonneg_left (ENNReal.log_monotone h) (by exact_mod_cast e.coe_nonneg)

/-- At a positive multiplier `e`, the scaled logarithm turns a factor `exp (r / e)` into the
summand `r`: `e * log (exp (r / e) * x) = r + e * log x`. -/
theorem coe_mul_log_ofReal_exp_div_mul {e : ℝ≥0} (he : 0 < e) (r : ℝ) (x : ℝ≥0∞) :
    ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (r / e)) * x) =
      (r : EReal) + ((e : ℝ) : EReal) * ENNReal.log x := by
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast e.coe_nonneg) (EReal.coe_ne_top _),
    ← EReal.coe_mul, mul_div_cancel₀ r (NNReal.coe_ne_zero.2 he.ne')]

variable {ι : Type*} {l : Filter ι} {ε : ι → ℝ≥0}

/-- The upper limit of `ε i * log (u i)` is the logarithm of the upper limit of `u i ^ ε i`. -/
theorem limsup_coe_mul_log (u : ι → ℝ≥0∞) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (limsup (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.limsup_apply.symm

/-- The lower limit of `ε i * log (u i)` is the logarithm of the lower limit of `u i ^ ε i`. -/
theorem liminf_coe_mul_log (u : ι → ℝ≥0∞) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l =
      ENNReal.log (liminf (fun i => u i ^ (ε i : ℝ)) l) := by
  simp_rw [← ENNReal.log_rpow]
  exact ENNReal.logOrderIso.liminf_apply.symm

/-- The upper limit of `ε i * log (u i)` is monotone in `u`: an eventual inequality `u ≤ v`
along `l` suffices. -/
theorem limsup_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  limsup_le_limsup (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- The lower limit of `ε i * log (u i)` is monotone in `u`: an eventual inequality `u ≤ v`
along `l` suffices. -/
theorem liminf_coe_mul_log_mono {u v : ι → ℝ≥0∞} (h : ∀ᶠ i in l, u i ≤ v i) :
    liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l ≤
      liminf (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (v i)) l :=
  liminf_le_liminf (h.mono fun i hi => coe_mul_log_monotone (ε i) hi)

/-- If the scaled logarithms `ε i * log (u i)` have negative limsup, the multipliers `ε i` are
eventually positive: at `ε i = 0` the scaled logarithm is `0 * log (u i) = 0`. -/
theorem eventually_pos_of_limsup_coe_mul_log_lt_zero {u : ι → ℝ≥0∞}
    (h : limsup (fun i => ((ε i : ℝ) : EReal) * ENNReal.log (u i)) l < 0) :
    ∀ᶠ i in l, 0 < ε i := by
  filter_upwards [eventually_lt_of_limsup_lt h] with i hi
  refine pos_iff_ne_zero.2 fun h0 => ?_
  simp [h0] at hi


/-- An eventual lower bound `c * exp ((n + 1) b)`, with `c > 0`, on a sequence in `ℝ≥0∞` gives
the lower bound `b` on the liminf of `(n + 1)⁻¹ log`. -/
theorem coe_le_liminf_inv_succ_mul_log {s : ℕ → ℝ≥0∞} {b c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * Real.exp ((n + 1 : ℝ) * b)) ≤ s n) :
    (b : EReal) ≤
      liminf (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (s n)) atTop := by
  -- Insert an unused zeroth term so Mathlib's normalization by `n` matches `n + 1`.
  let v : ℕ → ℝ≥0∞ := fun n ↦ match n with
    | 0 => 0
    | n + 1 => s n
  have hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal c * EReal.exp ((b : EReal) * n) ≤ v n := by
    rw [← map_add_atTop_eq_nat 1, Filter.eventually_map]
    simpa only [v, Nat.cast_add, Nat.cast_one, ← EReal.coe_one, ← EReal.coe_natCast,
      ← EReal.coe_add, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le,
      mul_comm b] using h
  have hgrowth := ExpGrowth.expGrowthInf_of_eventually_ge
    (ENNReal.ofReal_ne_zero_iff.mpr hc) hbound
  rw [ExpGrowth.expGrowthInf_exp, ExpGrowth.expGrowthInf, ← liminf_nat_add _ 1] at hgrowth
  simpa only [v, EReal.div_eq_inv_mul, Nat.cast_add, Nat.cast_one, ← EReal.coe_one,
    ← EReal.coe_natCast, ← EReal.coe_add, ← EReal.coe_inv] using hgrowth

end TauCeti.ENNReal
