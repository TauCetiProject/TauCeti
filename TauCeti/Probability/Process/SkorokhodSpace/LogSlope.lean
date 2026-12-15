/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# The log-slope of a time change of the half-line

A time change of the half-line is an order automorphism `λ : ℝ≥0 ≃o ℝ≥0`; it is an increasing
homeomorphism fixing `0`. Its log-slope

`γ(λ) = sup_{t < s} |log ((λ s - λ t) / (s - t))| ∈ [0, ∞]`

measures how far `λ` is from the identity, multiplicatively in the slopes of its chords. It is the
time-change penalty in Ethier and Kurtz's form of Skorokhod's J1 metric on càdlàg paths, which
`TauCeti.Cadlag.j1EDist` builds on top of it.

## Main declarations

* `OrderIso.logSlope`: the log-slope of a time change, with values in `ℝ≥0∞`.
* `OrderIso.logSlope_le_coe_iff`: a finite log-slope bound is equivalent to exponential secant
  bounds.
* `OrderIso.logSlope_refl`, `OrderIso.logSlope_symm`, `OrderIso.logSlope_trans_le`: the identity
  has log-slope `0`, inversion preserves the log-slope, and the log-slope of a composite is at most
  the sum of the log-slopes.
* `OrderIso.logSlope_mulLeft₀`: the dilation `t ↦ c t` has log-slope `|log c|`.
* `OrderIso.abs_sub_le_mul_exp_logSlope`: a time change of finite log-slope `γ` moves `t` by at
  most `t (exp γ - 1)`.
* `OrderIso.coe_le_exp_mul_of_logSlope_le`: a time change with log-slope at most a finite `c`
  satisfies `l t ≤ exp c.toReal * t`.
* `OrderIso.exists_forall_logSlope_lt_apply_mem`: time changes of small enough log-slope move a
  given time into any prescribed neighbourhood of it.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, §5, (5.1), p. 117, and the proof of Proposition 5.3, p. 119.
-/

public section

open Set
open scoped NNReal ENNReal

namespace OrderIso

/-- The log-slope `γ(λ) = sup_{t < s} |log ((λ s - λ t) / (s - t))|` of a time change `λ` of the
half-line, with values in `[0, ∞]`. -/
noncomputable def logSlope (l : ℝ≥0 ≃o ℝ≥0) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (s : ℝ≥0) (_ : t < s),
    ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))|

variable {l : ℝ≥0 ≃o ℝ≥0} {s t : ℝ≥0}

/-- Every chord of a time change has log-slope at most the log-slope of the time change. -/
theorem ofReal_abs_log_le_logSlope (l : ℝ≥0 ≃o ℝ≥0) (hts : t < s) :
    ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| ≤ l.logSlope :=
  le_iSup₂_of_le t s (le_iSup_of_le hts le_rfl)

/-- The log-slope of a time change is at most `c` iff every chord has log-slope at most `c`. -/
theorem logSlope_le_iff {c : ℝ≥0∞} :
    l.logSlope ≤ c ↔
      ∀ t s : ℝ≥0, t < s → ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| ≤ c := by
  simp only [logSlope, iSup_le_iff]

/-- A time change has log-slope at most `r` exactly when every chord has slope between
`exp (-r)` and `exp r`. -/
theorem logSlope_le_coe_iff {l : ℝ≥0 ≃o ℝ≥0} {r : ℝ≥0} :
    l.logSlope ≤ r ↔ ∀ s t : ℝ≥0, s < t →
      Real.exp (-r) * ((t : ℝ) - s) ≤ (l t : ℝ) - l s ∧
        (l t : ℝ) - l s ≤ Real.exp r * ((t : ℝ) - s) := by
  rw [logSlope_le_iff]
  apply forall_congr'; intro s
  apply forall_congr'; intro t
  apply imp_congr_right; intro hst
  rw [ENNReal.coe_nnreal_eq r, ENNReal.ofReal_le_ofReal_iff r.coe_nonneg]
  have hpos : 0 < (t : ℝ) - s := sub_pos.2 (by exact_mod_cast hst)
  have hratio : 0 < ((l t : ℝ) - l s) / ((t : ℝ) - s) :=
    div_pos (sub_pos.2 (by exact_mod_cast l.strictMono hst)) hpos
  rw [abs_le, Real.le_log_iff_exp_le hratio, Real.log_le_iff_le_exp hratio,
    le_div_iff₀ hpos, div_le_iff₀ hpos]

/-- The identity time change has log-slope `0`. -/
@[simp] theorem logSlope_refl : (OrderIso.refl ℝ≥0).logSlope = 0 := by
  refine le_antisymm (logSlope_le_iff.2 fun t s hts ↦ ?_) (zero_le)
  have hst : (s : ℝ) - t ≠ 0 := sub_ne_zero.2 (NNReal.coe_injective.ne hts.ne')
  simp [div_self hst]

/-- The inverse of a time change has at most its log-slope. -/
theorem logSlope_symm_le (l : ℝ≥0 ≃o ℝ≥0) : l.symm.logSlope ≤ l.logSlope := by
  refine logSlope_le_iff.2 fun t s hts ↦ ?_
  have h := ofReal_abs_log_le_logSlope l (l.symm.lt_iff_lt.2 hts)
  rw [l.apply_symm_apply, l.apply_symm_apply] at h
  rwa [← inv_div, Real.log_inv, abs_neg]

/-- Inverting a time change does not change its log-slope. -/
@[simp] theorem logSlope_symm (l : ℝ≥0 ≃o ℝ≥0) : l.symm.logSlope = l.logSlope :=
  le_antisymm (logSlope_symm_le l) (by simpa using logSlope_symm_le l.symm)

/-- The log-slope of a composite of time changes is at most the sum of their log-slopes. -/
theorem logSlope_trans_le (l m : ℝ≥0 ≃o ℝ≥0) :
    (l.trans m).logSlope ≤ l.logSlope + m.logSlope := by
  refine logSlope_le_iff.2 fun t s hts ↦ ?_
  have hlts : l t < l s := l.lt_iff_lt.2 hts
  have hst : (0 : ℝ) < (s : ℝ) - t := sub_pos.2 (NNReal.coe_lt_coe.2 hts)
  have hl : (0 : ℝ) < (l s : ℝ) - l t := sub_pos.2 (NNReal.coe_lt_coe.2 hlts)
  have hm : (0 : ℝ) < (m (l s) : ℝ) - m (l t) :=
    sub_pos.2 (NNReal.coe_lt_coe.2 (m.lt_iff_lt.2 hlts))
  have hsplit : ((m (l s) : ℝ) - m (l t)) / ((s : ℝ) - t) =
      (((l s : ℝ) - l t) / ((s : ℝ) - t)) * (((m (l s) : ℝ) - m (l t)) / ((l s : ℝ) - l t)) := by
    field_simp
  rw [trans_apply, trans_apply, hsplit, Real.log_mul (div_pos hl hst).ne' (div_pos hm hl).ne']
  calc ENNReal.ofReal |Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t)) +
          Real.log (((m (l s) : ℝ) - m (l t)) / ((l s : ℝ) - l t))|
      ≤ ENNReal.ofReal (|Real.log (((l s : ℝ) - l t) / ((s : ℝ) - t))| +
          |Real.log (((m (l s) : ℝ) - m (l t)) / ((l s : ℝ) - l t))|) :=
        ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ _ := ENNReal.ofReal_add_le
    _ ≤ l.logSlope + m.logSlope :=
        add_le_add (ofReal_abs_log_le_logSlope l hts) (ofReal_abs_log_le_logSlope m hlts)

/-- The dilation `t ↦ c t` of the half-line by `c > 0` has log-slope `|log c|`; for instance
`t ↦ 2 t` has log-slope `log 2`. -/
@[simp] theorem logSlope_mulLeft₀ (c : ℝ≥0) (hc : 0 < c) :
    (OrderIso.mulLeft₀ c hc).logSlope = ENNReal.ofReal |Real.log c| := by
  have hchord : ∀ t s : ℝ≥0, t < s →
      (((mulLeft₀ c hc s : ℝ≥0) : ℝ) - (mulLeft₀ c hc t : ℝ≥0)) / ((s : ℝ) - t) = c := by
    intro t s hts
    have hst : (s : ℝ) - t ≠ 0 := sub_ne_zero.2 (NNReal.coe_injective.ne hts.ne')
    simp only [mulLeft₀_apply, NNReal.coe_mul]
    rw [← mul_sub, mul_div_assoc, div_self hst, mul_one]
  refine le_antisymm (logSlope_le_iff.2 fun t s hts ↦ by rw [hchord t s hts]) ?_
  simpa only [hchord 0 1 zero_lt_one] using
    ofReal_abs_log_le_logSlope (mulLeft₀ c hc) zero_lt_one

/-- A time change of finite log-slope `γ` moves each time `t` by at most `t (exp γ - 1)`. -/
theorem abs_sub_le_mul_exp_logSlope (hl : l.logSlope ≠ ∞) (t : ℝ≥0) :
    |(l t : ℝ) - t| ≤ t * (Real.exp l.logSlope.toReal - 1) := by
  have h0 : l 0 = 0 := by simpa [bot_eq_zero'] using l.map_bot
  rcases (zero_le : 0 ≤ t).eq_or_lt with rfl | ht
  · simp [h0]
  have htR : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hlt : (0 : ℝ) < l t := NNReal.coe_pos.2 (by simpa [h0] using l.lt_iff_lt.2 ht)
  set γ := l.logSlope.toReal
  have h := ofReal_abs_log_le_logSlope l ht
  rw [h0, NNReal.coe_zero, sub_zero, sub_zero,
    ENNReal.ofReal_le_iff_le_toReal hl] at h
  set r := (l t : ℝ) / t with hr_def
  have hr : 0 < r := div_pos hlt htR
  have hr_le : r ≤ Real.exp γ := (Real.log_le_iff_le_exp hr).1 (abs_le.1 h).2
  have hr_ge : Real.exp (-γ) ≤ r := (Real.le_log_iff_exp_le hr).1 (by linarith [(abs_le.1 h).1])
  have hexp : 2 ≤ Real.exp (-γ) + Real.exp γ := by
    linarith [Real.add_one_le_exp γ, Real.add_one_le_exp (-γ)]
  have hlr : (l t : ℝ) - t = t * (r - 1) := by
    rw [hr_def]
    field_simp
  rw [hlr, abs_mul, abs_of_pos htR]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) htR.le

/-- A time change with finite log-slope at most `c` satisfies `l t ≤ exp c.toReal * t`. -/
theorem coe_le_exp_mul_of_logSlope_le {l : ℝ≥0 ≃o ℝ≥0} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hl : l.logSlope ≤ c) (t : ℝ≥0) :
    (l t : ℝ) ≤ Real.exp c.toReal * t := by
  have hfin : l.logSlope ≠ ∞ := ne_top_of_le_ne_top hc hl
  have habs := abs_sub_le_mul_exp_logSlope hfin t
  have hreal : l.logSlope.toReal ≤ c.toReal := (ENNReal.toReal_le_toReal hfin hc).2 hl
  calc
    (l t : ℝ) ≤ t + t * (Real.exp l.logSlope.toReal - 1) :=
      by linarith [(abs_le.1 habs).2]
    _ = Real.exp l.logSlope.toReal * t := by ring
    _ ≤ Real.exp c.toReal * t :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hreal) t.coe_nonneg

/-- Time changes of small enough log-slope move a time `s` into any prescribed neighbourhood
of `s`. -/
theorem exists_forall_logSlope_lt_apply_mem (s : ℝ≥0) {U : Set ℝ≥0} (hU : U ∈ nhds s) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ l : ℝ≥0 ≃o ℝ≥0, l.logSlope < c → l s ∈ U := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hq : 1 < 1 + ρ / (s + 1) := lt_add_of_pos_right _ (div_pos hρ hs1)
  refine ⟨ENNReal.ofReal (Real.log (1 + ρ / (s + 1))),
    ENNReal.ofReal_pos.2 (Real.log_pos hq), fun l hl ↦ hball ?_⟩
  have hγ : l.logSlope.toReal ≤ Real.log (1 + ρ / (s + 1)) :=
    (ENNReal.toReal_lt_of_lt_ofReal hl).le
  have hexp : Real.exp l.logSlope.toReal - 1 ≤ ρ / (s + 1) := by
    have := Real.exp_le_exp.2 hγ
    rw [Real.exp_log (by linarith)] at this
    linarith
  rw [Metric.mem_ball, NNReal.dist_eq]
  calc |(l s : ℝ) - s| ≤ s * (Real.exp l.logSlope.toReal - 1) :=
        abs_sub_le_mul_exp_logSlope (ne_top_of_lt hl) s
    _ ≤ s * (ρ / (s + 1)) := mul_le_mul_of_nonneg_left hexp s.coe_nonneg
    _ < ρ := by
        rw [mul_div_assoc', div_lt_iff₀ hs1]
        nlinarith

end OrderIso
