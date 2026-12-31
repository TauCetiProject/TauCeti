/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UnitInterval
public import TauCeti.Probability.Process.SkorokhodSpace.LogSlope
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# The log-slope of a time change of the unit interval

A time change of the unit interval is an order automorphism `r` of `[0,1]`; it is an increasing
homeomorphism fixing `0` and `1`. Its log-slope

`sup_{t < s} |log ((r s - r t) / (s - t))| ∈ [0, ∞]`

measures how far the slopes of its chords are from `1`. It is Billingsley's `‖r‖°`, the time-change
penalty in his complete metric for the J1 topology on `D([0,1]; E)`.

The time change of the half-line that agrees with `r` on `[0,1]` and is the identity after `1` has
the same log-slope (`OrderIso.logSlope_eq_unitLogSlope`), because the slope of a chord across time
`1` lies between `1` and the slope of a chord of `r`. So the properties of the log-slope on the unit
interval follow from those on the half-line, in
`TauCeti.Probability.Process.SkorokhodSpace.LogSlope`.

## Main declarations

* `OrderIso.unitLogSlope`: the log-slope of a time change of the unit interval.
* `OrderIso.unitLogSlope_le_coe_iff`: a finite bound on the log-slope is a pair of exponential
  bounds on the chords.
* `OrderIso.logSlope_eq_unitLogSlope`: extension to the half-line by the identity preserves the
  log-slope.
* `OrderIso.unitLogSlope_refl`, `OrderIso.unitLogSlope_symm`, `OrderIso.unitLogSlope_trans_le`: the
  identity has log-slope `0`, inversion preserves the log-slope, and the log-slope of a composite is
  at most the sum of the log-slopes.
* `OrderIso.dist_apply_le_exp_unitLogSlope_sub_one`: a time change of finite log-slope `γ` moves
  each time by at most `exp γ - 1`.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §12,
  pp. 125–126.
-/

public section

open Set unitInterval
open scoped ENNReal NNReal

namespace OrderIso

/-- The log-slope `sup_{t < s} |log ((r s - r t) / (s - t))|` of a time change `r` of the unit
interval, with values in `[0, ∞]`. -/
noncomputable def unitLogSlope (r : I ≃o I) : ℝ≥0∞ :=
  ⨆ (t : I) (s : I) (_ : t < s), ENNReal.ofReal |Real.log (((r s : ℝ) - r t) / ((s : ℝ) - t))|

variable {r : I ≃o I}

/-- Every chord of a time change has log-slope at most the log-slope of the time change. This holds
in either order of the endpoints, and trivially for `t = s`. -/
theorem ofReal_abs_log_le_unitLogSlope (r : I ≃o I) (t s : I) :
    ENNReal.ofReal |Real.log (((r s : ℝ) - r t) / ((s : ℝ) - t))| ≤ r.unitLogSlope := by
  rcases lt_trichotomy t s with hts | rfl | hst
  · exact le_iSup₂_of_le t s (le_iSup_of_le hts le_rfl)
  · simp
  · rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact le_iSup₂_of_le s t (le_iSup_of_le hst le_rfl)

/-- The log-slope of a time change is at most `c` iff every chord has log-slope at most `c`. -/
theorem unitLogSlope_le_iff {c : ℝ≥0∞} :
    r.unitLogSlope ≤ c ↔
      ∀ t s : I, t < s → ENNReal.ofReal |Real.log (((r s : ℝ) - r t) / ((s : ℝ) - t))| ≤ c := by
  simp only [unitLogSlope, iSup_le_iff]

/-- A time change of the unit interval has log-slope at most `c` exactly when every chord has slope
between `exp (-c)` and `exp c`. -/
theorem unitLogSlope_le_coe_iff {c : ℝ≥0} :
    r.unitLogSlope ≤ c ↔ ∀ s t : I, s < t →
      Real.exp (-c) * ((t : ℝ) - s) ≤ (r t : ℝ) - r s ∧
        (r t : ℝ) - r s ≤ Real.exp c * ((t : ℝ) - s) := by
  rw [unitLogSlope_le_iff]
  refine forall₃_congr fun s t hst ↦ ?_
  rw [ENNReal.coe_nnreal_eq c, ENNReal.ofReal_le_ofReal_iff c.coe_nonneg]
  exact TauCeti.abs_log_div_le_iff (sub_pos.2 (Subtype.coe_lt_coe.2 hst))
    (sub_pos.2 (Subtype.coe_lt_coe.2 (r.strictMono hst)))

/-- If a time change of the half-line agrees with `r` on `[0,1]`, its log-slope is at least that
of `r`. -/
theorem unitLogSlope_le_logSlope {φ : ℝ≥0 ≃o ℝ≥0} (hφ : ∀ s : I, φ (toNNReal s) = toNNReal (r s)) :
    r.unitLogSlope ≤ φ.logSlope :=
  unitLogSlope_le_iff.2 fun t s hts ↦ by
    simpa only [hφ, coe_toNNReal] using
      φ.ofReal_abs_log_le_logSlope (toNNReal_lt_toNNReal.2 hts)

/-- **Extension by the identity preserves the log-slope.** If a time change of the half-line agrees
with `r` on `[0,1]` and is the identity after `1`, it has the log-slope of `r`. -/
theorem logSlope_eq_unitLogSlope {φ : ℝ≥0 ≃o ℝ≥0}
    (hφ : ∀ s : I, φ (toNNReal s) = toNNReal (r s)) (hφ1 : ∀ t, 1 ≤ t → φ t = t) :
    φ.logSlope = r.unitLogSlope := by
  refine le_antisymm ?_ (unitLogSlope_le_logSlope hφ)
  rcases eq_or_ne r.unitLogSlope ∞ with h | h
  · exact h ▸ le_top
  lift r.unitLogSlope to ℝ≥0 using h with c hc
  have hr := unitLogSlope_le_coe_iff.1 hc.ge
  have hlo : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 c.coe_nonneg)
  have hhi : 1 ≤ Real.exp c := Real.one_le_exp c.coe_nonneg
  refine logSlope_le_coe_iff.2 fun s t hst ↦ ?_
  rcases le_total 1 s with hs | hs
  · -- After `1` the chords have slope `1`.
    have : (0 : ℝ) < t - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
    rw [hφ1 s hs, hφ1 t (hs.trans hst.le)]
    exact ⟨mul_le_of_le_one_left this.le hlo, le_mul_of_one_le_left this.le hhi⟩
  obtain ⟨s, rfl⟩ := mem_range_toNNReal.2 hs
  rcases le_total t 1 with ht | ht
  · obtain ⟨t, rfl⟩ := mem_range_toNNReal.2 ht
    simpa only [hφ, coe_toNNReal] using hr s t (toNNReal_lt_toNNReal.1 hst)
  -- A chord across `1` is the sum of a chord of `r` ending at `1` and of a chord of slope `1`.
  have h1 : (r 1 : ℝ) = 1 := congrArg Subtype.val r.map_top
  have hs1 : Real.exp (-c) * (1 - s) ≤ 1 - r s ∧ 1 - r s ≤ Real.exp c * (1 - (s : ℝ)) := by
    rcases (le_one' (t := s)).eq_or_lt with rfl | hs
    · simp [h1]
    · simpa only [h1, Icc.coe_one] using hr s 1 hs
  have ht' : (1 : ℝ) ≤ t := NNReal.coe_le_coe.2 ht
  rw [hφ, hφ1 t ht, coe_toNNReal, coe_toNNReal]
  constructor <;> nlinarith

/-- The identity time change has log-slope `0`. -/
@[simp] theorem unitLogSlope_refl : (OrderIso.refl I).unitLogSlope = 0 := by
  rw [← logSlope_eq_unitLogSlope (φ := .refl ℝ≥0) (by simp) (by simp), logSlope_refl]

/-- Inverting a time change does not change its log-slope. -/
@[simp] theorem unitLogSlope_symm (r : I ≃o I) : r.symm.unitLogSlope = r.unitLogSlope := by
  obtain ⟨φ, hφ, hφ1⟩ := r.exists_extend_unitInterval
  rw [← logSlope_eq_unitLogSlope hφ hφ1, ← logSlope_symm]
  exact (logSlope_eq_unitLogSlope (fun s ↦ by rw [φ.symm_apply_eq, hφ, r.apply_symm_apply])
    fun t ht ↦ by rw [φ.symm_apply_eq, hφ1 t ht]).symm

/-- The log-slope of a composite of time changes is at most the sum of their log-slopes. -/
theorem unitLogSlope_trans_le (r s : I ≃o I) :
    (r.trans s).unitLogSlope ≤ r.unitLogSlope + s.unitLogSlope := by
  obtain ⟨φ, hφ, hφ1⟩ := r.exists_extend_unitInterval
  obtain ⟨ψ, hψ, hψ1⟩ := s.exists_extend_unitInterval
  rw [← logSlope_eq_unitLogSlope hφ hφ1, ← logSlope_eq_unitLogSlope hψ hψ1]
  exact (unitLogSlope_le_logSlope fun t ↦ by simp only [trans_apply, hφ, hψ]).trans
    (logSlope_trans_le φ ψ)

/-- A time change of the unit interval of finite log-slope `γ` moves each time by at most
`exp γ - 1`. -/
theorem dist_apply_le_exp_unitLogSlope_sub_one (hr : r.unitLogSlope ≠ ∞) (t : I) :
    dist (r t) t ≤ Real.exp r.unitLogSlope.toReal - 1 := by
  obtain ⟨φ, hφ, hφ1⟩ := r.exists_extend_unitInterval
  rw [← logSlope_eq_unitLogSlope hφ hφ1] at hr ⊢
  have h := abs_sub_le_mul_exp_logSlope hr (toNNReal t)
  rw [hφ, coe_toNNReal, coe_toNNReal, ← Real.dist_eq, ← Subtype.dist_eq] at h
  exact h.trans (mul_le_of_le_one_left
    (sub_nonneg.2 (Real.one_le_exp ENNReal.toReal_nonneg)) (le_one t))

end OrderIso
