/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Asymptotics.NatFloor
import TauCeti.Analysis.Asymptotics.Sum.Telescoping
import TauCeti.MeasureTheory.Measure.Interval

/-!
# Power-law tails of measures on the natural numbers

Let `ν` be a measure on `ℕ`, with masses read as real numbers. A power law for its tail can be
given by its point masses, by its tails at integer thresholds and by its tails at real thresholds.
This file passes between these forms.

* Point masses give tails: if `α > 0` and `k ^ (α + 1) ν {k} → C`, then `k ^ α ν (k, ∞) → C / α`
  (`Filter.Tendsto.rpow_mul_measureReal_Ioi`), and the same holds for the closed tails `ν [k, ∞)`
  (`Filter.Tendsto.rpow_mul_measureReal_Ici`). The converse fails, since a law with a power-law
  tail may be carried by the even integers.
* Integer thresholds are enough: for every real `α`, `k ^ α ν (k, ∞) → C` along the integers if and
  only if `x ^ α ν {k | x < k} → C` along the reals
  (`MeasureTheory.Measure.tendsto_rpow_mul_measureReal_natCast_gt_iff`).

The first statement is the discrete form of the asymptotics of `∫_x^∞ C y ^ (-α - 1) dy`; it is an
application of the Stolz–Cesàro theorem for sequences tending to `0`.
-/

public section

open Asymptotics Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {ν : Measure ℕ} {α C : ℝ}

/-- A measure on `ℕ` with `k ^ (α + 1) ν {k} → C ≠ 0` and `α > 0` has a finite tail: its atoms are
eventually finite and summable. -/
private theorem exists_measure_Ici_ne_top
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α + 1) * ν.real {k}) atTop (𝓝 C)) (hα : 0 < α)
    (hC : C ≠ 0) : ∃ K : ℕ, ν (Ici K) ≠ ∞ := by
  have hatom : ∀ᶠ k : ℕ in atTop, ν {k} ≠ ∞ := (h.eventually_ne hC).mono fun k hk hk' ↦
    hk (by simp [measureReal_def, hk'])
  have hO : (fun k : ℕ ↦ ν.real {k}) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-(α + 1)) := by
    refine ((isBigO_refl (fun k : ℕ ↦ (k : ℝ) ^ (-(α + 1))) atTop).mul
      (h.isBigO_one ℝ)).congr' ?_ (by simp)
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.rpow_neg k.cast_nonneg,
      inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 hk) _).ne']
  have hsum := summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by linarith)) hO
  obtain ⟨K, hK⟩ := eventually_atTop.1 hatom
  refine ⟨K, ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top ?_⟩
  rw [← Measure.tsum_indicator_apply_singleton ν _ .of_discrete]
  exact tsum_le_tsum fun k ↦
    indicator_le (fun k hk ↦ (ENNReal.ofReal_toReal (hK k hk)).ge) k

/-- **Tails from point masses, closed form.** For a measure `ν` on `ℕ` and `α ≥ 0`, if
`k ^ (α + 1) ν {k} → C`, then `k ^ α ν [k, ∞) → C / α`. The case of interest is `α > 0`; for `α = 0`
the limit is `C / 0 = 0`. Masses are real-valued, so infinite ones count as `0`; the tails are
eventually finite if `α > 0` and `C ≠ 0`. For `α < 0` the statement fails: take the counting measure
and `α = -1`. -/
theorem Filter.Tendsto.rpow_mul_measureReal_Ici
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α + 1) * ν.real {k}) atTop (𝓝 C)) (hα : 0 ≤ α) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * ν.real (Ici k)) atTop (𝓝 (C / α)) := by
  have hlim : Tendsto (fun k : ℕ ↦ ν.real (Ici k)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 ν.tendsto_measureReal_Ioi_atTop
  rcases hα.eq_or_lt with rfl | hα
  · simpa using hlim
  by_cases hfin : ∃ K : ℕ, ν (Ici K) ≠ ∞
  · obtain ⟨K, hK⟩ := hfin
    refine Tendsto.rpow_mul_of_sub_succ (h.congr' ?_) hlim
    filter_upwards [eventually_ge_atTop K] with k hk
    have hatom : Ici k \ Ici (k + 1) = {k} := by
      ext
      simp
      omega
    rw [← hatom, measureReal_sdiff (Ici_subset_Ici.2 k.le_succ) .of_discrete
      (measure_ne_top_of_subset (Ici_subset_Ici.2 hk) hK)]
  · have hC : C = 0 := by_contra fun hC ↦ hfin (exists_measure_Ici_ne_top h hα hC)
    push Not at hfin
    simp [measureReal_def, hfin, hC]

/-- **Tails from point masses.** For a measure `ν` on `ℕ` and `α ≥ 0`, if
`k ^ (α + 1) ν {k} → C`, then `k ^ α ν (k, ∞) → C / α`. The case of interest is `α > 0`; for `α = 0`
the limit is `C / 0 = 0`. Masses are real-valued, so infinite ones count as `0`; the tails are
eventually finite if `α > 0` and `C ≠ 0`. -/
theorem Filter.Tendsto.rpow_mul_measureReal_Ioi
    (h : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α + 1) * ν.real {k}) atTop (𝓝 C)) (hα : 0 ≤ α) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * ν.real (Ioi k)) atTop (𝓝 (C / α)) := by
  -- `(k, ∞) = [k + 1, ∞)`, and `(k / (k + 1)) ^ α → 1`.
  have hratio := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := α) (.inl one_ne_zero)
  have hlim := hratio.mul
    ((h.rpow_mul_measureReal_Ici hα).comp (tendsto_add_atTop_nat 1))
  rw [Real.one_rpow, one_mul] at hlim
  refine hlim.congr fun k ↦ ?_
  have hk : ((k : ℝ) + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos k.cast_add_one_pos α).ne'
  rw [Function.comp_apply, Nat.cast_add_one, Real.div_rpow k.cast_nonneg (by positivity),
    ← mul_assoc, div_mul_cancel₀ _ hk, ← Order.succ_eq_add_one, Order.Ici_succ]

namespace MeasureTheory.Measure

/-- **Tails at integer and at real thresholds.** For a measure `ν` on `ℕ` and any real exponent `α`,
`x ^ α ν {k | x < k} → C` as `x → ∞` along the reals if and only if `k ^ α ν (k, ∞) → C` as
`k → ∞` along the integers. -/
theorem tendsto_rpow_mul_measureReal_natCast_gt_iff (ν : Measure ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ α * ν.real {k : ℕ | x < k}) atTop (𝓝 C) ↔
      Tendsto (fun k : ℕ ↦ (k : ℝ) ^ α * ν.real (Ioi k)) atTop (𝓝 C) := by
  rw [← tendsto_rpow_mul_comp_natFloor_iff]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [← Nat.preimage_Ioi hx]
  simp only [preimage, mem_Ioi]

end MeasureTheory.Measure
