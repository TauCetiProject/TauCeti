/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# The weighted Hardy operator and the Muckenhoupt constant

For weights `u, v : ℝ → ℝ≥0∞` the weighted Hardy operator is
`(T f)(x) = v(x) ∫_{t ≤ x} u(t) f(t) dt`, and the Muckenhoupt constant of the pair of weights, for
the exponent `p'` conjugate to the source exponent and the target exponent `q`, is
`A = sup_X ‖u 1_{(-∞, X]}‖_{p'} ‖v 1_{(X, ∞)}‖_q`.

For the power weights `u = t^(-ε)` and `v = t^(ε - 1)` on `(0, ∞)`, conjugate exponents `p` and
`q` and `ε < 1 - 1/p`, the product `‖u 1_{(-∞, X]}‖_q ‖v 1_{(X, ∞)}‖_p` is the same for every
`X > 0`, so the Muckenhoupt constant is `(1 - ε q)^(-1/q) ((1 - ε) p - 1)^(-1/p)`.

## Main results

* `TauCeti.weightedHardyOp`: the weighted Hardy operator, with `TauCeti.weightedHardyOp_def`.
* `TauCeti.muckenhouptConst`: the Muckenhoupt constant, with `TauCeti.muckenhouptConst_def`.
* `TauCeti.muckenhouptConst_rpow`: the Muckenhoupt constant of the power weights.

## References

* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  (2.1.5) and Theorem 2.2.1, (2.2.3), p. 12.
* A. A. Balinsky, W. D. Evans, R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, (1.2.6) and (1.2.10), pp. 5–6.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The weighted Hardy operator `(T f)(x) = v(x) ∫_{t ≤ x} u(t) f(t) dt` on the line, for
nonnegative weights `u`, `v`. -/
noncomputable def weightedHardyOp (u v f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  v x * ∫⁻ t in Iic x, u t * f t

/-- The defining formula of `TauCeti.weightedHardyOp`. -/
theorem weightedHardyOp_def (u v f : ℝ → ℝ≥0∞) (x : ℝ) :
    weightedHardyOp u v f x = v x * ∫⁻ t in Iic x, u t * f t := (rfl)

/-- The Muckenhoupt constant `A = sup_X ‖u 1_{(-∞, X]}‖_{p'} ‖v 1_{(X, ∞)}‖_q` of a pair of
weights, for the exponent `p'` conjugate to the source exponent and the target exponent `q`. -/
noncomputable def muckenhouptConst (u v : ℝ → ℝ≥0∞) (p' q : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ X : ℝ, eLpNorm ((Iic X).indicator u) p' * eLpNorm ((Ioi X).indicator v) q

/-- The defining formula of `TauCeti.muckenhouptConst`. -/
theorem muckenhouptConst_def (u v : ℝ → ℝ≥0∞) (p' q : ℝ≥0∞) :
    muckenhouptConst u v p' q =
      ⨆ X : ℝ, eLpNorm ((Iic X).indicator u) p' * eLpNorm ((Ioi X).indicator v) q := (rfl)

/-- The `L^r` norm of a power weight `t^a` on `(0, ∞)`, cut off to a measurable set `s`, is
`(∫_{s ∩ (0, ∞)} t^(a r))^(1/r)`. -/
private theorem eLpNorm_indicator_rpow {r : ℝ} (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s)
    (a : ℝ) :
    eLpNorm (s.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a))) (ENNReal.ofReal r) =
      (∫⁻ t in s ∩ Ioi 0, ENNReal.ofReal (t ^ (a * r))) ^ r⁻¹ := by
  have hmeas : Measurable (s.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ a)).indicator
      measurableSet_Ioi).indicator hs
  have hpt : ∀ t, (s.indicator ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ a)) t) ^ r =
      (s ∩ Ioi 0).indicator (fun t ↦ ENNReal.ofReal (t ^ (a * r))) t := fun t ↦ by
    rw [indicator_indicator]
    by_cases ht : t ∈ s ∩ Ioi 0
    · have ht0 : 0 ≤ t := (mem_Ioi.1 ht.2).le
      rw [indicator_of_mem ht, indicator_of_mem ht,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht0 a) hr.le, ← Real.rpow_mul ht0]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.zero_rpow_of_pos hr]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
      hmeas.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, one_div]
  simp only [eNorm_eq_self, hpt]
  rw [lintegral_indicator (hs.inter measurableSet_Ioi)]

/-- For conjugate exponents `p`, `q` and `ε < 1 - 1/p`, both `1 - ε q` and `(1 - ε) p - 1` are
positive. -/
private theorem one_sub_mul_pos {p q ε : ℝ} (hpq : p.HolderConjugate q) (hε : ε < 1 - p⁻¹) :
    0 < 1 - ε * q ∧ 0 < (1 - ε) * p - 1 := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hεq : ε < q⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  have h1 := mul_lt_mul_of_pos_right hεq hq
  have h2 := mul_lt_mul_of_pos_right (show p⁻¹ < 1 - ε by linarith) hp
  rw [inv_mul_cancel₀ hq.ne'] at h1
  rw [inv_mul_cancel₀ hp.ne'] at h2
  exact ⟨by linarith, by linarith⟩

/-- The real identity behind `muckenhouptConst_rpow`: the `X`-dependence of the two factors
cancels. -/
private theorem rpow_mul_rpow_eq {p q ε X : ℝ} (hpq : p.HolderConjugate q) (hε : ε < 1 - p⁻¹)
    (hX : 0 < X) :
    (X ^ (-ε * q + 1) / (-ε * q + 1)) ^ q⁻¹ *
        (X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1)) ^ p⁻¹ =
      (1 - ε * q) ^ (-q⁻¹) * ((1 - ε) * p - 1) ^ (-p⁻¹) := by
  obtain ⟨hα, hβ⟩ := one_sub_mul_pos hpq hε
  have hα' : -ε * q + 1 = 1 - ε * q := by ring
  have hexp : (1 - ε * q) * q⁻¹ + ((ε - 1) * p + 1) * p⁻¹ = 0 := by
    have hq1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hpq.symm.pos.ne'
    have hp1 : p * p⁻¹ = 1 := mul_inv_cancel₀ hpq.pos.ne'
    linear_combination (-ε) * hq1 + (ε - 1) * hp1 + hpq.inv_add_inv_eq_one
  have hu : (X ^ (1 - ε * q) / (1 - ε * q)) ^ q⁻¹ =
      X ^ ((1 - ε * q) * q⁻¹) / (1 - ε * q) ^ q⁻¹ := by
    rw [Real.div_rpow (Real.rpow_nonneg hX.le _) hα.le, ← Real.rpow_mul hX.le]
  have hv : (X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1)) ^ p⁻¹ =
      X ^ (((ε - 1) * p + 1) * p⁻¹) / ((1 - ε) * p - 1) ^ p⁻¹ := by
    rw [Real.div_rpow (Real.rpow_nonneg hX.le _) hβ.le, ← Real.rpow_mul hX.le]
  have hXX : X ^ ((1 - ε * q) * q⁻¹) * X ^ (((ε - 1) * p + 1) * p⁻¹) = 1 := by
    rw [← Real.rpow_add hX, hexp, Real.rpow_zero]
  rw [hα', hu, hv, div_mul_div_comm, hXX, Real.rpow_neg hα.le, Real.rpow_neg hβ.le, one_div,
    mul_inv]

/-- For the power weights `u = t^(-ε)` and `v = t^(ε - 1)` on `(0, ∞)`, conjugate exponents `p`
and `q` and `ε < 1 - 1/p`, the Muckenhoupt constant is
`(1 - ε q)^(-1/q) ((1 - ε) p - 1)^(-1/p)`. -/
theorem muckenhouptConst_rpow {p q ε : ℝ} (hpq : p.HolderConjugate q) (hε : ε < 1 - p⁻¹) :
    muckenhouptConst ((Set.Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ (-ε)))
        ((Set.Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ (ε - 1))) (ENNReal.ofReal q)
        (ENNReal.ofReal p) =
      ENNReal.ofReal ((1 - ε * q) ^ (-q⁻¹) * ((1 - ε) * p - 1) ^ (-p⁻¹)) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨hα, hβ⟩ := one_sub_mul_pos hpq hε
  -- The two factors for `X > 0`, and the first factor for `X ≤ 0`.
  have hU : ∀ X : ℝ, 0 < X → eLpNorm ((Iic X).indicator
      ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ (-ε)))) (ENNReal.ofReal q) =
        ENNReal.ofReal (X ^ (-ε * q + 1) / (-ε * q + 1)) ^ q⁻¹ := fun X hX ↦ by
    rw [eLpNorm_indicator_rpow hq measurableSet_Iic, Iic_inter_Ioi,
      ← setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_ofReal_rpow_Ioo (by linarith) hX.le]
  have hU0 : ∀ X : ℝ, X ≤ 0 → eLpNorm ((Iic X).indicator
      ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ (-ε)))) (ENNReal.ofReal q) = 0 :=
    fun X hX ↦ by
      rw [eLpNorm_indicator_rpow hq measurableSet_Iic, Iic_inter_Ioi,
        Ioc_eq_empty (not_lt.2 hX), Measure.restrict_empty, lintegral_zero_measure,
        ENNReal.zero_rpow_of_pos (inv_pos.2 hq)]
  have hV : ∀ X : ℝ, 0 < X → eLpNorm ((Ioi X).indicator
      ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (t ^ (ε - 1)))) (ENNReal.ofReal p) =
        ENNReal.ofReal (X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1)) ^ p⁻¹ := fun X hX ↦ by
    have hneg : -X ^ ((ε - 1) * p + 1) / ((ε - 1) * p + 1) =
        X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1) := by
      rw [neg_div, ← div_neg]
      congr 1
      ring
    rw [eLpNorm_indicator_rpow hp measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hX.le),
      lintegral_ofReal_rpow_Ioi_of_lt (by nlinarith) hX, hneg]
  have hprod : ∀ X : ℝ, 0 < X →
      ENNReal.ofReal (X ^ (-ε * q + 1) / (-ε * q + 1)) ^ q⁻¹ *
          ENNReal.ofReal (X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1)) ^ p⁻¹ =
        ENNReal.ofReal ((1 - ε * q) ^ (-q⁻¹) * ((1 - ε) * p - 1) ^ (-p⁻¹)) := fun X hX ↦ by
    have hA : 0 ≤ X ^ (-ε * q + 1) / (-ε * q + 1) :=
      div_nonneg (Real.rpow_nonneg hX.le _) (by linarith)
    have hB : 0 ≤ X ^ ((ε - 1) * p + 1) / ((1 - ε) * p - 1) :=
      div_nonneg (Real.rpow_nonneg hX.le _) hβ.le
    rw [ENNReal.ofReal_rpow_of_nonneg hA (inv_pos.2 hq).le,
      ENNReal.ofReal_rpow_of_nonneg hB (inv_pos.2 hp).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _), rpow_mul_rpow_eq hpq hε hX]
  rw [muckenhouptConst_def]
  refine le_antisymm (iSup_le fun X ↦ ?_) (le_iSup_of_le 1 ?_)
  · rcases le_or_gt X 0 with hX | hX
    · rw [hU0 X hX, zero_mul]
      exact zero_le
    · rw [hU X hX, hV X hX, hprod X hX]
  · rw [hU 1 one_pos, hV 1 one_pos, hprod 1 one_pos]

end TauCeti
