/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Holder
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.EssSup.Iic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# The weighted Hardy operator and the Muckenhoupt constant

For weights `u, v : ℝ → ℝ≥0∞` the weighted Hardy operator is
`(T f)(x) = v(x) ∫_{t ≤ x} u(t) f(t) dt`, and the Muckenhoupt constant of the pair of weights, for
the exponent `p'` conjugate to the source exponent and the target exponent `q`, is
`A = sup_X ‖u 1_{(-∞, X]}‖_{p'} ‖v 1_{(X, ∞)}‖_q`.

For the power weights `u = t^(-ε)` and `v = t^(ε - 1)` on `(0, ∞)`, conjugate exponents `p` and
`q` and `ε < 1 - 1/p`, the product `‖u 1_{(-∞, X]}‖_q ‖v 1_{(X, ∞)}‖_p` is the same for every
`X > 0`, so the Muckenhoupt constant is `(1 - ε q)^(-1/q) ((1 - ε) p - 1)^(-1/p)`.

The constant characterizes the boundedness of the operator: for `1 ≤ p ≤ q ≤ ∞`, `T` is bounded
from `L^p` to `L^q` exactly when `A < ∞`, with `A ≤ ‖T‖ ≤ 4 A` (Edmunds–Evans, Theorem 2.2.1, for
`1 < p ≤ q < ∞`).

Every bound `‖T f‖_q ≤ C ‖f‖_p` of the operator dominates the Muckenhoupt constant. For `x > X`,
`T f(x) ≥ v(x) ∫_{t ≤ X} u f`, so `‖v 1_{(X, ∞)}‖_q ∫ u 1_{(-∞, X]} f ≤ C ‖f‖_p` for every `f`.
By the duality of `L^p` and `L^{p'}`
(`AEMeasurable.eLpNorm_le_of_forall_lintegral_mul_le`), when `C < ∞` and
`‖v 1_{(X, ∞)}‖_q ≠ 0` this bounds `‖u 1_{(-∞, X]}‖_{p'}` by `C / ‖v 1_{(X, ∞)}‖_q`, which is the
product bound `‖u 1_{(-∞, X]}‖_{p'} ‖v 1_{(X, ∞)}‖_q ≤ C`. The product bound holds trivially when
`C = ∞`, and when `‖v 1_{(X, ∞)}‖_q = 0`, where the product is `0`.

From `L¹`, the Muckenhoupt constant `A` with the exponent `∞` on `u` bounds the operator: for
almost everywhere measurable `u`, `v`, `f` and `1 ≤ q`, `‖T f‖_q ≤ A ‖f‖₁`. For `q < ∞` this is
Minkowski's integral inequality (`TauCeti.lintegral_mul_setLIntegral_rpow_le`),
`‖T f‖_q ≤ ∫ u(t) f(t) ‖v 1_{[t, ∞)}‖_q dt`, together with the bound
`u t ≤ ‖u 1_{(-∞, t]}‖_∞` for almost every `t` (`TauCeti.ae_le_eLpNorm_top_indicator_Iic`).

For every `p ≤ q` the bound is `‖T f‖_q ≤ 4 A ‖f‖_p`. For `q < ∞` cut the line by the dyadic levels
of `F x = ∫_{t ≤ x} u f` into the intervals `E k = {2 ^ k < F ≤ 2 ^ (k + 1)}`. If `X` is the last
point with `F X = 2 ^ (k + 1)`, then Hölder's inequality on `E k` gives
`2 ^ k = ∫_{E k} u f ≤ ‖u 1_{(-∞, X]}‖_{p'} ‖f 1_{E k}‖_p`, while `T f ≤ 2 ^ (k + 2) v` on
`E (k + 1) ⊆ (X, ∞)`. So `‖T f 1_{E (k + 1)}‖_q ≤ 4 A ‖f 1_{E k}‖_p`, and the `q`-th powers of these
bounds add up because `p ≤ q` (`TauCeti.tsum_eLpNorm_indicator_rpow_le`). For `q = ∞` Hölder's
inequality on `(-∞, s]`, for rational `s < x`, bounds `T f(x)` for almost every `x`, with the
constant `A` in place of `4 A`. Measurability of the weights and of `f` is not needed: if
`A ‖f‖_p < ∞`, then `v` is almost everywhere measurable where `F ≠ 0`.

## Main results

* `TauCeti.weightedHardyOp`: the weighted Hardy operator, with `TauCeti.weightedHardyOp_def` and
  its measurability `TauCeti.aemeasurable_weightedHardyOp`.
* `TauCeti.muckenhouptConst`: the Muckenhoupt constant, with `TauCeti.muckenhouptConst_def`,
  `TauCeti.le_muckenhouptConst` and `TauCeti.muckenhouptConst_le_iff`.
* `TauCeti.muckenhouptConst_rpow`: the Muckenhoupt constant of the power weights.
* `TauCeti.muckenhouptConst_le`: necessity of the Muckenhoupt condition, `A ≤ C` for every bound
  `‖T f‖_q ≤ C ‖f‖_p` of the operator.
* `TauCeti.eLpNorm_weightedHardyOp_le_of_one`: `‖T f‖_q ≤ A ‖f‖₁` for `1 ≤ q`, with the exponent
  `∞` on `u`.
* `TauCeti.eLpNorm_weightedHardyOp_le`: sufficiency of the Muckenhoupt condition,
  `‖T f‖_q ≤ 4 A ‖f‖_p` for conjugate `p`, `p'` and `p ≤ q`.
* `TauCeti.eLpNorm_top_weightedHardyOp_le`: for `q = ∞`, `‖T f‖_∞ ≤ A ‖f‖_p`.

## References

* D. E. Edmunds, W. D. Evans, *Hardy Operators, Function Spaces and Embeddings*, Springer, 2004,
  (2.1.5), Theorem 2.2.1, (2.2.3), pp. 12–14, and Remark 2.2.3, p. 15.
* A. A. Balinsky, W. D. Evans, R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, (1.2.6) and (1.2.10), pp. 5–6, and p. 8.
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

/-- Each term of the supremum is at most the Muckenhoupt constant. -/
theorem le_muckenhouptConst (u v : ℝ → ℝ≥0∞) (p' q : ℝ≥0∞) (X : ℝ) :
    eLpNorm ((Iic X).indicator u) p' * eLpNorm ((Ioi X).indicator v) q ≤
      muckenhouptConst u v p' q :=
  le_iSup (fun X ↦ eLpNorm ((Iic X).indicator u) p' * eLpNorm ((Ioi X).indicator v) q) X

/-- The Muckenhoupt constant is at most `C` exactly when every term of the supremum is. -/
theorem muckenhouptConst_le_iff {u v : ℝ → ℝ≥0∞} {p' q C : ℝ≥0∞} :
    muckenhouptConst u v p' q ≤ C ↔
      ∀ X, eLpNorm ((Iic X).indicator u) p' * eLpNorm ((Ioi X).indicator v) q ≤ C :=
  iSup_le_iff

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
and `q` and `ε < 1 - 1/p`, the Muckenhoupt constant for `T : L^p → L^p`, with the `u` norm in
`L^q` (`q = p'`) and the `v` norm in `L^p`, is `(1 - ε q)^(-1/q) ((1 - ε) p - 1)^(-1/p)`. -/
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
  refine le_antisymm (muckenhouptConst_le_iff.2 fun X ↦ ?_)
    ((le_of_eq ?_).trans (le_muckenhouptConst _ _ _ _ 1))
  · rcases le_or_gt X 0 with hX | hX
    · rw [hU0 X hX, zero_mul]
      exact zero_le
    · rw [hU X hX, hV X hX, hprod X hX]
  · rw [hU 1 one_pos, hV 1 one_pos, hprod 1 one_pos]

/-- For `x > X`, the weighted Hardy operator at `x` is at least `v x ∫_{t ≤ X} u f`; so
`1_{(X, ∞)} v · ∫ 1_{(-∞, X]} u f ≤ T f` everywhere. -/
private theorem indicator_mul_lintegral_le_weightedHardyOp (u v f : ℝ → ℝ≥0∞) (X x : ℝ) :
    (Ioi X).indicator v x * ∫⁻ t, (Iic X).indicator u t * f t ≤ weightedHardyOp u v f x := by
  by_cases hx : x ∈ Ioi X
  · have hI : ∫⁻ t, (Iic X).indicator u t * f t = ∫⁻ t in Iic X, u t * f t := by
      simp_rw [← indicator_mul_left]
      exact lintegral_indicator measurableSet_Iic _
    rw [indicator_of_mem hx, weightedHardyOp_def, hI]
    gcongr
    exact (mem_Ioi.1 hx).le
  · rw [indicator_of_notMem hx, zero_mul]
    exact zero_le

/-- Testing a bound of the weighted Hardy operator on `f`:
`‖1_{(X, ∞)} v‖_q ∫ 1_{(-∞, X]} u f ≤ C ‖f‖_p`. -/
private theorem eLpNorm_mul_lintegral_le {u v : ℝ → ℝ≥0∞} (hv : AEMeasurable v) {p q C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f →
      eLpNorm (weightedHardyOp u v f) q ≤ C * eLpNorm f p)
    (X : ℝ) {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f) :
    eLpNorm ((Ioi X).indicator v) q * ∫⁻ t, (Iic X).indicator u t * f t ≤ C * eLpNorm f p := by
  have hV := (hv.indicator (measurableSet_Ioi (a := X))).aestronglyMeasurable
  calc eLpNorm ((Ioi X).indicator v) q * ∫⁻ t, (Iic X).indicator u t * f t
      = eLpNorm (fun x ↦ (∫⁻ t, (Iic X).indicator u t * f t) * (Ioi X).indicator v x) q := by
        rw [eLpNorm_const_mul_ennreal hV, mul_comm]
    _ ≤ eLpNorm (weightedHardyOp u v f) q := by
        refine eLpNorm_mono_eNorm ((hV.aemeasurable.const_mul _).aestronglyMeasurable) fun x ↦ ?_
        simp only [eNorm_eq_self]
        rw [mul_comm]
        exact indicator_mul_lintegral_le_weightedHardyOp u v f X x
    _ ≤ C * eLpNorm f p := hC f hf

/-- **Necessity of the Muckenhoupt condition**: every bound `‖T f‖_q ≤ C ‖f‖_p` of the weighted
Hardy operator dominates the Muckenhoupt constant. -/
theorem muckenhouptConst_le {u v : ℝ → ℝ≥0∞} (hu : AEMeasurable u) (hv : AEMeasurable v)
    {p p' q : ℝ≥0∞} [p.HolderConjugate p'] {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f →
      eLpNorm (weightedHardyOp u v f) q ≤ C * eLpNorm f p) :
    muckenhouptConst u v p' q ≤ C := by
  refine muckenhouptConst_le_iff.2 fun X ↦ ?_
  set U := (Iic X).indicator u
  set V := (Ioi X).indicator v
  rcases eq_or_ne C ⊤ with rfl | hCtop
  · exact le_top
  rcases eq_or_ne (eLpNorm V q) 0 with hV0 | hV0
  · rw [hV0, mul_zero]
    exact zero_le
  -- Testing the bound gives `∫ U f ≤ (C / ‖V‖_q) ‖f‖_p`; duality turns it into `‖U‖_{p'}`.
  have hdual : eLpNorm U p' ≤ C / eLpNorm V q := by
    refine (hu.indicator measurableSet_Iic).eLpNorm_le_of_forall_lintegral_mul_le (p := p)
      fun f hf hfp ↦ ?_
    rw [← ENNReal.mul_div_right_comm,
      ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inr (ENNReal.mul_ne_top hCtop hfp)), mul_comm]
    exact eLpNorm_mul_lintegral_le hv hC X hf
  rwa [← ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inr hCtop)]

/-- The integral `∫_{t ≤ x} u f` is measurable in `x`, for every `u` and `f`. -/
private theorem measurable_setLIntegral_Iic_mul (u f : ℝ → ℝ≥0∞) :
    Measurable fun x : ℝ ↦ ∫⁻ t in Iic x, u t * f t :=
  Monotone.measurable fun _ _ hab ↦ lintegral_mono_set (Iic_subset_Iic.2 hab)

/-- If `v` is almost everywhere measurable for a measure `μ`, then so is the weighted Hardy
operator `T f`, for every `u` and `f`. -/
theorem aemeasurable_weightedHardyOp {μ : Measure ℝ} {u v f : ℝ → ℝ≥0∞} (hv : AEMeasurable v μ) :
    AEMeasurable (weightedHardyOp u v f) μ :=
  hv.mul (measurable_setLIntegral_Iic_mul u f).aemeasurable

/-- For almost every `t`, `u t ‖1_{(t, ∞)} v‖_q` is at most the Muckenhoupt constant with the
exponent `∞` on `u`. -/
private theorem ae_mul_eLpNorm_le_muckenhouptConst (u v : ℝ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∀ᵐ t, u t * eLpNorm ((Ioi t).indicator v) q ≤ muckenhouptConst u v ⊤ q :=
  (ae_le_eLpNorm_top_indicator_Iic u).mono fun t ht ↦
    (mul_le_mul_of_nonneg_right ht zero_le).trans (le_muckenhouptConst u v ⊤ q t)

/-- Hölder's inequality for the integral inside the weighted Hardy operator: for `S ⊆ (-∞, X]`,
`∫_S u f ≤ ‖u 1_{(-∞, X]}‖_{p'} ‖f 1_S‖_p`. -/
private theorem setLIntegral_mul_le_eLpNorm_indicator_Iic (u f : ℝ → ℝ≥0∞) {p p' : ℝ≥0∞}
    [p.HolderConjugate p'] {X : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hSX : S ⊆ Iic X) :
    ∫⁻ t in S, u t * f t ≤ eLpNorm ((Iic X).indicator u) p' * eLpNorm (S.indicator f) p := by
  have : p'.HolderTriple p 1 := ENNReal.HolderTriple.symm
  calc ∫⁻ t in S, u t * f t = ∫⁻ t, ((Iic X).indicator u * S.indicator f) t := by
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ S
        · simp [ht, hSX ht]
        · simp [ht]
    _ ≤ eLpNorm ((Iic X).indicator u * S.indicator f) 1 := by
        simpa only [eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := (Iic X).indicator u * S.indicator f)
    _ ≤ eLpNorm ((Iic X).indicator u) p' volume * eLpNorm (S.indicator f) p volume :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos

/-- The integral `∫_{t ≤ x} g` is continuous from the left: if it exceeds `b`, so does
`∫_{t ≤ s} g` for some rational `s < x`. -/
private theorem exists_rat_lt_lt_setLIntegral_Iic {g : ℝ → ℝ≥0∞} {b : ℝ≥0∞} {x : ℝ}
    (hb : b < ∫⁻ t in Iic x, g t) : ∃ s : ℚ, (s : ℝ) < x ∧ b < ∫⁻ t in Iic (s : ℝ), g t := by
  obtain ⟨t, htb, htx⟩ := (((volume.isLeftContinuous_setLIntegral_Iic g x).eventually
    (lt_mem_nhds hb)).and eventually_mem_nhdsWithin).exists
  obtain ⟨s, hts, hsx⟩ := exists_rat_btwn (mem_Iio.1 htx)
  exact ⟨s, hsx, htb.trans_le (lintegral_mono_set (Iic_subset_Iic.2 hts.le))⟩

/-- If `A ‖f‖_p < ∞`, then `v` is almost everywhere measurable on the set where
`∫_{t ≤ x} u f ≠ 0`. -/
private theorem aemeasurable_indicator_of_ne_top {u v f : ℝ → ℝ≥0∞} {p p' q : ℝ≥0∞}
    [p.HolderConjugate p'] (hA : muckenhouptConst u v p' q * eLpNorm f p ≠ ⊤) :
    AEMeasurable ({x : ℝ | ∫⁻ t in Iic x, u t * f t ≠ 0}.indicator v) := by
  have hS : {x : ℝ | ∫⁻ t in Iic x, u t * f t ≠ 0} =
      ⋃ s : {s : ℚ // ∫⁻ t in Iic (s : ℝ), u t * f t ≠ 0}, Ioi (s : ℝ) := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_Ioi, Subtype.exists, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨s, hs, hsx⟩ h ↦ hs ?_⟩
    · obtain ⟨s, hsx, hs⟩ := exists_rat_lt_lt_setLIntegral_Iic (pos_iff_ne_zero.2 hx)
      exact ⟨s, hs.ne', hsx⟩
    · exact nonpos_iff_eq_zero.1 (h ▸ lintegral_mono_set (Iic_subset_Iic.2 hsx.le))
  rw [hS, aemeasurable_indicator_iff (.iUnion fun _ ↦ measurableSet_Ioi), aemeasurable_iUnion_iff]
  intro s
  rw [← aemeasurable_indicator_iff measurableSet_Ioi]
  -- `‖u 1_{(-∞, s]}‖_{p'} ‖f‖_p ≠ 0` and its product with `‖v 1_{(s, ∞)}‖_q` is finite.
  have h0 : eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p ≠ 0 := fun h ↦ by
    have hle := setLIntegral_mul_le_eLpNorm_indicator_Iic (p := p) (p' := p') u f
      (measurableSet_Iic (a := (s : ℝ))) subset_rfl
    refine s.property (nonpos_iff_eq_zero.1 (hle.trans (le_of_le_of_eq ?_ h)))
    gcongr
    exact eLpNorm_indicator_le f measurableSet_Iic.nullMeasurableSet
  have hle : eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p *
      eLpNorm ((Ioi (s : ℝ)).indicator v) q ≤ muckenhouptConst u v p' q * eLpNorm f p := by
    rw [mul_right_comm]
    gcongr
    exact le_muckenhouptConst u v p' q s
  have hne : eLpNorm ((Ioi (s : ℝ)).indicator v) q ≠ ⊤ := fun h ↦
    hA (top_unique (by rwa [h, ENNReal.mul_top h0] at hle))
  exact (aestronglyMeasurable_of_eLpNorm_ne_top hne).aemeasurable

/-- A bound `‖T f‖_q ≤ C A ‖f‖_p` for almost everywhere measurable `v` holds for every `v`: the
operator and the bound only see `v` where `∫_{t ≤ x} u f ≠ 0`. -/
private theorem eLpNorm_weightedHardyOp_le_of_forall_aemeasurable {u v f : ℝ → ℝ≥0∞}
    {p p' q C : ℝ≥0∞} [p.HolderConjugate p'] (hC : C ≠ 0)
    (h : ∀ w : ℝ → ℝ≥0∞, AEMeasurable w →
      eLpNorm (weightedHardyOp u w f) q ≤ C * (muckenhouptConst u w p' q * eLpNorm f p)) :
    eLpNorm (weightedHardyOp u v f) q ≤ C * (muckenhouptConst u v p' q * eLpNorm f p) := by
  rcases eq_or_ne (muckenhouptConst u v p' q * eLpNorm f p) ⊤ with hA | hA
  · rw [hA, ENNReal.mul_top hC]
    exact le_top
  set S : Set ℝ := {x | ∫⁻ t in Iic x, u t * f t ≠ 0}
  have hS : MeasurableSet S :=
    measurable_setLIntegral_Iic_mul u f (measurableSet_singleton 0).compl
  have hT : weightedHardyOp u v f = weightedHardyOp u (S.indicator v) f := by
    funext x
    by_cases hx : x ∈ S
    · simp only [weightedHardyOp_def, indicator_of_mem hx]
    · simp only [weightedHardyOp_def, not_not.1 hx, mul_zero]
  rw [hT]
  refine (h _ (aemeasurable_indicator_of_ne_top hA)).trans ?_
  gcongr
  refine (muckenhouptConst_le_iff).2 fun X ↦ le_trans ?_ (le_muckenhouptConst u v p' q X)
  gcongr
  rw [indicator_indicator, inter_comm, ← indicator_indicator]
  exact eLpNorm_indicator_le _ hS.nullMeasurableSet

/-- **The weighted Hardy operator into `L^∞`**: for conjugate exponents `p` and `p'`,
`‖T f‖_∞ ≤ A ‖f‖_p`, with `A` the Muckenhoupt constant with the exponent `∞` on `v`. -/
theorem eLpNorm_top_weightedHardyOp_le {u v f : ℝ → ℝ≥0∞} {p p' : ℝ≥0∞} [p.HolderConjugate p'] :
    eLpNorm (weightedHardyOp u v f) ⊤ ≤ muckenhouptConst u v p' ⊤ * eLpNorm f p := by
  rw [← one_mul (_ * _)]
  refine eLpNorm_weightedHardyOp_le_of_forall_aemeasurable one_ne_zero fun v hv ↦ ?_
  rw [one_mul]
  set F : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Iic x, u t * f t
  have hvs : ∀ᵐ x, ∀ s : ℚ, (Ioi (s : ℝ)).indicator v x ≤ eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ :=
    ae_all_iff.2 fun s ↦ ae_le_eLpNormEssSup.mono fun x hx ↦
      (eNorm_eq_self (x := (Ioi (s : ℝ)).indicator v x) ▸ hx).trans eLpNormEssSup_le_eLpNorm_top
  rw [eLpNorm_exponent_top (aemeasurable_weightedHardyOp (u := u) (f := f) hv).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hvs] with x hx
  -- `F x` is the supremum of `F s` over the rational `s < x`.
  have hsup : F x ≤ ⨆ s : {s : ℚ // (s : ℝ) < x}, F s := by
    refine le_of_forall_lt fun b hb ↦ ?_
    obtain ⟨s, hsx, hs⟩ := exists_rat_lt_lt_setLIntegral_Iic hb
    exact hs.trans_le (le_iSup (fun s : {s : ℚ // (s : ℝ) < x} ↦ F s) ⟨s, hsx⟩)
  rw [eNorm_eq_self, weightedHardyOp_def]
  refine (mul_le_mul_of_nonneg_left hsup zero_le).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun s ↦ ?_
  calc v x * F s ≤ eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ *
        (eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p) := by
        refine mul_le_mul' (by simpa only [indicator_of_mem (mem_Ioi.2 s.property)] using hx s) ?_
        exact (setLIntegral_mul_le_eLpNorm_indicator_Iic u f measurableSet_Iic subset_rfl).trans
          (mul_le_mul_of_nonneg_left (eLpNorm_indicator_le f measurableSet_Iic.nullMeasurableSet)
            zero_le)
    _ = eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ *
        eLpNorm f p := by ring
    _ ≤ muckenhouptConst u v p' ⊤ * eLpNorm f p volume := by
        gcongr
        exact le_muckenhouptConst u v p' ⊤ s

/-- **The weighted Hardy operator from `L¹`**: for `1 ≤ q`, `‖T f‖_q ≤ A ‖f‖₁` with `A` the
Muckenhoupt constant with the exponent `∞` on `u`. -/
theorem eLpNorm_weightedHardyOp_le_of_one {u v f : ℝ → ℝ≥0∞} (hu : AEMeasurable u)
    (hv : AEMeasurable v) (hf : AEMeasurable f) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (weightedHardyOp u v f) q ≤ muckenhouptConst u v ⊤ q * eLpNorm f 1 := by
  have hT := (aemeasurable_weightedHardyOp (u := u) (f := f) hv).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · simpa only [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, eNorm_eq_self] using
      eLpNorm_top_weightedHardyOp_le (u := u) (f := f) (p := 1) (p' := ⊤)
  set r := q.toReal
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hqtop hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set A := muckenhouptConst u v ⊤ q
  -- Minkowski's integral inequality for the relation `x ≤ t`.
  have hmink := lintegral_mul_setLIntegral_rpow_le (R := fun t x : ℝ ↦ x ≤ t)
    (measurableSet_le measurable_snd measurable_fst) (hv.pow_const r) (hu.mul hf) hr
  -- The inner norms: `(∫_{t ≥ x} v^r)^(1/r) = ‖1_{(x, ∞)} v‖_q`.
  have hinner : ∀ x, (∫⁻ t, {t | x ≤ t}.indicator (fun t ↦ v t ^ r) t) ^ r⁻¹ =
      eLpNorm ((Ioi x).indicator v) q := fun x ↦ by
    have h1 : ∫⁻ t, {t | x ≤ t}.indicator (fun t ↦ v t ^ r) t = ∫⁻ t in Ioi x, v t ^ r := by
      rw [Ici_def, lintegral_indicator (measurableSet_Ici (a := x)),
        setLIntegral_congr Ioi_ae_eq_Ici]
    have h2 : eLpNorm ((Ioi x).indicator v) q = (∫⁻ t in Ioi x, v t ^ r) ^ r⁻¹ := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_Ioi (a := x)).nullMeasurableSet,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hv.aestronglyMeasurable.restrict, one_div]
      simp only [eNorm_eq_self, r]
    rw [h1, h2]
  have hTr : ∀ t, weightedHardyOp u v f t ^ r =
      v t ^ r * (∫⁻ x in {x | x ≤ t}, u x * f x) ^ r := fun t ↦ by
    rw [weightedHardyOp_def, Iic_def, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  have hpt : ∀ᵐ x, u x * f x * eLpNorm ((Ioi x).indicator v) q ≤ A * f x :=
    (ae_mul_eLpNorm_le_muckenhouptConst u v q).mono fun x hx ↦ by
      rw [mul_right_comm]
      gcongr
  calc eLpNorm (weightedHardyOp u v f) q
      = (∫⁻ t, v t ^ r * (∫⁻ x in {x | x ≤ t}, u x * f x) ^ r) ^ r⁻¹ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hT, one_div]
        simp only [eNorm_eq_self, hTr, r]
    _ ≤ ((∫⁻ x, u x * f x * (∫⁻ t, {t | x ≤ t}.indicator (fun t ↦ v t ^ r) t) ^ r⁻¹) ^ r)
          ^ r⁻¹ := ENNReal.rpow_le_rpow hmink (inv_nonneg.2 hr0.le)
    _ = ∫⁻ x, u x * f x * eLpNorm ((Ioi x).indicator v) q := by
        rw [ENNReal.rpow_rpow_inv hr0.ne']
        simp only [hinner]
    _ ≤ ∫⁻ x, A * f x := by
        refine lintegral_mono_ae ?_
        exact hpt
    _ = A * ∫⁻ x, f x := lintegral_const_mul'' _ hf

/-- The sets on which a function `F` lies in the dyadic intervals `(2 ^ k, 2 ^ (k + 1)]`, for
integers `k`, are pairwise disjoint. -/
private theorem pairwise_disjoint_preimage_Ioc_two_zpow (F : ℝ → ℝ≥0∞) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦
      F ⁻¹' Ioc ((2 : ℝ≥0∞) ^ k) (2 ^ (k + 1))) := fun _ _ hij ↦
  ((ENNReal.monotone_zpow ENNReal.one_lt_two.le).pairwise_disjoint_on_Ioc_succ hij).preimage F

/-- If `h` vanishes almost everywhere where `F` is `0` or `∞`, then its integral is at most the sum
of its integrals over the sets where `F` lies in the dyadic intervals `(2 ^ (k + 1), 2 ^ (k + 2)]`,
for integers `k`. -/
private theorem lintegral_le_tsum_setLIntegral_preimage_Ioc_two_zpow {F h : ℝ → ℝ≥0∞}
    (hh : ∀ᵐ x, F x = 0 ∨ F x = ⊤ → h x = 0) :
    ∫⁻ x, h x ≤ ∑' k : ℤ,
      ∫⁻ x in F ⁻¹' Ioc ((2 : ℝ≥0∞) ^ (k + 1)) (2 ^ (k + 1 + 1)), h x := by
  refine (lintegral_mono_ae (g := (⋃ k : ℤ,
    F ⁻¹' Ioc ((2 : ℝ≥0∞) ^ (k + 1)) (2 ^ (k + 1 + 1))).indicator h) ?_).trans
      ((lintegral_indicator_le _ _).trans (lintegral_iUnion_le _ h))
  filter_upwards [hh] with x hx
  refine le_indicator_apply (fun _ ↦ le_rfl) fun hxU ↦ ?_
  by_contra! h0
  replace h0 := h0.ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_mem_Ioc_zpow (fun h ↦ h0 (hx (.inl h)))
    (fun h ↦ h0 (hx (.inr h))) ENNReal.one_lt_two
  refine hxU (mem_iUnion.2 ⟨n - 1, ?_⟩)
  rw [mem_preimage, sub_add_cancel]
  exact hn

/-- If `A ‖f‖_p < ∞`, then almost everywhere `v` vanishes where `∫_{t ≤ x} u f = ∞`. -/
private theorem ae_eq_zero_of_setLIntegral_Iic_eq_top {u v f : ℝ → ℝ≥0∞} {p p' q : ℝ≥0∞}
    [p.HolderConjugate p'] (hq : q ≠ 0)
    (hA : muckenhouptConst u v p' q * eLpNorm f p ≠ ⊤) :
    ∀ᵐ x, ∫⁻ t in Iic x, u t * f t = ⊤ → v x = 0 := by
  set F : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Iic x, u t * f t
  -- If `F s = ∞`, then `‖u 1_{(-∞, s]}‖_{p'} ‖f‖_p = ∞`, hence `‖v 1_{(s, ∞)}‖_q = 0`.
  have hvs : ∀ᵐ x, ∀ s : ℚ, F s = ⊤ → (Ioi (s : ℝ)).indicator v x = 0 := by
    refine ae_all_iff.2 fun s ↦ ?_
    by_cases hs : F s = ⊤
    swap
    · exact .of_forall fun x h ↦ (hs h).elim
    have htop : eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p = ⊤ := by
      refine top_unique (hs.symm.trans_le ((setLIntegral_mul_le_eLpNorm_indicator_Iic (p := p)
        (p' := p') u f measurableSet_Iic subset_rfl).trans ?_))
      gcongr
      exact eLpNorm_indicator_le f measurableSet_Iic.nullMeasurableSet
    have hzero : eLpNorm ((Ioi (s : ℝ)).indicator v) q = 0 := by
      by_contra h0
      refine hA (top_unique ?_)
      calc (⊤ : ℝ≥0∞) = eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p *
            eLpNorm ((Ioi (s : ℝ)).indicator v) q := by rw [htop, ENNReal.top_mul h0]
        _ = eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm ((Ioi (s : ℝ)).indicator v) q *
            eLpNorm f p := by ring
        _ ≤ muckenhouptConst u v p' q * eLpNorm f p volume := by
            gcongr
            exact le_muckenhouptConst u v p' q s
    exact ((eLpNorm_eq_zero_iff hq).1 hzero).mono fun x hx _ ↦ hx
  -- At most one point `x` with `F x = ∞` has `F s < ∞` for every `s < x`.
  have hN : {x | F x = ⊤ ∧ ∀ s < x, F s ≠ ⊤}.Subsingleton := fun x hx y hy ↦
    le_antisymm (le_of_not_gt fun h ↦ hx.2 y h hy.1) (le_of_not_gt fun h ↦ hy.2 x h hx.1)
  filter_upwards [hvs, hN.countable.ae_notMem volume] with x hx hxN hFx
  obtain ⟨t, htx, ht⟩ : ∃ t < x, F t = ⊤ := by
    by_contra! h
    exact hxN ⟨hFx, h⟩
  obtain ⟨s, hts, hsx⟩ := exists_rat_btwn htx
  have hFs : F s = ⊤ := top_unique (ht ▸ lintegral_mono_set (Iic_subset_Iic.2 hts.le))
  simpa only [indicator_of_mem (mem_Ioi.2 hsx)] using hx s hFs

/-- The dyadic step of the Muckenhoupt criterion. Let `F x = ∫_{t ≤ x} u f`. The `L^q` norm of the
weighted Hardy operator on `{2^(k+1) < F ≤ 2^(k+2)}` is at most `4 A` times the `L^p` norm of `f`
on `{2^k < F ≤ 2^(k+1)}`. -/
private theorem setLIntegral_weightedHardyOp_rpow_le {u v f : ℝ → ℝ≥0∞} (hv : AEMeasurable v)
    {p p' q : ℝ≥0∞} [p.HolderConjugate p'] (hq0 : q ≠ 0) (hq : q ≠ ⊤) (k : ℤ) :
    ∫⁻ x in (fun x ↦ ∫⁻ t in Iic x, u t * f t) ⁻¹' Ioc ((2 : ℝ≥0∞) ^ (k + 1)) (2 ^ (k + 1 + 1)),
        weightedHardyOp u v f x ^ q.toReal ≤
      (4 * muckenhouptConst u v p' q * eLpNorm
        (((fun x ↦ ∫⁻ t in Iic x, u t * f t) ⁻¹' Ioc ((2 : ℝ≥0∞) ^ k) (2 ^ (k + 1))).indicator
          f) p) ^ q.toReal := by
  set F : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Iic x, u t * f t
  set E : ℤ → Set ℝ := fun k ↦ F ⁻¹' Ioc ((2 : ℝ≥0∞) ^ k) (2 ^ (k + 1))
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have h2 (k : ℤ) : (2 : ℝ≥0∞) ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [ENNReal.zpow_add two_ne_zero ENNReal.ofNat_ne_top, zpow_one, mul_two]
  have h2top (k : ℤ) : (2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.zpow_ne_top two_ne_zero ENNReal.ofNat_ne_top k
  have h2pos (k : ℤ) : 0 < (2 : ℝ≥0∞) ^ k := ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top k
  rcases (E (k + 1)).eq_empty_or_nonempty with hE | ⟨y, hy⟩
  · simp [E, hE]
  have hytop : F y ≠ ⊤ := ne_top_of_le_ne_top (h2top _) hy.2
  -- The last points `x₀ < x₁` where `F` is `2 ^ k` and `2 ^ (k + 1)`.
  obtain ⟨x₁, -, hx₁, hiff₁⟩ :=
    exists_setLIntegral_Iic_eq_and_forall_le_iff (h2pos (k + 1)) hy.1 hytop
  obtain ⟨x₀, -, hx₀, hiff₀⟩ := exists_setLIntegral_Iic_eq_and_forall_le_iff (h2pos k)
    ((h2 k ▸ ENNReal.lt_add_right (h2top k) (h2pos k).ne').trans hy.1) hytop
  have hEk : E k = Ioc x₀ x₁ := by
    ext t
    exact and_congr ((not_le.symm.trans (hiff₀ t).not).trans not_le) (hiff₁ t)
  -- `F` increases by `2 ^ k` on `E k`.
  have hinc : (2 : ℝ≥0∞) ^ k ≤
      eLpNorm ((Iic x₁).indicator u) p' * eLpNorm ((E k).indicator f) p := by
    have hIoc := setLIntegral_Ioc_eq_sub (t := x₁) (hx₀ ▸ h2top k)
    rw [hx₀, hx₁, h2, ENNReal.add_sub_cancel_right (h2top k)] at hIoc
    rw [← hIoc, hEk]
    exact setLIntegral_mul_le_eLpNorm_indicator_Iic u f measurableSet_Ioc Ioc_subset_Iic_self
  have hV := (hv.indicator (measurableSet_Ioi (a := x₁))).aestronglyMeasurable
  have hEm : MeasurableSet (E (k + 1)) :=
    measurable_setLIntegral_Iic_mul u f measurableSet_Ioc
  calc ∫⁻ x in E (k + 1), weightedHardyOp u v f x ^ q.toReal
      ≤ ∫⁻ x in E (k + 1), (4 * 2 ^ k * (Ioi x₁).indicator v x) ^ q.toReal := by
        refine setLIntegral_mono' hEm fun x hx ↦ ?_
        have hxx₁ : x ∈ Ioi x₁ := not_le.1 fun h ↦ ((hiff₁ x).2 h).not_gt hx.1
        rw [indicator_of_mem hxx₁, weightedHardyOp_def, mul_comm (v x)]
        gcongr
        refine hx.2.trans_eq ?_
        rw [h2, h2]
        ring
    _ ≤ ∫⁻ x, (4 * 2 ^ k * (Ioi x₁).indicator v x) ^ q.toReal := setLIntegral_le_lintegral _ _
    _ = (4 * 2 ^ k * eLpNorm ((Ioi x₁).indicator v) q) ^ q.toReal := by
        rw [← eLpNorm_const_mul_ennreal hV,
          ← lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq
            (hV.aemeasurable.const_mul _).aestronglyMeasurable]
        simp only [eNorm_eq_self]
    _ ≤ _ := by
        refine ENNReal.rpow_le_rpow ?_ hq'.le
        calc _ ≤ 4 * (eLpNorm ((Iic x₁).indicator u) p' * eLpNorm ((E k).indicator f) p) *
              eLpNorm ((Ioi x₁).indicator v) q := by gcongr
          _ = 4 * (eLpNorm ((Iic x₁).indicator u) p' * eLpNorm ((Ioi x₁).indicator v) q) *
              eLpNorm ((E k).indicator f) p := by ring
          _ ≤ _ := by gcongr; exact le_muckenhouptConst u v p' q x₁

/-- The main case of the Muckenhoupt criterion, for finite exponents and a finite bound: sum the
dyadic steps. -/
private theorem lintegral_weightedHardyOp_rpow_le {u v f : ℝ → ℝ≥0∞} (hv : AEMeasurable v)
    {p p' q : ℝ≥0∞} [p.HolderConjugate p'] (hp0 : p ≠ 0) (hpq : p ≤ q) (hq : q ≠ ⊤)
    (hA : muckenhouptConst u v p' q * eLpNorm f p ≠ ⊤) :
    ∫⁻ x, weightedHardyOp u v f x ^ q.toReal ≤
      (4 * muckenhouptConst u v p' q * eLpNorm f p) ^ q.toReal := by
  have hq0 : q ≠ 0 := (hp0.bot_lt.trans_le hpq).ne'
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  -- Almost everywhere, `T f` vanishes where `∫_{t ≤ x} u f` is `0` or `∞`.
  have hpt : ∀ᵐ x, ∫⁻ t in Iic x, u t * f t = 0 ∨ ∫⁻ t in Iic x, u t * f t = ⊤ →
      weightedHardyOp u v f x ^ q.toReal = 0 :=
    (ae_eq_zero_of_setLIntegral_Iic_eq_top hq0 hA).mono fun x hx h ↦ by
      rw [weightedHardyOp_def, ENNReal.rpow_eq_zero_iff_of_pos hq', mul_eq_zero]
      exact h.symm.imp hx id
  have hcut := lintegral_le_tsum_setLIntegral_preimage_Ioc_two_zpow hpt
  have hstep := setLIntegral_weightedHardyOp_rpow_le (u := u) (f := f) (p := p) (p' := p') hv hq0 hq
  have hsum := tsum_eLpNorm_indicator_rpow_le hp0 (ne_top_of_le_ne_top hq hpq)
    (ENNReal.toReal_mono hq hpq)
    (fun k : ℤ ↦ measurable_setLIntegral_Iic_mul u f
      (measurableSet_Ioc (a := (2 : ℝ≥0∞) ^ k) (b := 2 ^ (k + 1))))
    (pairwise_disjoint_preimage_Ioc_two_zpow _) f (μ := volume)
  refine hcut.trans ((tsum_le_tsum hstep).trans ?_)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hq'.le, ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum zero_le

/-- **Sufficiency of the Muckenhoupt condition**: for conjugate exponents `p` and `p'` and `p ≤ q`,
the weighted Hardy operator satisfies `‖T f‖_q ≤ 4 A ‖f‖_p`, with `A` the Muckenhoupt constant. The
exponents may be `1` and `∞`. No measurability is needed, because `eLpNorm` of a function that is
not almost everywhere measurable is `∞`. -/
theorem eLpNorm_weightedHardyOp_le {u v f : ℝ → ℝ≥0∞} {p p' q : ℝ≥0∞} [p.HolderConjugate p']
    (hpq : p ≤ q) :
    eLpNorm (weightedHardyOp u v f) q ≤ 4 * muckenhouptConst u v p' q * eLpNorm f p := by
  rw [mul_assoc]
  rcases eq_or_ne q ⊤ with rfl | hq
  · exact (eLpNorm_top_weightedHardyOp_le (p := p) (p' := p')).trans
      (le_mul_of_one_le_left zero_le (by norm_num))
  refine eLpNorm_weightedHardyOp_le_of_forall_aemeasurable (by norm_num) fun v hv ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le p p')).ne'
  rcases eq_or_ne (muckenhouptConst u v p' q * eLpNorm f p) ⊤ with hA | hA
  · rw [hA, ENNReal.mul_top (by norm_num)]
    exact le_top
  refine eLpNorm_le_of_lintegral_rpow_le (hp0.bot_lt.trans_le hpq).ne' hq
    (aemeasurable_weightedHardyOp hv).aestronglyMeasurable ?_
  simpa only [eNorm_eq_self, mul_assoc] using lintegral_weightedHardyOp_rpow_le hv hp0 hpq hq hA

end TauCeti
