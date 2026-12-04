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
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Function.EssSup.Iic
import TauCeti.MeasureTheory.Function.Lp.Duality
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

The constant characterizes the boundedness of the operator: for `1 < p ≤ q < ∞`, `T` is bounded
from `L^p` to `L^q` exactly when `A < ∞`, with `A ≤ ‖T‖ ≤ 4 A` (Edmunds–Evans, Theorem 2.2.1).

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
`u t ≤ ‖u 1_{(-∞, t]}‖_∞` for almost every `t` (`TauCeti.ae_le_eLpNorm_top_indicator_Iic`). The
case `q = ∞` is the case `p = 1` of the next bound.

Into `L^∞`, for conjugate exponents `p` and `p'` and almost everywhere measurable `v`,
`‖T f‖_∞ ≤ A ‖f‖_p` with the exponent `∞` on `v`; with necessity, the operator norm is `A`
(Edmunds–Evans, Remark 2.2.3). For almost every `x`, `v(x) ≤ ‖v 1_{(s, ∞)}‖_∞` for every rational
`s < x`, Hölder's inequality bounds `∫_{t ≤ s} u f` by `‖u 1_{(-∞, s]}‖_{p'} ‖f‖_p`, and the
half-lines `(-∞, s]` exhaust `(-∞, x)`.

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
* `TauCeti.eLpNorm_weightedHardyOp_top_le`: `‖T f‖_∞ ≤ A ‖f‖_p` for conjugate `p` and `p'`, with
  the exponent `∞` on `v`.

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

/-- If `v` is almost everywhere measurable for a measure `μ`, then so is the weighted Hardy
operator `T f`, for every `u` and `f`. -/
theorem aemeasurable_weightedHardyOp {μ : Measure ℝ} {u v f : ℝ → ℝ≥0∞} (hv : AEMeasurable v μ) :
    AEMeasurable (weightedHardyOp u v f) μ := by
  have hmono : Monotone fun x : ℝ ↦ ∫⁻ t in Iic x, u t * f t :=
    fun a b hab ↦ lintegral_mono_set (Iic_subset_Iic.2 hab)
  exact hv.mul hmono.measurable.aemeasurable

/-- For almost every `t`, `u t ‖1_{(t, ∞)} v‖_q` is at most the Muckenhoupt constant with the
exponent `∞` on `u`. -/
private theorem ae_mul_eLpNorm_le_muckenhouptConst (u v : ℝ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∀ᵐ t, u t * eLpNorm ((Ioi t).indicator v) q ≤ muckenhouptConst u v ⊤ q :=
  (ae_le_eLpNorm_top_indicator_Iic u).mono fun t ht ↦
    (mul_le_mul_of_nonneg_right ht zero_le).trans (le_muckenhouptConst u v ⊤ q t)

/-- Hölder's inequality on the half-line `(-∞, s]`:
`∫_{t ≤ s} u f ≤ ‖u 1_{(-∞, s]}‖_{p'} ‖f‖_p`. -/
private theorem setLIntegral_Iic_mul_le (u f : ℝ → ℝ≥0∞) {p p' : ℝ≥0∞} [p.HolderConjugate p']
    (s : ℝ) : ∫⁻ t in Iic s, u t * f t ≤ eLpNorm ((Iic s).indicator u) p' * eLpNorm f p := by
  have hind : ∫⁻ t in Iic s, u t * f t = ∫⁻ t, ‖((Iic s).indicator u * f) t‖ₑ := by
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun t ↦ ?_
    simp only [Pi.mul_apply, eNorm_eq_self, indicator_mul_left]
  rw [hind]
  exact lintegral_eNorm_le_eLpNorm_one.trans
    (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (p := p') (q := p) one_pos)

/-- For `q = ∞`: the weighted Hardy operator is at most `A ‖f‖_p` almost everywhere. -/
private theorem ae_weightedHardyOp_le (u v f : ℝ → ℝ≥0∞) {p p' : ℝ≥0∞} [p.HolderConjugate p'] :
    ∀ᵐ x, weightedHardyOp u v f x ≤ muckenhouptConst u v p' ⊤ * eLpNorm f p := by
  set A := muckenhouptConst u v p' ⊤
  have hv : ∀ᵐ x, ∀ s : ℚ, (Ioi (s : ℝ)).indicator v x ≤ eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ :=
    ae_all_iff.2 fun s ↦ ae_le_eLpNormEssSup.mono fun x hx ↦
      (eNorm_eq_self (x := (Ioi (s : ℝ)).indicator v x) ▸ hx).trans eLpNormEssSup_le_eLpNorm_top
  filter_upwards [hv] with x hx
  -- A rational `s < x` gives `v x ∫_{t ≤ s} u f ≤ ‖1_{(s, ∞)} v‖_∞ ‖1_{(-∞, s]} u‖_{p'} ‖f‖_p`.
  have hs (s : {s : ℚ // (s : ℝ) < x}) :
      v x * ∫⁻ t in Iic (s : ℝ), u t * f t ≤ A * eLpNorm f p := by
    have hvx : v x ≤ eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ := by
      simpa only [indicator_of_mem (mem_Ioi.2 s.property)] using hx s
    have hA : eLpNorm ((Ioi (s : ℝ)).indicator v) ⊤ *
        (eLpNorm ((Iic (s : ℝ)).indicator u) p' * eLpNorm f p) ≤ A * eLpNorm f p := by
      rw [← mul_assoc]
      gcongr
      rw [mul_comm]
      exact le_muckenhouptConst u v p' ⊤ s
    exact (mul_le_mul' hvx (setLIntegral_Iic_mul_le u f s)).trans hA
  -- `(-∞, x)` is the directed union of the half-lines `(-∞, s]` over rationals `s < x`.
  have hU : Iio x = ⋃ s : {s : ℚ // (s : ℝ) < x}, Iic (s : ℝ) := by
    ext t
    simp only [mem_Iio, mem_iUnion, mem_Iic, Subtype.exists, exists_prop]
    refine ⟨fun ht ↦ ?_, fun ⟨s, hsx, hts⟩ ↦ hts.trans_lt hsx⟩
    obtain ⟨s, hts, hsx⟩ := exists_rat_btwn ht
    exact ⟨s, hsx, hts.le⟩
  have hd : Directed (· ⊆ ·) fun s : {s : ℚ // (s : ℝ) < x} ↦ Iic (s : ℝ) :=
    Monotone.directed_le fun a b hab ↦ Iic_subset_Iic.2 (Rat.cast_le.2 hab)
  have hIic : ∫⁻ t in Iic x, u t * f t = ⨆ s : {s : ℚ // (s : ℝ) < x},
      ∫⁻ t in Iic (s : ℝ), u t * f t := by
    rw [setLIntegral_congr Iio_ae_eq_Iic.symm, hU, setLIntegral_iUnion_of_directed _ hd]
  rw [weightedHardyOp_def, hIic, ENNReal.mul_iSup]
  exact iSup_le hs

/-- **The weighted Hardy operator into `L^∞`**: for conjugate exponents `p` and `p'`,
`‖T f‖_∞ ≤ A ‖f‖_p` with `A` the Muckenhoupt constant with the exponent `∞` on `v`. Together with
`TauCeti.muckenhouptConst_le`, the operator norm from `L^p` to `L^∞` is `A`. -/
theorem eLpNorm_weightedHardyOp_top_le {u v f : ℝ → ℝ≥0∞} (hv : AEMeasurable v)
    {p p' : ℝ≥0∞} [p.HolderConjugate p'] :
    eLpNorm (weightedHardyOp u v f) ⊤ ≤ muckenhouptConst u v p' ⊤ * eLpNorm f p := by
  rw [eLpNorm_exponent_top (aemeasurable_weightedHardyOp hv).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  simpa only [eNorm_eq_self] using ae_weightedHardyOp_le u v f (p := p) (p' := p')

/-- **The weighted Hardy operator from `L¹`**: for `1 ≤ q`, `‖T f‖_q ≤ A ‖f‖₁` with `A` the
Muckenhoupt constant with the exponent `∞` on `u`. -/
theorem eLpNorm_weightedHardyOp_le_of_one {u v f : ℝ → ℝ≥0∞} (hu : AEMeasurable u)
    (hv : AEMeasurable v) (hf : AEMeasurable f) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (weightedHardyOp u v f) q ≤ muckenhouptConst u v ⊤ q * eLpNorm f 1 := by
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · exact eLpNorm_weightedHardyOp_top_le hv
  have hT := (aemeasurable_weightedHardyOp (u := u) (f := f) hv).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [eNorm_eq_self]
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

end TauCeti
