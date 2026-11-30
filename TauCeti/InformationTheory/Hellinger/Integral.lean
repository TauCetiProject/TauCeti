/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import TauCeti.InformationTheory.Hellinger.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv

/-!
# The Hellinger integral of order `α`

For measures `P` and `Q` on a measurable space and a real number `α`, the *Hellinger integral of
order `α`* is `∫⁻ p^α q^(1-α) dν`, where `p` and `q` are the densities of `P` and `Q` with respect
to `ν = P + Q` and the powers are taken in `ℝ≥0∞`. The conventions of `ℝ≥0∞` (`0 ^ y = ∞` for
`y < 0` and `0 * ∞ = 0`) make the integrand `∞` where `q = 0 < p` and `α > 1`, and `0` where
`p = q = 0`, as in van Erven and Harremoës.

The Hellinger integral is the quantity behind the Rényi divergence `log H / (α - 1)` of order
`α`. Only the orders `0 < α`, `α ≠ 1` are of interest there; each statement below states the
hypotheses on `α` it uses. At order `1/2` it is the Hellinger affinity
`TauCeti.hellingerAffinity`.

## Main definitions

* `TauCeti.hellingerIntegral α P Q`: the Hellinger integral `∫⁻ p^α q^(1-α) d(P + Q)`.

## Main results

* `TauCeti.hellingerIntegral_eq_lintegral`: for σ-finite `P` and `Q`, the Hellinger integral may
  be computed from the densities with respect to any σ-finite measure dominating both.
* `TauCeti.hellingerIntegral_eq_lintegral_rnDeriv_rpow`: if `α < 1` or `P ≪ Q`, it is
  `∫⁻ (dP/dQ)^α dQ`.
* `TauCeti.hellingerIntegral_eq_top_of_not_absolutelyContinuous`: if `α > 1` and `P` is not
  absolutely continuous with respect to `Q`, it is `∞`.
* `TauCeti.hellingerIntegral_le_one`, `TauCeti.one_le_hellingerIntegral`: for probability
  measures it lies in `[0, 1]` when `0 ≤ α ≤ 1` and in `[1, ∞]` when `α ≥ 1`.
* `TauCeti.hellingerIntegral_eq_zero_iff`: for `0 < α < 1` it vanishes exactly for mutually
  singular measures.
* `TauCeti.hellingerIntegral_one_sub`: the skew symmetry
  `hellingerIntegral (1 - α) P Q = hellingerIntegral α Q P`.
* `TauCeti.hellingerIntegral_one_half`: at order `1/2` it is the Hellinger affinity.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459: Definition 2, Remark 1 and the
  discussion after it, p. 4.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- The Hellinger integral `∫⁻ p^α q^(1-α) dν` of order `α` of two measures `P` and `Q`, where
`p` and `q` are the densities of `P` and `Q` with respect to `ν = P + Q`, and the powers are taken
in `ℝ≥0∞`. By `hellingerIntegral_eq_lintegral`, for σ-finite `P` and `Q` any σ-finite measure
dominating both gives the same value. -/
noncomputable def hellingerIntegral (α : ℝ) (P Q : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q)

/-- The defining formula of the Hellinger integral, with densities relative to `P + Q`. -/
theorem hellingerIntegral_def (α : ℝ) (P Q : Measure X) :
    hellingerIntegral α P Q =
      ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) ∂(P + Q) :=
  (rfl)

/-- Skew symmetry of the Hellinger integral: exchanging the measures replaces the order `α` by
`1 - α`. -/
theorem hellingerIntegral_one_sub (α : ℝ) (P Q : Measure X) :
    hellingerIntegral (1 - α) P Q = hellingerIntegral α Q P := by
  rw [hellingerIntegral_def, hellingerIntegral_def, add_comm Q P, sub_sub_cancel]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- The integrand of the Hellinger integral vanishes where both densities do, whatever the
order. -/
private lemma zero_rpow_mul_zero_rpow_one_sub (α : ℝ) : (0 : ℝ≥0∞) ^ α * 0 ^ (1 - α) = 0 := by
  rcases lt_or_ge 0 α with h | h
  · rw [ENNReal.zero_rpow_of_pos h, zero_mul]
  · rw [ENNReal.zero_rpow_of_pos (y := 1 - α) (by linarith), mul_zero]

/-- In `ℝ≥0∞`, a real power distributes over a product whose right factor is neither `0`
nor `∞`. -/
private lemma mul_rpow_of_ne_zero_of_ne_top (c : ℝ≥0∞) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (z : ℝ) : (c * r) ^ z = c ^ z * r ^ z := by
  rw [ENNReal.mul_rpow_eq_ite, ite_eq_right_iff]
  simp [hr0, hr]

/-- The exponent identity `(p^α q^(1-α))^(1/α) q^(1 - 1/α) = p` behind the lower bound for
`α ≥ 1`, valid where `0 < q < ∞`. -/
private lemma rpow_mul_rpow_one_sub_rpow_inv_mul_rpow (p : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) {α : ℝ} (hα : α ≠ 0) :
    (p ^ α * q ^ (1 - α)) ^ α⁻¹ * q ^ (1 - α⁻¹) = p := by
  rw [mul_rpow_of_ne_zero_of_ne_top _ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hq0) hq).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hq0 hq), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hα, ENNReal.rpow_one, mul_assoc, ← ENNReal.rpow_add _ _ hq0 hq,
    show (1 - α) * α⁻¹ + (1 - α⁻¹) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]

private lemma measurable_rnDeriv_rpow_mul_rpow (α : ℝ) (P Q μ : Measure X) :
    Measurable fun x ↦ P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) :=
  ((P.measurable_rnDeriv μ).pow_const α).mul ((Q.measurable_rnDeriv μ).pow_const (1 - α))

/-- The Hellinger integral of σ-finite `P` and `Q` does not depend on the dominating measure: for
every σ-finite `μ` with `P ≪ μ` and `Q ≪ μ`, it is `∫⁻ (dP/dμ)^α (dQ/dμ)^(1-α) dμ`. -/
theorem hellingerIntegral_eq_lintegral {P Q μ : Measure X} [SigmaFinite P] [SigmaFinite Q]
    [SigmaFinite μ] (hP : P ≪ μ) (hQ : Q ≪ μ) (α : ℝ) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv μ x ^ α * Q.rnDeriv μ x ^ (1 - α) ∂μ := by
  rw [hellingerIntegral_def, ← lintegral_rnDeriv_mul (hP.add_left hQ)
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable]
  refine lintegral_congr_ae ?_
  -- With `r = d(P + Q)/dμ`, `dP/dμ = p r` and `dQ/dμ = q r`, and
  -- `(p r)^α (q r)^(1-α) = r p^α q^(1-α)` where `0 < r < ∞`; where `r = 0` both sides vanish.
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_self_add P Q),
    Measure.rnDeriv_mul_rnDeriv (κ := μ) (Measure.absolutelyContinuous_add_self P Q),
    (P + Q).rnDeriv_lt_top μ] with x hPx hQx hr
  rw [← hPx, ← hQx, Pi.mul_apply, Pi.mul_apply]
  set r := (P + Q).rnDeriv μ x
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, mul_zero, zero_mul, zero_rpow_mul_zero_rpow_one_sub]
  rw [mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne, mul_rpow_of_ne_zero_of_ne_top _ hr0 hr.ne,
    mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hr0 hr.ne, add_sub_cancel,
    ENNReal.rpow_one, mul_comm]

/-- The Hellinger integral of a σ-finite measure with itself is its total mass, for every
order. -/
@[simp]
theorem hellingerIntegral_self (α : ℝ) (P : Measure X) [SigmaFinite P] :
    hellingerIntegral α P P = P univ := by
  rw [hellingerIntegral_eq_lintegral (μ := P) .rfl .rfl, ← lintegral_one]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_self P] with x hx
  simp [hx]

/-- The Hellinger integral of order `1` of σ-finite `P` and `Q` is the total mass of `P`. -/
@[simp]
theorem hellingerIntegral_one (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 1 P Q = P univ := by
  simp only [hellingerIntegral_def, ENNReal.rpow_one, sub_self, ENNReal.rpow_zero, mul_one]
  exact Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)

/-- The Hellinger integral of order `0` of σ-finite `P` and `Q` is the total mass of `Q`. -/
@[simp]
theorem hellingerIntegral_zero (P Q : Measure X) [SigmaFinite P] [SigmaFinite Q] :
    hellingerIntegral 0 P Q = Q univ := by
  rw [← sub_self 1, hellingerIntegral_one_sub, hellingerIntegral_one]

/-- If `α < 1`, or if `P ≪ Q`, the Hellinger integral is `∫⁻ (dP/dQ)^α dQ`. For `α > 1` and `P`
not absolutely continuous with respect to `Q`, the Hellinger integral is `∞`
(`hellingerIntegral_eq_top_of_not_absolutelyContinuous`), while this integral may be finite. -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_rpow {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (h : α < 1 ∨ P ≪ Q) :
    hellingerIntegral α P Q = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q := by
  have hP := Measure.absolutelyContinuous_self_add P Q
  have hQ := Measure.absolutelyContinuous_add_self P Q
  -- Where `dQ/d(P + Q)` vanishes, so does the integrand of the Hellinger integral.
  have h0 : ∀ᵐ x ∂(P + Q), Q.rnDeriv (P + Q) x = 0 →
      P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) = 0 := by
    rcases h with hα | hPQ
    · exact ae_of_all _ fun x hq ↦ by rw [hq, ENNReal.zero_rpow_of_pos (sub_pos.mpr hα), mul_zero]
    · filter_upwards [(Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp hP hQ).mp hPQ]
        with x hx hq
      rw [hx hq, hq, zero_rpow_mul_zero_rpow_one_sub]
  calc hellingerIntegral α P Q
      = ∫⁻ x, Q.rnDeriv (P + Q) x * (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂(P + Q) := by
        rw [hellingerIntegral_def]
        refine lintegral_congr_ae ?_
        filter_upwards [h0, Q.rnDeriv_lt_top (P + Q)] with x h0x hq
        by_cases hq0 : Q.rnDeriv (P + Q) x = 0
        · rw [h0x hq0, hq0, zero_mul]
        rw [div_eq_mul_inv, mul_rpow_of_ne_zero_of_ne_top _ (ENNReal.inv_ne_zero.mpr hq.ne)
          (ENNReal.inv_ne_top.mpr hq0), ENNReal.inv_rpow, ENNReal.rpow_sub _ _ hq0 hq.ne,
          ENNReal.rpow_one, div_eq_mul_inv]
        ring
    _ = ∫⁻ x, (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x) ^ α ∂Q :=
        lintegral_rnDeriv_mul hQ
          (((P.measurable_rnDeriv _).div (Q.measurable_rnDeriv _)).pow_const α).aemeasurable
    _ = ∫⁻ x, P.rnDeriv Q x ^ α ∂Q :=
        lintegral_congr_ae ((Measure.rnDeriv_eq_div hP hQ).mono fun x hx ↦ by simp only [hx])

/-- For `α > 1`, the Hellinger integral is `∞` unless `P` is absolutely continuous with respect
to `Q`: the integrand is `∞` where `q = 0 < p`, a set of positive `P + Q`-measure. -/
theorem hellingerIntegral_eq_top_of_not_absolutelyContinuous {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] {α : ℝ} (hα : 1 < α) (hPQ : ¬P ≪ Q) : hellingerIntegral α P Q = ∞ := by
  rw [Measure.absolutelyContinuous_iff_ae_rnDeriv_eq_zero_imp
    (Measure.absolutelyContinuous_self_add P Q) (Measure.absolutelyContinuous_add_self P Q)] at hPQ
  rw [hellingerIntegral_def]
  refine lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)).aemeasurable fun h ↦ hPQ ?_
  refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) h)
  simp only [mem_ofPred_eq, not_imp] at hx ⊢
  have hp : P.rnDeriv (P + Q) x ^ α ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    exacts [hx.2 h, by linarith]
  rw [hx.1, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hp]

/-- For `0 ≤ α ≤ 1`, the Hellinger integral is at most `α P(X) + (1 - α) Q(X)`, by the weighted
inequality of arithmetic and geometric means applied to the densities. -/
theorem hellingerIntegral_le_mul_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    hellingerIntegral α P Q ≤ ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
  have hα1' : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  calc hellingerIntegral α P Q
      ≤ ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x +
          ENNReal.ofReal (1 - α) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        refine lintegral_mono fun x ↦ ?_
        have := ENNReal.geom_mean_le_arith_mean2_weighted α.toNNReal (1 - α).toNNReal
          (P.rnDeriv (P + Q) x) (Q.rnDeriv (P + Q) x)
          (by rw [← Real.toNNReal_add hα0 hα1', add_sub_cancel, Real.toNNReal_one])
        rw [Real.coe_toNNReal _ hα0, Real.coe_toNNReal _ hα1'] at this
        exact this
    _ = ENNReal.ofReal α * P univ + ENNReal.ofReal (1 - α) * Q univ := by
        rw [lintegral_add_left ((P.measurable_rnDeriv _).const_mul _),
          lintegral_const_mul _ (P.measurable_rnDeriv _),
          lintegral_const_mul _ (Q.measurable_rnDeriv _),
          Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q),
          Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_add_self P Q)]

/-- For `0 ≤ α ≤ 1`, the Hellinger integral of finite measures is finite. -/
theorem hellingerIntegral_lt_top {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q < ∞ :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_lt <| ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top Q univ)⟩

/-- For `0 ≤ α ≤ 1`, the Hellinger integral of probability measures is at most `1`. -/
theorem hellingerIntegral_le_one {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : hellingerIntegral α P Q ≤ 1 :=
  (hellingerIntegral_le_mul_add_mul hα0 hα1).trans_eq <| by
    rw [measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add hα0 (sub_nonneg.mpr hα1), add_sub_cancel, ENNReal.ofReal_one]

/-- For `α ≥ 1`, `α P(X) ≤ hellingerIntegral α P Q + (α - 1) Q(X)`, by the weighted inequality
of arithmetic and geometric means applied to `p^α q^(1-α)` and `q` with weights `1/α` and
`1 - 1/α`. -/
theorem mul_le_hellingerIntegral_add_mul {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q]
    {α : ℝ} (hα : 1 ≤ α) :
    ENNReal.ofReal α * P univ ≤ hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ := by
  rcases hα.eq_or_lt with rfl | hα
  · simp
  have hα0 : 0 < α := by linarith
  have hw₁ : 0 ≤ α⁻¹ := inv_nonneg.mpr hα0.le
  have hw₂ : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα.le)
  calc ENNReal.ofReal α * P univ
      = ∫⁻ x, ENNReal.ofReal α * P.rnDeriv (P + Q) x ∂(P + Q) := by
        rw [lintegral_const_mul _ (P.measurable_rnDeriv _),
          Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_self_add P Q)]
    _ ≤ ∫⁻ x, P.rnDeriv (P + Q) x ^ α * Q.rnDeriv (P + Q) x ^ (1 - α) +
          ENNReal.ofReal (α - 1) * Q.rnDeriv (P + Q) x ∂(P + Q) := by
        refine lintegral_mono_ae ?_
        filter_upwards [P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hp hq
        set p := P.rnDeriv (P + Q) x
        set q := Q.rnDeriv (P + Q) x
        by_cases hq0 : q = 0
        · by_cases hp0 : p = 0
          · simp [hp0]
          -- Where `q = 0 < p`, the integrand `p^α q^(1-α)` is `∞`.
          have hpα : p ^ α ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hp0) hp.ne).ne'
          rw [hq0, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top hpα, top_add]
          exact le_top
        -- Elsewhere `p = (p^α q^(1-α))^(1/α) q^(1 - 1/α)`, and the weighted mean inequality
        -- applies.
        have hamgm := ENNReal.geom_mean_le_arith_mean2_weighted α⁻¹.toNNReal (1 - α⁻¹).toNNReal
          (p ^ α * q ^ (1 - α)) q
          (by rw [← Real.toNNReal_add hw₁ hw₂, add_sub_cancel, Real.toNNReal_one])
        rw [Real.coe_toNNReal _ hw₁, Real.coe_toNNReal _ hw₂,
          rpow_mul_rpow_one_sub_rpow_inv_mul_rpow p hq0 hq.ne hα0.ne'] at hamgm
        calc ENNReal.ofReal α * p
            ≤ ENNReal.ofReal α * (ENNReal.ofReal α⁻¹ * (p ^ α * q ^ (1 - α)) +
                ENNReal.ofReal (1 - α⁻¹) * q) := by gcongr; exact hamgm
          _ = p ^ α * q ^ (1 - α) + ENNReal.ofReal (α - 1) * q := by
            have h₁ : ENNReal.ofReal α * ENNReal.ofReal α⁻¹ = 1 := by
              rw [← ENNReal.ofReal_mul hα0.le, mul_inv_cancel₀ hα0.ne', ENNReal.ofReal_one]
            have h₂ : ENNReal.ofReal α * ENNReal.ofReal (1 - α⁻¹) = ENNReal.ofReal (α - 1) := by
              rw [← ENNReal.ofReal_mul hα0.le]; congr 1; field_simp
            rw [mul_add, ← mul_assoc _ (ENNReal.ofReal α⁻¹), h₁, one_mul,
              ← mul_assoc _ (ENNReal.ofReal (1 - α⁻¹)), h₂]
    _ = hellingerIntegral α P Q + ENNReal.ofReal (α - 1) * Q univ := by
        rw [lintegral_add_left (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)),
          lintegral_const_mul _ (Q.measurable_rnDeriv _),
          Measure.lintegral_rnDeriv (Measure.absolutelyContinuous_add_self P Q),
          hellingerIntegral_def]

/-- For `α ≥ 1`, the Hellinger integral of probability measures is at least `1`. -/
theorem one_le_hellingerIntegral {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 ≤ α) : 1 ≤ hellingerIntegral α P Q := by
  have h := mul_le_hellingerIntegral_add_mul (P := P) (Q := Q) hα
  rw [measure_univ, measure_univ, mul_one, mul_one] at h
  by_contra! hlt
  refine (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt).not_ge (h.trans_eq' ?_)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hα),
    add_sub_cancel]

/-- For `0 < α < 1`, the Hellinger integral of σ-finite measures vanishes exactly when they are
mutually singular. -/
theorem hellingerIntegral_eq_zero_iff {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : hellingerIntegral α P Q = 0 ↔ P ⟂ₘ Q := by
  rw [Measure.mutuallySingular_iff_ae_rnDeriv_eq_zero_or (Measure.absolutelyContinuous_self_add P Q)
    (Measure.absolutelyContinuous_add_self P Q), hellingerIntegral_def,
    lintegral_eq_zero_iff (measurable_rnDeriv_rpow_mul_rpow α P Q (P + Q)), Filter.EventuallyEq]
  refine Filter.eventually_congr ?_
  filter_upwards [P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hp hq
  simp [ENNReal.rpow_eq_zero_iff, hα0, sub_pos.mpr hα1, hp.ne, hq.ne]

/-- At order `1/2`, the Hellinger integral of finite measures is the Hellinger affinity. -/
theorem hellingerIntegral_one_half (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hellingerIntegral (1 / 2) P Q = ENNReal.ofReal (hellingerAffinity P Q) := by
  rw [hellingerAffinity_def, ofReal_integral_eq_lintegral_ofReal
    (Measure.integrable_sqrt_toReal_rnDeriv_mul P Q _) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
    hellingerIntegral_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  refine lintegral_congr_ae ?_
  filter_upwards [P.rnDeriv_lt_top (P + Q), Q.rnDeriv_lt_top (P + Q)] with x hp hq
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hp.ne, ENNReal.ofReal_toReal hq.ne]

end TauCeti
