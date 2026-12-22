/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# The maximal inequalities on a set

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension `n`.
This file records three consequences of the maximal inequalities for the centred maximal function
`TauCeti.maximalFunction`, in the forms used by the covering arguments of Caffarelli–Peral and
Byun–Wang, where the functions are extended by zero outside a measurable set `S`.

* **Smallness of a superlevel set** (`TauCeti.measure_setOf_lt_maximalFunction_div_lt`). If
  `4ⁿ ∫ h ≤ s K` with `s`, `K` finite and nonzero, then `μ {M h / s > N} < K` for `N > 1`, by the
  maximal inequality of weak type `(1, 1)`.
* **Domination** (`TauCeti.setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow`).
  `∫_S ‖F‖^{rq} ≤ ∫_S M(‖1_S F‖^r)^q` for `q ≥ 0`, since `‖1_S F‖^r ≤ M(‖1_S F‖^r)` almost
  everywhere by Lebesgue's differentiation theorem.
* **The strong-type bound on `S`**
  (`TauCeti.setLIntegral_maximalFunction_rpow_le_mul_setLIntegral_enorm_rpow`).
  `∫_S M(‖1_S G‖^r)^q ≤ C ∫_S ‖G‖^{rq}` for `r > 0` and `q > 1`, with the constant
  `C = TauCeti.maximalFunctionConst n q` of the strong-type maximal inequality.

## References

* L. A. Caffarelli, I. Peral, *On `W^{1,p}` estimates for elliptic equations in divergence form*,
  Comm. Pure Appl. Math. **51** (1998), 1–21.
* S.-S. Byun, L. Wang, *Elliptic equations with BMO coefficients in Reifenberg domains*, Comm.
  Pure Appl. Math. **57** (2004), 1283–1310, proof of Theorem 1.5.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [TopologicalSpace V]
  [ESeminormedAddMonoid V]

/-- **Smallness of a superlevel set of the maximal function.** If `4ⁿ ∫ h ≤ s K`, `n` the
dimension, for `s` and `K` finite and nonzero, then the set where the maximal function `M h`
exceeds `N s`, `N > 1`, has measure less than `K`, by the maximal inequality of weak type
`(1, 1)`. -/
theorem measure_setOf_lt_maximalFunction_div_lt {h : E → ℝ≥0∞} {N s K : ℝ≥0∞} (hN : 1 < N)
    (hNt : N ≠ ∞) (hs : s ≠ 0) (hs' : s ≠ ∞) (hK : K ≠ 0) (hK' : K ≠ ∞)
    (hI : 4 ^ finrank ℝ E * ∫⁻ z, h z ∂μ ≤ s * K) :
    μ {y | N < maximalFunction μ h y / s} < K := by
  have hNs : N * s ≠ 0 := mul_ne_zero (zero_lt_one.trans hN).ne' hs
  have hNs' : N * s ≠ ∞ := ENNReal.mul_ne_top hNt hs'
  calc μ {y | N < maximalFunction μ h y / s}
      ≤ μ {y | N * s < maximalFunction μ h y} :=
        measure_mono fun y hy => (ENNReal.lt_div_iff_mul_lt (Or.inl hs) (Or.inl hs')).1 hy
    _ ≤ 4 ^ finrank ℝ E * (∫⁻ z, ‖h z‖ₑ ∂μ) / (N * s) := measure_lt_maximalFunction_le μ h
    _ < K := by
        simp only [eNorm_eq_self]
        rw [ENNReal.div_lt_iff (Or.inl hNs) (Or.inl hNs')]
        calc 4 ^ finrank ℝ E * ∫⁻ z, h z ∂μ ≤ 1 * (s * K) := by rw [one_mul]; exact hI
          _ < N * (s * K) := ENNReal.mul_lt_mul_left (mul_ne_zero hs hK)
              (ENNReal.mul_ne_top hs' hK') hN
          _ = K * (N * s) := by ring

/-- **The maximal function dominates the function on a set.** For `F` a.e. strongly measurable on
a measurable set `S`, every exponent `r` and `q ≥ 0`, `∫_S ‖F‖^{rq} ≤ ∫_S M(‖1_S F‖^r)^q`, since
`‖1_S F‖^r ≤ M(‖1_S F‖^r)` almost everywhere by Lebesgue's differentiation theorem
(`TauCeti.ae_enorm_le_maximalFunction`). -/
theorem setLIntegral_enorm_rpow_le_setLIntegral_maximalFunction_rpow {S : Set E}
    (hS : MeasurableSet S) {F : E → V} (hF : AEStronglyMeasurable F (μ.restrict S)) {r q : ℝ}
    (hq : 0 ≤ q) :
    ∫⁻ z in S, ‖F z‖ₑ ^ (r * q) ∂μ ≤
      ∫⁻ z in S, maximalFunction μ (fun z => ‖S.indicator F z‖ₑ ^ r) z ^ q ∂μ := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator F z‖ₑ ^ r‖ₑ) μ := by
    simp only [eNorm_eq_self]
    exact ((aestronglyMeasurable_indicator_iff hS).2 hF).eNorm.pow_const _
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_enorm_le_maximalFunction (μ := μ) hm),
    ae_restrict_mem hS] with z hle hz
  rw [eNorm_eq_self, indicator_of_mem hz] at hle
  rw [ENNReal.rpow_mul]
  exact ENNReal.rpow_le_rpow hle hq

/-- **The strong-type maximal inequality on a set.** For `G` a.e. strongly measurable on a
measurable set `S`, `r > 0` and `q > 1`, `∫_S M(‖1_S G‖^r)^q ≤ C ∫_S ‖G‖^{rq}` with the constant
`C = TauCeti.maximalFunctionConst n q` of the strong-type maximal inequality
(`TauCeti.lintegral_rpow_maximalFunction_le`), `n` the dimension. -/
theorem setLIntegral_maximalFunction_rpow_le_mul_setLIntegral_enorm_rpow {S : Set E}
    (hS : MeasurableSet S) {G : E → V} (hG : AEStronglyMeasurable G (μ.restrict S)) {r q : ℝ}
    (hr : 0 < r) (hq : 1 < q) :
    ∫⁻ z in S, maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ r) z ^ q ∂μ ≤
      maximalFunctionConst (finrank ℝ E) q * ∫⁻ z in S, ‖G z‖ₑ ^ (r * q) ∂μ := by
  have hm : AEMeasurable (fun z => ‖‖S.indicator G z‖ₑ ^ r‖ₑ) μ := by
    simp only [eNorm_eq_self]
    exact ((aestronglyMeasurable_indicator_iff hS).2 hG).eNorm.pow_const _
  calc _ ≤ ∫⁻ z, maximalFunction μ (fun z => ‖S.indicator G z‖ₑ ^ r) z ^ q ∂μ :=
        setLIntegral_le_lintegral _ _
    _ ≤ maximalFunctionConst (finrank ℝ E) q * ∫⁻ z, ‖‖S.indicator G z‖ₑ ^ r‖ₑ ^ q ∂μ :=
        lintegral_rpow_maximalFunction_le μ hm hq
    _ = maximalFunctionConst (finrank ℝ E) q * ∫⁻ z in S, ‖G z‖ₑ ^ (r * q) ∂μ := by
        rw [← lintegral_indicator hS]
        congr 1
        refine lintegral_congr fun z => ?_
        rw [eNorm_eq_self, ← ENNReal.rpow_mul, eNorm_indicator_eq_indicator_eNorm]
        have hrq : 0 < r * q := mul_pos hr (zero_lt_one.trans hq)
        by_cases hz : z ∈ S <;> simp [hz, ENNReal.zero_rpow_of_pos hrq]

end TauCeti
