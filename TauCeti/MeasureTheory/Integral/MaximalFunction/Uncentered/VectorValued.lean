/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.VectorValued
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

/-!
# The vector-valued maximal inequality for the uncentred maximal function

Let `μ` be an additive Haar measure on a real normed space `E` of dimension `n`, and let `M_u` be
the uncentred Hardy–Littlewood maximal function (`TauCeti.uncenteredMaximalFunction`): at `x` it is
the supremum of the averages of `‖f‖` over all open balls containing `x`. For `E = Fin d → ℝ` with
its sup norm these balls are the open cubes, so `M_u` is then the uncentred cube maximal function.

This file proves the vector-valued maximal inequality of Fefferman and Stein for `M_u`. For
`1 < r < ∞` and a countable family `fᵢ`, the `ℓʳ`-valued maximal function
`x ↦ (∑' i, (M_u fᵢ x) ^ r) ^ (1 / r)` is of weak type `(1, 1)` and bounded on `Lᵖ(ℓʳ)` for every
`1 < p < ∞`.

Each bound follows from the same bound for the centred maximal function
`TauCeti.maximalFunction` and the pointwise comparison `M_u f ≤ 2ⁿ M f`
(`TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction`). Applied in each coordinate it
gives `∑' i, (M_u fᵢ) ^ r ≤ (2ⁿ) ^ r ∑' i, (M fᵢ) ^ r`
(`TauCeti.tsum_uncenteredMaximalFunction_rpow_le`), so the `ℓʳ`-valued uncentred maximal function is
at most `2ⁿ` times the centred one. The constants are therefore those of the centred inequalities,
multiplied by `2ⁿ` in the weak-type bound and by `(2ⁿ) ^ p` in the bounds for the `p`-th power of
the `Lᵖ(ℓʳ)` norm.

At the endpoint `r = ∞`, the coordinatewise uncentred maximal functions of an `ℓ^∞`-valued function
are treated in `TauCeti.exists_memLp_lp_uncenteredMaximalFunction`.

## Main declarations

* `TauCeti.tsum_uncenteredMaximalFunction_rpow_le`,
  `TauCeti.tsum_uncenteredMaximalFunction_rpow_rpow_le`: the pointwise comparison
  `∑' i, (M_u fᵢ) ^ r ≤ (2ⁿ) ^ r ∑' i, (M fᵢ) ^ r`, and its `s / r`-th power.
* `TauCeti.lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_mul_lintegral`: the integrated
  comparison, from which each `Lᵖ(ℓʳ)` bound follows.
* `TauCeti.mul_measure_lt_tsum_uncenteredMaximalFunction_rpow_rpow_inv_le`: the weak type `(1, 1)`
  bound.
* `TauCeti.lintegral_tsum_uncenteredMaximalFunction_rpow_le`: the `Lᵖ(ℓᵖ)` bound on the diagonal
  `p = r`.
* `TauCeti.lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_of_lt_exponent`: the `Lᵖ(ℓʳ)`
  bound for `1 < p < r`.
* `TauCeti.lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_of_exponent_lt`: the `Lᵖ(ℓʳ)`
  bound for `1 < r < p`.

## References

* C. Fefferman and E. M. Stein, *Some maximal inequalities*, Amer. J. Math. 93 (1971), 107–115,
  Theorem 1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Section 3.2, pp. 193–196.
-/

public section

namespace TauCeti

open MeasureTheory Module Set
open scoped ENNReal

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [ENorm F] {μ : Measure E} [μ.IsAddHaarMeasure]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

variable (μ) in
/-- **Uncentred against centred maximal functions of a family**: for an additive Haar measure on a
real normed space of dimension `n` and `0 ≤ r`,

`∑' i, (M_u fᵢ x) ^ r ≤ (2ⁿ) ^ r ∑' i, (M fᵢ x) ^ r`.

This is `TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction` in each coordinate. -/
theorem tsum_uncenteredMaximalFunction_rpow_le (f : κ → E → F) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    ∑' i, uncenteredMaximalFunction μ (f i) x ^ r ≤
      (2 ^ finrank ℝ E) ^ r * ∑' i, maximalFunction μ (f i) x ^ r := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
  exact ENNReal.rpow_le_rpow (uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ _ x) hr

variable (μ) in
/-- The comparison `TauCeti.tsum_uncenteredMaximalFunction_rpow_le` raised to the power `s / r`, for
`0 < r` and `0 ≤ s`:

`(∑' i, (M_u fᵢ x) ^ r) ^ (s / r) ≤ (2ⁿ) ^ s (∑' i, (M fᵢ x) ^ r) ^ (s / r)`.

For `s = 1` it bounds the `ℓʳ` norm of the uncentred maximal functions by `2ⁿ` times that of the
centred ones. -/
theorem tsum_uncenteredMaximalFunction_rpow_rpow_le (f : κ → E → F) {r s : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (x : E) :
    (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ (s / r) ≤
      (2 ^ finrank ℝ E) ^ s * (∑' i, maximalFunction μ (f i) x ^ r) ^ (s / r) := by
  have hsr : 0 ≤ s / r := div_nonneg hs hr.le
  refine (ENNReal.rpow_le_rpow (tsum_uncenteredMaximalFunction_rpow_le μ f hr.le x) hsr).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hsr, ← ENNReal.rpow_mul, mul_div_cancel₀ s hr.ne']

variable (μ) in
/-- The comparison `TauCeti.tsum_uncenteredMaximalFunction_rpow_rpow_le` integrated, for `0 < r`
and `0 ≤ s`:

`∫⁻ (∑' i, (M_u fᵢ) ^ r) ^ (s / r) ∂μ ≤ (2ⁿ) ^ s ∫⁻ (∑' i, (M fᵢ) ^ r) ^ (s / r) ∂μ`.

Each `Lˢ(ℓʳ)` bound for the uncentred maximal function follows from it and the centred bound. -/
theorem lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_mul_lintegral (f : κ → E → F)
    {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫⁻ x, (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ (s / r) ∂μ ≤
      (2 ^ finrank ℝ E) ^ s * ∫⁻ x, (∑' i, maximalFunction μ (f i) x ^ r) ^ (s / r) ∂μ := by
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono fun x => tsum_uncenteredMaximalFunction_rpow_rpow_le μ f hr hs x

variable [Countable κ]

variable (μ) in
/-- **The vector-valued maximal inequality for the uncentred maximal function on the diagonal**:
for `1 < p < ∞` and a countable family `fᵢ`, on a real normed space of dimension `n` with an
additive Haar measure,

`∫⁻ ∑' i, (M_u fᵢ) ^ p ∂μ ≤ (2ⁿ) ^ p c(n, p) ∫⁻ ∑' i, ‖fᵢ‖ₑ ^ p ∂μ`,

where `c(n, p)` is the constant `TauCeti.maximalFunctionConst n p` of the centred inequality
`TauCeti.lintegral_tsum_maximalFunction_rpow_le`. -/
theorem lintegral_tsum_uncenteredMaximalFunction_rpow_le {f : κ → E → F}
    (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, ∑' i, uncenteredMaximalFunction μ (f i) x ^ p ∂μ ≤
      (2 ^ finrank ℝ E) ^ p * maximalFunctionConst (finrank ℝ E) p *
        ∫⁻ x, ∑' i, ‖f i x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have h := lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_mul_lintegral μ f hp0 hp0.le
  simp only [div_self hp0.ne', ENNReal.rpow_one] at h
  rw [mul_assoc]
  exact h.trans (by gcongr; exact lintegral_tsum_maximalFunction_rpow_le μ hf hp)

variable (μ) in
/-- **The vector-valued maximal inequality for the uncentred maximal function above the exponent of
the sum**: for `1 < r < p` and a countable family `fᵢ`, on a real normed space of dimension `n` with
an additive Haar measure, the `ℓʳ`-valued uncentred maximal function is bounded on `Lᵖ(ℓʳ)`:

`∫⁻ (∑' i, (M_u fᵢ) ^ r) ^ (p / r) ∂μ ≤ (2ⁿ) ^ p C ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (p / r) ∂μ`,

where `C` is the constant of the centred inequality
`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt`. -/
theorem lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_of_exponent_lt {f : κ → E → F}
    (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {r p : ℝ} (hr : 1 < r) (hrp : r < p) :
    ∫⁻ x, (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
      (2 ^ finrank ℝ E) ^ p *
        (ENNReal.ofReal (2 * r * 2 ^ (r - 1) / (r - 1)) * 5 ^ finrank ℝ E *
          (ENNReal.ofReal (2 * (p / (p - r)) * 2 ^ (p / (p - r) - 1) / (p / (p - r) - 1)) *
            4 ^ finrank ℝ E) ^ ((p - r) / p)) ^ (p / r) *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  rw [mul_assoc]
  refine (lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_mul_lintegral μ f (by linarith)
    (by linarith)).trans ?_
  gcongr
  exact lintegral_rpow_tsum_maximalFunction_rpow_le_of_exponent_lt μ hf hr hrp

end FiniteDimensional

section Transfer

variable {ι : Type*} [Fintype ι] [Nonempty ι] [Countable κ] {r : ℝ}

variable (μ) in
/-- **The weak type `(1, 1)` vector-valued maximal inequality for the uncentred maximal function.**
Let `μ` be an additive Haar measure on a real normed space `E` of positive dimension `n`, let
`e : E ≃L[ℝ] (ι → ℝ)` be a continuous linear equivalence, and let `1 < r`. For every countable
family `fᵢ` and every `t`,

`t μ {(∑' i, (M_u fᵢ) ^ r) ^ (1 / r) > t} ≤ 2ⁿ C ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (1 / r) ∂μ`,

where `C = (‖e‖ ‖e⁻¹‖)ⁿ A` is the constant of the centred inequality
`TauCeti.mul_measure_lt_tsum_maximalFunction_rpow_rpow_inv_le`, with
`A = TauCeti.vectorMaximalFunctionWeakConst n r`. -/
theorem mul_measure_lt_tsum_uncenteredMaximalFunction_rpow_rpow_inv_le (e : E ≃L[ℝ] (ι → ℝ))
    {f : κ → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) (hr : 1 < r) (t : ℝ≥0∞) :
    t * μ {x | t < (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ r⁻¹} ≤
      2 ^ Fintype.card ι *
        (ENNReal.ofReal ((‖(e : E →L[ℝ] (ι → ℝ))‖ * ‖(e.symm : (ι → ℝ) →L[ℝ] E)‖) ^
          Fintype.card ι) * vectorMaximalFunctionWeakConst (Fintype.card ι) r) *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ r⁻¹ ∂μ := by
  have := e.symm.toLinearEquiv.finiteDimensional
  have hn : finrank ℝ E = Fintype.card ι := by
    rw [e.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card]
  set c : ℝ≥0∞ := 2 ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hc' : c ≠ ∞ := by finiteness
  -- The `ℓʳ` norm of the uncentred maximal functions is at most `c` times the centred one.
  have hle (x : E) : (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ r⁻¹ ≤
      c * (∑' i, maximalFunction μ (f i) x ^ r) ^ r⁻¹ := by
    simpa only [one_div, ENNReal.rpow_one, hn] using
      tsum_uncenteredMaximalFunction_rpow_rpow_le μ f (s := 1) (by linarith) zero_le_one x
  have hsub : {x | t < (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ r⁻¹} ⊆
      {x | t / c < (∑' i, maximalFunction μ (f i) x ^ r) ^ r⁻¹} := fun x hx => by
    rw [mem_ofPred_eq, ENNReal.div_lt_iff (.inl hc) (.inl hc'), mul_comm]
    exact hx.trans_le (hle x)
  calc t * μ {x | t < (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ r⁻¹}
      ≤ c * (t / c * μ {x | t / c < (∑' i, maximalFunction μ (f i) x ^ r) ^ r⁻¹}) := by
        rw [← mul_assoc, ENNReal.mul_div_cancel hc hc']
        gcongr
    _ ≤ _ := by
        rw [mul_assoc c]
        exact mul_le_mul_right (mul_measure_lt_tsum_maximalFunction_rpow_rpow_inv_le μ e hf hr _) c

variable (μ) in
/-- **The vector-valued maximal inequality for the uncentred maximal function below the exponent of
the sum.** Let `μ` be an additive Haar measure on a real normed space `E` of positive dimension `n`,
let `e : E ≃L[ℝ] (ι → ℝ)` be a continuous linear equivalence, and let `1 < p < r`. For every
countable family `fᵢ`, the `ℓʳ`-valued uncentred maximal function is bounded on `Lᵖ(ℓʳ)`:

`∫⁻ (∑' i, (M_u fᵢ) ^ r) ^ (p / r) ∂μ ≤ (2ⁿ) ^ p C ∫⁻ (∑' i, ‖fᵢ‖ₑ ^ r) ^ (p / r) ∂μ`,

where `C` is the constant of the centred inequality
`TauCeti.lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent`. -/
theorem lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_of_lt_exponent
    (e : E ≃L[ℝ] (ι → ℝ)) {f : κ → E → F} (hf : ∀ i, AEMeasurable (fun x => ‖f i x‖ₑ) μ) {p : ℝ}
    (hp : 1 < p) (hpr : p < r) :
    ∫⁻ x, (∑' i, uncenteredMaximalFunction μ (f i) x ^ r) ^ (p / r) ∂μ ≤
      (2 ^ Fintype.card ι) ^ p *
        (ENNReal.ofReal ((‖(e : E →L[ℝ] (ι → ℝ))‖ * ‖(e.symm : (ι → ℝ) →L[ℝ] E)‖) ^
            Fintype.card ι) ^ p *
          (ENNReal.ofReal (p / (p - 1)) * (2 * vectorMaximalFunctionWeakConst (Fintype.card ι) r) +
            ENNReal.ofReal (p / (r - p)) * (2 ^ r * maximalFunctionConst (Fintype.card ι) r))) *
        ∫⁻ x, (∑' i, ‖f i x‖ₑ ^ r) ^ (p / r) ∂μ := by
  have := e.symm.toLinearEquiv.finiteDimensional
  have hn : finrank ℝ E = Fintype.card ι := by
    rw [e.toLinearEquiv.finrank_eq, finrank_fintype_fun_eq_card]
  rw [mul_assoc, ← hn]
  refine (lintegral_rpow_tsum_uncenteredMaximalFunction_rpow_le_mul_lintegral μ f (by linarith)
    (by linarith)).trans ?_
  gcongr
  simpa only [hn] using lintegral_rpow_tsum_maximalFunction_rpow_le_of_lt_exponent μ e hf hp hpr

end Transfer

end TauCeti
