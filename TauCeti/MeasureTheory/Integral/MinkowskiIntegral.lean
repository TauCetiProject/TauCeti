/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Minkowski's integral inequality

For `1 ≤ p` and a jointly a.e. measurable `f : α → β → ℝ≥0∞` on a product of two s-finite measure
spaces,

`(∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν`:

the `Lᵖ(μ)` seminorm of an integral over `ν` is at most the integral over `ν` of the `Lᵖ(μ)`
seminorms. This is the continuous form of Minkowski's inequality
`ENNReal.lintegral_Lp_add_le` for a sum of two functions. A typical use bounds the `Lᵖ` size of a
quantity accumulated along a time interval, such as the length `∫ |γ'|(t) dt` of a random curve,
by the time integral of the `Lᵖ` sizes of the integrand.

The statement is in `ℝ≥0∞`, so it needs no integrability hypotheses.

The proof is by duality. Write `G x = ∫⁻ y, f x y ∂ν` and let `R` be the right-hand side. Hölder's
inequality in `x` for each `y`, followed by Tonelli's theorem, gives
`∫⁻ x, G x * h x ∂μ ≤ R * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q)` for every measurable `h`, where `q` is the
conjugate exponent. When `μ` is finite, testing against `min G n ^ (p - 1)` bounds the integrals
of the truncations `min G n ^ p`, which are finite, and monotone convergence removes the
truncation. An s-finite `μ` is the supremum of finite measures below it, and both sides of the
inequality are monotone in `μ`.

A typical consequence bounds a weighted `Lʳ` norm, over a parameter `t`, of the integrals of `g`
over a family of sets `{x | R t x}`: pulling the power inside makes it an integral of `g` against
the `Lʳ` norms in `t` of the truncated weights (`TauCeti.lintegral_mul_setLIntegral_rpow_le`).
Off-diagonal Marcinkiewicz interpolation uses it with the sets cut out by a height `c * t ^ γ`.

Applied to the counting measure on a countable index type and to the normalised restriction of `μ`
to a set `s`, it says that the `ℓʳ` norm of the averages over `s` of a countable family is at most
the average over `s` of its pointwise `ℓʳ` norm (`TauCeti.tsum_setLAverage_rpow_le`).

## Main declarations

* `TauCeti.lintegral_Lp_lintegral_le`: Minkowski's integral inequality.
* `TauCeti.lintegral_rpow_le_of_lintegral_rpow_eq_mul`: a moment comparison
  `∫⁻ N ^ r ≤ K ^ r (∫⁻ N ^ s) ^ (r / s)` follows from the same comparison for a family of test
  functions whose `r`-th powers average to a constant multiple of `N ^ r`.
* `TauCeti.sum_Lp_lintegral_le`: Minkowski's integral inequality for a finite family, the case of
  the counting measure on a finite set, for an arbitrary measure `μ`.
* `TauCeti.lintegral_mul_setLIntegral_rpow_le`: Minkowski's integral inequality for weighted
  truncations.
* `TauCeti.lintegral_mul_setLIntegral_rpow_le_of_le`: its form for a power weight `t ^ s` on
  `(0, ∞)`, given a bound on each truncation of the weight.
* `TauCeti.lintegral_mul_setLIntegral_ofReal_mul_rpow_lt_le`,
  `TauCeti.lintegral_mul_setLIntegral_le_ofReal_mul_rpow_le`: the two endpoint estimates for the
  truncations of `f` above and up to a height `c * t ^ γ`.
* `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`: Minkowski's integral inequality for
  the `Lᵖ` seminorm of a Bochner integral, `1 ≤ p < ∞`.
* `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`: the same for `1 ≤ p ≤ ∞`, for integrands
  continuous in the variable of the `Lᵖ` norm.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_integral_le_of_eLpNorm_le` bounds the `Lᵖ`
  seminorm of a Bochner integral by a uniform bound on the sections times the mass of the
  integrating measure, for `1 ≤ p ≤ ∞`.
* `TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le`: if almost every section `K · y` of a kernel has
  `Lᵖ` norm at most `C`, then `‖x ↦ ∫⁻ y, f y * K x y ∂ν‖_p ≤ (∫⁻ f) * C`, for `1 ≤ p ≤ ∞`.
* `TauCeti.tsum_setLAverage_rpow_le`: Minkowski's inequality for the averages of a countable
  family.

* `TauCeti.abs_integral_pair_rpow_le_of_ae_le`:
  two-coordinate Minkowski for Bochner integrals.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.19.
-/

public section

namespace TauCeti

open MeasureTheory Set Function
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The duality bound behind Minkowski's integral inequality: by Hölder's inequality in `x` for
each `y` and Tonelli's theorem, pairing `x ↦ ∫⁻ y, f x y ∂ν` with `h` costs at most the right-hand
side of Minkowski's inequality times the `L^q` seminorm of `h`. -/
private lemma lintegral_lintegral_mul_le [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) {h : α → ℝ≥0∞} (hh : Measurable h) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∫⁻ x, (∫⁻ y, f x y ∂ν) * h x ∂μ ≤
      (∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν) * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) := by
  calc ∫⁻ x, (∫⁻ y, f x y ∂ν) * h x ∂μ = ∫⁻ x, ∫⁻ y, f x y * h x ∂ν ∂μ :=
        lintegral_congr fun x ↦ (lintegral_mul_const _ (hf.comp measurable_prodMk_left)).symm
    _ = ∫⁻ y, ∫⁻ x, f x y * h x ∂μ ∂ν :=
        lintegral_lintegral_swap (hf.mul (hh.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ∂ν :=
        lintegral_mono fun y ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
          (hf.comp measurable_prodMk_right).aemeasurable hh.aemeasurable
    _ = _ := lintegral_mul_const _ (((hf.pow_const p).lintegral_prod_left' (μ := μ)).pow_const _)

/-- Minkowski's integral inequality for a jointly measurable integrand, a finite measure `μ` and
`1 < p`. Testing the duality bound against `min (∫⁻ y, f x y ∂ν) n ^ (p - 1)` bounds the integrals
of the truncations `min (∫⁻ y, f x y ∂ν) n ^ p`, which are finite, and monotone convergence removes
the truncation. -/
private lemma lintegral_Lp_lintegral_le_of_isFiniteMeasure [IsFiniteMeasure μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  set R := ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν
  set G : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, f x y ∂ν
  have hG : Measurable G := hf.lintegral_prod_right' (ν := ν)
  have hp0 : 0 < p := one_pos.trans hp
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  have hT (n : ℕ) : Measurable fun x ↦ min (G x) n := hG.min measurable_const
  have hN (n : ℕ) : ∫⁻ x, min (G x) n ^ p ∂μ ≤ R ^ p := by
    set N := ∫⁻ x, min (G x) n ^ p ∂μ
    have hfin : N ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (min_le_right (G x) n) hp0.le)
      simpa [lintegral_const] using
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
          (measure_ne_top μ univ)
    have h1 : N ≤ R * N ^ (1 / p.conjExponent) := by
      calc N ≤ ∫⁻ x, G x * min (G x) n ^ (p - 1) ∂μ := lintegral_mono fun x ↦ by
            calc min (G x) n ^ p = min (G x) n * min (G x) n ^ (p - 1) := by
                  conv_lhs => rw [← add_sub_cancel 1 p, ENNReal.rpow_add_of_nonneg _ _ zero_le_one
                    (sub_nonneg.2 hp.le), ENNReal.rpow_one]
              _ ≤ _ := by gcongr; exact min_le_left _ _
        _ ≤ R * (∫⁻ x, (min (G x) n ^ (p - 1)) ^ p.conjExponent ∂μ) ^ (1 / p.conjExponent) :=
            lintegral_lintegral_mul_le hf ((hT n).pow_const _) hpq
        _ = _ := by simp_rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj, N]
    -- `N ≤ R * N ^ (1 / q)` with `N` finite gives `N ^ (1 / p) ≤ R`.
    rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
    rcases eq_or_ne N 0 with hN0 | hN0
    · simp [hN0, hp0]
    have hsplit : N ^ (1 / p) * N ^ (1 / p.conjExponent) = N := by
      rw [← ENNReal.rpow_add _ _ hN0 hfin, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hfin).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hpq.symm.pos).le hfin)).1 (hsplit.trans_le h1)
  have hsup (x : α) : G x ^ p = ⨆ n : ℕ, min (G x) n ^ p := by
    rw [← ENNReal.iSup_rpow_of_pos hp0, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, lintegral_congr hsup,
    lintegral_iSup (fun n ↦ (hT n).pow_const p) fun n m hnm x ↦ by dsimp only; gcongr]
  exact iSup_le hN

/-- Minkowski's integral inequality for a jointly measurable integrand. An s-finite measure `μ` is
the supremum of finite measures below it, so the bound follows from the finite case. -/
private lemma lintegral_Lp_lintegral_le_of_measurable [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with rfl | hp1
  · simpa using (lintegral_lintegral_swap hf.aemeasurable).le
  have hp0 : 0 < p := one_pos.trans hp1
  -- The finite partial sums `m s` of a sequence of finite measures adding up to `μ`.
  set m : Finset ℕ → Measure α := fun s ↦ ∑ i ∈ s, sfiniteSeq μ i
  have hμ (g : α → ℝ≥0∞) : ∫⁻ x, g x ∂μ = ⨆ s, ∫⁻ x, g x ∂m s := by
    conv_lhs => rw [← sum_sfiniteSeq μ, lintegral_sum_measure, tsum_eq_iSup_sum]
    simp_rw [m, lintegral_finsetSum_measure]
  have hm (s : Finset ℕ) (g : α → ℝ≥0∞) : ∫⁻ x, g x ∂m s ≤ ∫⁻ x, g x ∂μ :=
    hμ g ▸ le_iSup (fun s ↦ ∫⁻ x, g x ∂m s) s
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, hμ]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  exact (lintegral_Lp_lintegral_le_of_isFiniteMeasure hf hp1).trans
    (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hm s _) (one_div_pos.2 hp0).le)


/-- **Minkowski's integral inequality.** For `1 ≤ p` and a jointly a.e. measurable
`f : α → β → ℝ≥0∞`, the `Lᵖ(μ)` seminorm of `x ↦ ∫⁻ y, f x y ∂ν` is at most the integral over `ν`
of the `Lᵖ(μ)` seminorms of the functions `x ↦ f x y`:
`(∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν`. -/
theorem lintegral_Lp_lintegral_le [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  set g : α → β → ℝ≥0∞ := curry (hf.mk _)
  have hg : Measurable (uncurry g) := by simpa [g] using hf.measurable_mk
  have hfg : ∀ᵐ z ∂μ.prod ν, uncurry f z = uncurry g z := by
    filter_upwards [hf.ae_eq_mk] with z hz
    simpa [g] using hz
  -- Replace `f` by its measurable modification `g` on both sides.
  have hL : ∀ᵐ x ∂μ, ∫⁻ y, f x y ∂ν = ∫⁻ y, g x y ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx using lintegral_congr_ae hx
  have hR : ∀ᵐ y ∂ν, ∫⁻ x, f x y ^ p ∂μ = ∫⁻ x, g x y ^ p ∂μ := by
    have hswap : ∀ᵐ z ∂ν.prod μ, uncurry f z.swap = uncurry g z.swap :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hfg
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact lintegral_congr_ae (hy.mono fun x hx ↦ by simpa using congrArg (· ^ p) hx)
  rw [lintegral_congr_ae (hL.mono fun x hx ↦ by rw [hx]),
    lintegral_congr_ae (hR.mono fun y hy ↦ by rw [hy])]
  exact lintegral_Lp_lintegral_le_of_measurable hg hp

/-- **Averaging a moment comparison.** Let `F x : β → ℝ≥0∞`, for `x : α`, be a jointly measurable
family of test functions whose `r`-th powers, averaged over `x` against `μ`, recover `N ^ r` up to a
constant factor `c ∈ (0, ∞)`: `∫⁻ x, F x y ^ r ∂μ = N y ^ r * c`. If every `F x` satisfies the
moment comparison `∫⁻ (F x) ^ r ∂ν ≤ K ^ r (∫⁻ (F x) ^ s ∂ν) ^ (r / s)` with `0 < s ≤ r`, then so
does `N`. The proof is Tonelli's theorem followed by Minkowski's integral inequality at exponent
`r / s ≥ 1`. -/
theorem lintegral_rpow_le_of_lintegral_rpow_eq_mul [SFinite μ] [SFinite ν] {F : α → β → ℝ≥0∞}
    (hF : Measurable (uncurry F)) {N : β → ℝ≥0∞} {r s : ℝ} {c K : ℝ≥0∞} (hs : 0 < s)
    (hsr : s ≤ r) (hc0 : c ≠ 0) (hctop : c ≠ ∞) (hiso : ∀ y, ∫⁻ x, F x y ^ r ∂μ = N y ^ r * c)
    (hfix : ∀ x, ∫⁻ y, F x y ^ r ∂ν ≤ K ^ r * (∫⁻ y, F x y ^ s ∂ν) ^ (r / s)) :
    ∫⁻ y, N y ^ r ∂ν ≤ K ^ r * (∫⁻ y, N y ^ s ∂ν) ^ (r / s) := by
  have hr : 0 < r := hs.trans_le hsr
  have ht : 0 < r / s := div_pos hr hs
  -- The exponent identities used to move between the powers `s`, `r` and `r / s`.
  have hpow (a : ℝ≥0∞) : (a ^ s) ^ (r / s) = a ^ r := by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ r hs.ne']
  have hrs : r * (s / r) = s := mul_div_cancel₀ s hr.ne'
  have hsrrs : s / r * (r / s) = 1 := by field_simp
  -- Minkowski's integral inequality moves the `r / s`-th power average in `x` inside.
  have hmink : ∫⁻ x, (∫⁻ y, F x y ^ s ∂ν) ^ (r / s) ∂μ ≤
      (c ^ (s / r) * ∫⁻ y, N y ^ s ∂ν) ^ (r / s) := by
    have h := lintegral_Lp_lintegral_le (μ := μ) (ν := ν) (f := fun x y ↦ F x y ^ s)
      (hF.pow_const s).aemeasurable (p := r / s) ((one_le_div hs).2 hsr)
    rw [one_div, ENNReal.rpow_inv_le_iff ht] at h
    refine h.trans_eq ?_
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (div_pos hs hr).le hctop)]
    refine lintegral_congr fun y ↦ ?_
    simp_rw [hpow, hiso]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 ht.le), ← ENNReal.rpow_mul, inv_div, hrs,
      mul_comm]
  refine (ENNReal.mul_le_mul_iff_right hc0 hctop).1 ?_
  calc c * ∫⁻ y, N y ^ r ∂ν
      = ∫⁻ y, ∫⁻ x, F x y ^ r ∂μ ∂ν := by
        rw [← lintegral_const_mul' _ _ hctop]
        exact lintegral_congr fun y ↦ by rw [hiso, mul_comm]
    _ = ∫⁻ x, ∫⁻ y, F x y ^ r ∂ν ∂μ :=
        lintegral_lintegral_swap ((hF.comp measurable_swap).pow_const r).aemeasurable
    _ ≤ ∫⁻ x, K ^ r * (∫⁻ y, F x y ^ s ∂ν) ^ (r / s) ∂μ := lintegral_mono hfix
    _ = K ^ r * ∫⁻ x, (∫⁻ y, F x y ^ s ∂ν) ^ (r / s) ∂μ :=
        lintegral_const_mul _ (((hF.pow_const s).lintegral_prod_right').pow_const _)
    _ ≤ K ^ r * (c ^ (s / r) * ∫⁻ y, N y ^ s ∂ν) ^ (r / s) := by gcongr
    _ = c * (K ^ r * (∫⁻ y, N y ^ s ∂ν) ^ (r / s)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul, hsrrs, ENNReal.rpow_one]
        ring

/-- **Minkowski's integral inequality for a finite family.** For `1 ≤ p`, the `ℓᵖ` norm of the
integrals of finitely many functions is at most the integral of their pointwise `ℓᵖ` norm:
`(∑ᵢ (∫⁻ fᵢ) ^ p) ^ (1 / p) ≤ ∫⁻ (∑ᵢ fᵢ ^ p) ^ (1 / p)`. The measure need not be σ-finite. -/
theorem sum_Lp_lintegral_le {ι : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ p) ^ (1 / p) ≤ ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set W := ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) ∂μ
  have hW : AEMeasurable (fun x ↦ (∑ i ∈ s, f i x ^ p) ^ (1 / p)) μ :=
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const p).pow_const _
  -- Each integral is at most `W`, since each `fᵢ` is at most the pointwise `ℓᵖ` norm.
  have hle (i : ι) (hi : i ∈ s) : ∫⁻ x, f i x ∂μ ≤ W := lintegral_mono fun x ↦ by
    calc f i x = (f i x ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (∑ j ∈ s, f j x ^ p) ^ (1 / p) := by
          gcongr
          exact Finset.single_le_sum (f := fun j ↦ f j x ^ p) (fun _ _ ↦ zero_le) hi
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [W, div_one, ENNReal.rpow_one]
    exact (lintegral_finsetSum' s hf).symm.le
  set V := ∑ i ∈ s, (∫⁻ x, f i x ∂μ) ^ p
  -- If some integral is infinite, so is `W`.
  by_cases hVtop : V = ∞
  · obtain ⟨i, hi, h⟩ := ENNReal.sum_eq_top.1 hVtop
    rw [ENNReal.rpow_eq_top_iff_of_pos hp0] at h
    have hWtop := hle i hi
    rw [h, top_le_iff] at hWtop
    rw [hWtop]
    exact le_top
  rcases eq_or_ne V 0 with hV0 | hV0
  · rw [hV0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  -- Hölder's inequality with the conjugate exponent `q` gives `V ≤ W * V ^ (1 / q)`.
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := .conjExponent hp1
  have key : V ≤ W * V ^ (1 / q) := by
    calc V = ∑ i ∈ s, (∫⁻ x, f i x ∂μ) * (∫⁻ x, f i x ∂μ) ^ (p - 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have := ENNReal.rpow_add_of_nonneg (x := ∫⁻ x, f i x ∂μ) 1 (p - 1) zero_le_one
            (by linarith)
          rwa [add_sub_cancel, ENNReal.rpow_one] at this
      _ = ∫⁻ x, ∑ i ∈ s, f i x * (∫⁻ x, f i x ∂μ) ^ (p - 1) ∂μ := by
          rw [lintegral_finsetSum' s fun i hi ↦ (hf i hi).mul_const _]
          exact Finset.sum_congr rfl fun i hi ↦ (lintegral_mul_const'' _ (hf i hi)).symm
      _ ≤ ∫⁻ x, (∑ i ∈ s, f i x ^ p) ^ (1 / p) * V ^ (1 / q) ∂μ := by
          refine lintegral_mono fun x ↦ (ENNReal.inner_le_Lp_mul_Lq s _ _ hpq).trans_eq ?_
          rw [show ∑ i ∈ s, ((∫⁻ x, f i x ∂μ) ^ (p - 1)) ^ q = V from
            Finset.sum_congr rfl fun i _ ↦ by rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]]
      _ = W * V ^ (1 / q) := lintegral_mul_const'' _ hW
  -- Cancel `V ^ (1 / q)`, which is positive and finite.
  have hq0 : 0 < 1 / q := one_div_pos.2 hpq.symm.pos
  have hsplit : V ^ (1 / p) * V ^ (1 / q) = V := by
    rw [← ENNReal.rpow_add _ _ hV0 hVtop, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hV0)
    hq0.le).ne' (ENNReal.rpow_ne_top_of_nonneg hq0.le hVtop)).1 (hsplit.trans_le key)

/-- **Minkowski's integral inequality for weighted truncations.** For `1 ≤ r`, a weight `w` and a
measurable relation `R`, the weighted `Lʳ(ν)` norm in `t` of the truncated integrals
`∫⁻ x in {x | R t x}, g x ∂μ` is at most the integral of `g` against the `Lʳ(ν)` norms in `t` of
the truncations of the weight:

`∫⁻ t, w t * (∫⁻ x in {R t ·}, g ∂μ) ^ r ∂ν ≤
  (∫⁻ x, g x * (∫⁻ t in {R · x}, w ∂ν) ^ r⁻¹ ∂μ) ^ r`. -/
theorem lintegral_mul_setLIntegral_rpow_le [SFinite ν] [SFinite μ] {R : β → α → Prop}
    (hR : MeasurableSet {z : β × α | R z.1 z.2}) {w : β → ℝ≥0∞} (hw : AEMeasurable w ν)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {r : ℝ} (hr : 1 ≤ r) :
    ∫⁻ t, w t * (∫⁻ x in {x | R t x}, g x ∂μ) ^ r ∂ν ≤
      (∫⁻ x, g x * (∫⁻ t, {t | R t x}.indicator w t ∂ν) ^ r⁻¹ ∂μ) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  -- The integrand `F t x = w t ^ r⁻¹ * g x` on the relation, and `0` off it.
  set F : β → α → ℝ≥0∞ := fun t x ↦
    {z : β × α | R z.1 z.2}.indicator (fun z ↦ w z.1 ^ r⁻¹ * g z.2) (t, x)
  have hF : AEMeasurable (uncurry F) (ν.prod μ) :=
    ((hw.pow_const _).comp_fst.mul hg.comp_snd).indicator hR
  have hRx : ∀ t, MeasurableSet {x | R t x} := fun t ↦ measurable_prodMk_left hR
  have hRt : ∀ x, MeasurableSet {t | R t x} := fun x ↦ measurable_prodMk_right hR
  have hFR : ∀ t x, F t x = {x | R t x}.indicator (fun x ↦ w t ^ r⁻¹ * g x) x :=
    fun _ _ ↦ rfl
  have hFR' : ∀ t x, F t x = {t | R t x}.indicator (fun t ↦ w t ^ r⁻¹ * g x) t :=
    fun _ _ ↦ rfl
  -- The integral of `F` over the space at a fixed parameter.
  have hslice : ∀ t, ∫⁻ x, F t x ∂μ = w t ^ r⁻¹ * ∫⁻ x in {x | R t x}, g x ∂μ := fun t ↦ by
    simp_rw [hFR, lintegral_indicator (hRx t), lintegral_const_mul'' _ hg.restrict]
  -- The integral of `F ^ r` over the parameters at a fixed point.
  have hsec : ∀ x, ∫⁻ t, F t x ^ r ∂ν = g x ^ r * ∫⁻ t, {t | R t x}.indicator w t ∂ν :=
    fun x ↦ by
      rw [← lintegral_const_mul'' _ (hw.indicator (hRt x))]
      refine lintegral_congr fun t ↦ ?_
      by_cases h : R t x
      · rw [hFR', indicator_of_mem (s := {t | R t x}) h, indicator_of_mem (s := {t | R t x}) h,
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.rpow_inv_rpow hr0.ne', mul_comm]
      · rw [hFR', indicator_of_notMem (s := {t | R t x}) h,
          indicator_of_notMem (s := {t | R t x}) h, mul_zero, ENNReal.zero_rpow_of_pos hr0]
  have hmink := lintegral_Lp_lintegral_le (μ := ν) (ν := μ) (f := F) hF hr
  rw [one_div, ENNReal.rpow_inv_le_iff hr0] at hmink
  calc ∫⁻ t, w t * (∫⁻ x in {x | R t x}, g x ∂μ) ^ r ∂ν = ∫⁻ t, (∫⁻ x, F t x ∂μ) ^ r ∂ν := by
        refine lintegral_congr fun t ↦ ?_
        rw [hslice, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.rpow_inv_rpow hr0.ne']
    _ ≤ _ := hmink
    _ = _ := by
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [hsec, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr0.le), ← ENNReal.rpow_mul,
          mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one]

/-- **Minkowski's integral inequality for power-weighted truncations.** If the truncation of the
weight `t ^ s` at each point `x` is at most `K f(x) ^ (qᵢ (p - pᵢ) / pᵢ)`, then the `t ^ s`-weighted
integral in `t` of the `(qᵢ / pᵢ)`-th powers of the truncated integrals of `f ^ pᵢ` is at most
`K (∫⁻ f ^ p) ^ (qᵢ / pᵢ)`. This is the estimate for one endpoint in Marcinkiewicz interpolation
and in the real interpolation of `Lᵖ` spaces, where the truncations cut `f` at a power `c t ^ γ` of
the parameter. -/
theorem lintegral_mul_setLIntegral_rpow_le_of_le [SFinite μ] {f : α → ℝ≥0∞} {p : ℝ}
    {R : ℝ → α → Prop} (hR : MeasurableSet {z : ℝ × α | R z.1 z.2}) (hf : AEMeasurable f μ)
    {pᵢ qᵢ s K : ℝ} (hpᵢ : 0 < pᵢ) (hpq : pᵢ ≤ qᵢ)
    (hinner : ∀ x, ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | R t x}.indicator (fun t => ENNReal.ofReal (t ^ s)) t ≤
      ENNReal.ofReal K * f x ^ (qᵢ * (p - pᵢ) / pᵢ)) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        (∫⁻ x in {x | R t x}, f x ^ pᵢ ∂μ) ^ (qᵢ / pᵢ) ≤
      ENNReal.ofReal K * (∫⁻ x, f x ^ p ∂μ) ^ (qᵢ / pᵢ) := by
  have hqᵢ : 0 < qᵢ := hpᵢ.trans_le hpq
  have hr : 1 ≤ qᵢ / pᵢ := (one_le_div hpᵢ).2 hpq
  have hr0 : 0 < qᵢ / pᵢ := by positivity
  have hexp : qᵢ * (p - pᵢ) / pᵢ * (qᵢ / pᵢ)⁻¹ = p - pᵢ := by
    field_simp
  have hpt : ∀ x, f x ^ pᵢ * (∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | R t x}.indicator (fun t => ENNReal.ofReal (t ^ s)) t) ^ (qᵢ / pᵢ)⁻¹ ≤
      ENNReal.ofReal K ^ (qᵢ / pᵢ)⁻¹ * f x ^ p := fun x =>
    calc _ ≤ f x ^ pᵢ * (ENNReal.ofReal K * f x ^ (qᵢ * (p - pᵢ) / pᵢ)) ^ (qᵢ / pᵢ)⁻¹ := by
          gcongr
          exact hinner x
      _ = ENNReal.ofReal K ^ (qᵢ / pᵢ)⁻¹ * (f x ^ pᵢ * f x ^ (p - pᵢ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, hexp]
          ring
      _ ≤ ENNReal.ofReal K ^ (qᵢ / pᵢ)⁻¹ * f x ^ p := by
          gcongr
          simpa using ENNReal.le_rpow_add (f x) pᵢ (p - pᵢ)
  calc _ ≤ _ := lintegral_mul_setLIntegral_rpow_le hR
        (measurable_id.pow_const s).ennreal_ofReal.aemeasurable (hf.pow_const pᵢ) hr
    _ ≤ (∫⁻ x, ENNReal.ofReal K ^ (qᵢ / pᵢ)⁻¹ * f x ^ p ∂μ) ^ (qᵢ / pᵢ) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) hr0.le
    _ = ENNReal.ofReal K * (∫⁻ x, f x ^ p ∂μ) ^ (qᵢ / pᵢ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one]

/-- **The endpoint estimate above a height.** Truncate `f` above the height `c * t ^ γ`, where the
exponents are tied by `(s + 1) / γ = qᵢ (p - pᵢ) / pᵢ` with `pᵢ < p`. Then the `t ^ s`-weighted
integral in `t` of the `(qᵢ / pᵢ)`-th powers of the truncated integrals of `f ^ pᵢ` is at most
`c ^ (qᵢ (pᵢ - p) / pᵢ) / |s + 1| (∫⁻ f ^ p) ^ (qᵢ / pᵢ)`. -/
theorem lintegral_mul_setLIntegral_ofReal_mul_rpow_lt_le [SFinite μ] {f : α → ℝ≥0∞}
    (hf : Measurable f) {p pᵢ qᵢ s γ c : ℝ} (hc : 0 < c) (hpᵢ : 0 < pᵢ) (hpq : pᵢ ≤ qᵢ)
    (hlt : pᵢ < p) (hγ : (s + 1) / γ = qᵢ * (p - pᵢ) / pᵢ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        (∫⁻ x in {x | ENNReal.ofReal (c * t ^ γ) < f x}, f x ^ pᵢ ∂μ) ^ (qᵢ / pᵢ) ≤
      ENNReal.ofReal (c ^ (qᵢ * (pᵢ - p) / pᵢ) / |s + 1|) * (∫⁻ x, f x ^ p ∂μ) ^ (qᵢ / pᵢ) := by
  refine lintegral_mul_setLIntegral_rpow_le_of_le (measurableSet_ofReal_mul_rpow_lt hf c γ)
    hf.aemeasurable hpᵢ hpq fun x => ?_
  have hin := lintegral_indicator_ofReal_mul_rpow_lt_le hc
    (hγ ▸ div_pos (mul_pos (hpᵢ.trans_le hpq) (sub_pos.2 hlt)) hpᵢ) (f x)
  rwa [hγ, ← neg_div, ← mul_neg, neg_sub] at hin

/-- **The endpoint estimate up to a height.** Truncate `f` up to the height `c * t ^ γ`, where the
exponents are tied by `(s + 1) / γ = qᵢ (p - pᵢ) / pᵢ` with `p < pᵢ`. Then the `t ^ s`-weighted
integral in `t` of the `(qᵢ / pᵢ)`-th powers of the truncated integrals of `f ^ pᵢ` is at most
`c ^ (qᵢ (pᵢ - p) / pᵢ) / |s + 1| (∫⁻ f ^ p) ^ (qᵢ / pᵢ)`. -/
theorem lintegral_mul_setLIntegral_le_ofReal_mul_rpow_le [SFinite μ] {f : α → ℝ≥0∞}
    (hf : Measurable f) {p pᵢ qᵢ s γ c : ℝ} (hc : 0 < c) (hpᵢ : 0 < pᵢ) (hpq : pᵢ ≤ qᵢ)
    (hlt : p < pᵢ) (hγ : (s + 1) / γ = qᵢ * (p - pᵢ) / pᵢ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ s) *
        (∫⁻ x in {x | f x ≤ ENNReal.ofReal (c * t ^ γ)}, f x ^ pᵢ ∂μ) ^ (qᵢ / pᵢ) ≤
      ENNReal.ofReal (c ^ (qᵢ * (pᵢ - p) / pᵢ) / |s + 1|) * (∫⁻ x, f x ^ p ∂μ) ^ (qᵢ / pᵢ) := by
  refine lintegral_mul_setLIntegral_rpow_le_of_le (measurableSet_le_ofReal_mul_rpow hf c γ)
    hf.aemeasurable hpᵢ hpq fun x => ?_
  have hin := lintegral_indicator_le_ofReal_mul_rpow_le hc
    (hγ ▸ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hpᵢ.trans_le hpq) (sub_neg.2 hlt)) hpᵢ)
    (f x)
  rwa [hγ, ← neg_div, ← mul_neg, neg_sub] at hin

/-- **Minkowski's integral inequality for Bochner integrals.** Let `1 ≤ p < ∞` and let
`F : α → β → E` be jointly a.e. strongly measurable. Then the `Lᵖ(μ)` seminorm of
`x ↦ ∫ y, F x y ∂ν` is at most the integral over `ν` of the `Lᵖ(μ)` seminorms of the functions
`x ↦ F x y`. For `p = ∞` see `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SFinite μ] [SFinite ν] {F : α → β → E}
    (hF : AEStronglyMeasurable (uncurry F) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ ∫ y, F x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ F x y) p μ ∂ν := by
  have hint : AEStronglyMeasurable (fun x ↦ ∫ y, F x y ∂ν) μ := hF.integral_prod_right'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hint]
  calc (∫⁻ x, ‖∫ y, F x y ∂ν‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖F x y‖ₑ ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        gcongr with x
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, (∫⁻ x, ‖F x y‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν :=
        lintegral_Lp_lintegral_le (f := fun x y ↦ ‖F x y‖ₑ) hF.eNorm hp1
    _ ≤ _ := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : AEStronglyMeasurable (fun x ↦ F x y) μ
        · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hy]
        · rw [eLpNorm_of_not_aestronglyMeasurable hy]
          exact le_top

/-- **Minkowski's integral inequality for Bochner integrals.** Let `1 ≤ p ≤ ∞` and let
`F : α → β → E` be jointly a.e. strongly measurable, and continuous in `x` for every `y`, where `μ`
has conull support. Then the `Lᵖ(μ)` seminorm of `x ↦ ∫ y, F x y ∂ν` is at most the integral
over `ν` of the `Lᵖ(μ)` seminorms of the functions `x ↦ F x y`. Continuity is used only for
`p = ∞`, where it turns the almost-everywhere bound `‖F x y‖ ≤ ‖F · y‖_∞` into a bound on the
support, uniformly in `y`; for `p < ∞` see
`TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace α] [SFinite μ] [SFinite ν]
    (hμ : μ.support ∈ ae μ) {F : α → β → E} (hF : AEStronglyMeasurable (uncurry F) (μ.prod ν))
    (hc : ∀ y, Continuous fun x ↦ F x y) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, F x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ F x y) p μ ∂ν := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hint : AEStronglyMeasurable (fun x ↦ ∫ y, F x y ∂ν) μ := hF.integral_prod_right'
    rw [eLpNorm_exponent_top hint]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [hμ] with x hx
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
    rw [eLpNormEssSup_eq_essSup_eNorm]
    exact le_essSup_of_lowerSemicontinuousAt ((hc y).eNorm.lowerSemicontinuous x) hx
  · exact eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hF hp hp_top

/-- **Minkowski's integral inequality with a weight.** Let `1 ≤ p ≤ ∞`, let `f` and `K` be a.e.
measurable, and suppose that for almost every `y` the section `x ↦ K x y` has `Lᵖ(μ)` norm at most
`C`. Then `‖x ↦ ∫⁻ y, f y * K x y ∂ν‖_p ≤ (∫⁻ f) * C`. For a convolution kernel this is Young's
inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ`. -/
theorem eLpNorm_lintegral_mul_le_of_eLpNorm_le [SFinite μ] [SFinite ν] {f : β → ℝ≥0∞}
    {K : α → β → ℝ≥0∞} {C : ℝ≥0∞} (hf : AEMeasurable f ν)
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hC : ∀ᵐ y ∂ν, eLpNorm (K · y) p μ ≤ C) :
    eLpNorm (fun x ↦ ∫⁻ y, f y * K x y ∂ν) p μ ≤ (∫⁻ y, f y ∂ν) * C := by
  have hmeas : AEMeasurable (uncurry fun x y ↦ f y * K x y) (μ.prod ν) := hf.comp_snd.mul hK
  have hF : AEStronglyMeasurable (fun x ↦ ∫⁻ y, f y * K x y ∂ν) μ :=
    hmeas.lintegral_prod_right'.aestronglyMeasurable
  have hsec : ∀ᵐ y ∂ν, AEStronglyMeasurable (K · y) μ :=
    hK.aestronglyMeasurable.prod_swap.prodMk_left
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- The bound holds for a.e. `x` for a.e. `y`; exchange the quantifiers.
    have hswap : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, K x y ≤ C := by
      refine (Measure.ae_ae_comm₀ (p := fun x y ↦ K x y ≤ C)
        (nullMeasurableSet_le hK aemeasurable_const)).2 ?_
      filter_upwards [hsec, hC] with y hy hCy
      rw [eLpNorm_exponent_top hy] at hCy
      filter_upwards [ae_le_eLpNormEssSup (f := (K · y)) (μ := μ)] with x hx
      rw [eNorm_eq_self] at hx
      exact hx.trans hCy
    rw [eLpNorm_exponent_top hF]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hswap] with x hx
    rw [eNorm_eq_self, ← lintegral_mul_const'' _ hf]
    exact lintegral_mono_ae <| hx.mono fun y hy ↦ by gcongr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hF, ← lintegral_mul_const'' _ hf]
  simp only [eNorm_eq_self]
  refine (lintegral_Lp_lintegral_le hmeas hr).trans (lintegral_mono_ae ?_)
  filter_upwards [hsec, hC] with y hy hCy
  calc (∫⁻ x, (f y * K x y) ^ p.toReal ∂μ) ^ (1 / p.toReal)
      = eLpNorm (fun x ↦ f y * K x y) p μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          (hy.aemeasurable.const_mul (f y)).aestronglyMeasurable]
        simp only [eNorm_eq_self]
    _ = f y * eLpNorm (K · y) p μ := eLpNorm_const_mul_ennreal hy
    _ ≤ f y * C := by gcongr

/-- For `1 ≤ p ≤ ∞`, if almost every section of a jointly a.e. strongly measurable kernel
has `Lᵖ(μ)` seminorm at most `C`, its Bochner integral has seminorm at most `ν univ * C`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.eLpNorm_integral_le_of_eLpNorm_le
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SFinite μ] [SFinite ν] {F : α → β → E} {p C : ℝ≥0∞}
    (hF : AEStronglyMeasurable (uncurry F) (μ.prod ν)) (hp : 1 ≤ p)
    (hC : ∀ᵐ y ∂ν, eLpNorm (F · y) p μ ≤ C) :
    eLpNorm (fun x ↦ ∫ y, F x y ∂ν) p μ ≤ ν univ * C := by
  have hK := eLpNorm_lintegral_mul_le_of_eLpNorm_le
    (K := fun x y ↦ ‖F x y‖ₑ) (f := fun _ ↦ 1) (C := C) aemeasurable_const hF.eNorm hp (by
      filter_upwards [hC, hF.prodMk_right] with y hy hmy
      exact (eLpNorm_eNorm _ hmy).trans_le hy)
  simp only [one_mul, lintegral_const] at hK
  refine le_trans (eLpNorm_mono_eNorm hF.integral_prod_right' fun x ↦ ?_) hK
  rw [eNorm_eq_self]
  exact eNorm_integral_le_lintegral_eNorm _

/-- **Minkowski's inequality for averages.** The `ℓʳ` norm of the averages over `s` of a countable
family of functions is at most the average over `s` of their pointwise `ℓʳ` norm:
`∑' i, (⨍⁻_s gᵢ) ^ r ≤ (⨍⁻_s (∑' i, gᵢ ^ r) ^ r⁻¹) ^ r`. -/
theorem tsum_setLAverage_rpow_le {κ : Type*} [Countable κ] [SFinite μ] (s : Set α)
    {g : κ → α → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) {r : ℝ} (hr : 1 ≤ r) :
    ∑' i, (⨍⁻ x in s, g i x ∂μ) ^ r ≤ (⨍⁻ x in s, (∑' i, g i x ^ r) ^ r⁻¹ ∂μ) ^ r := by
  let _ : MeasurableSpace κ := ⊤
  have : MeasurableSingletonClass κ := ⟨fun _ => trivial⟩
  have hmeas : Measurable (uncurry g) := measurable_from_prod_countable_right fun i => hg i
  have key := lintegral_Lp_lintegral_le (μ := Measure.count) (ν := (μ s)⁻¹ • μ.restrict s)
    hmeas.aemeasurable hr
  simp only [lintegral_count, ← setLAverage_eq'] at key
  rw [one_div] at key
  exact (ENNReal.rpow_inv_le_iff (by linarith)).1 key

/-- If the pointwise `ℓʳ` norm of two real functions is bounded by an integrable function
`w` a.e., then the `ℓʳ` norm of their integrals is at most the integral of `w`.
Nonintegrable coordinates contribute zero by the convention for the Bochner integral. -/
theorem abs_integral_pair_rpow_le_of_ae_le {r : ℝ} (hr : 1 ≤ r)
    {u v w : α → ℝ} (hw : Integrable w μ)
    (h : ∀ᵐ x ∂μ, (|u x| ^ r + |v x| ^ r) ^ r⁻¹ ≤ w x) :
    (|∫ x, u x ∂μ| ^ r + |∫ x, v x ∂μ| ^ r) ^ r⁻¹ ≤ ∫ x, w x ∂μ := by
  classical
  let s := ENNReal.ofReal r
  have : Fact (1 ≤ s) := ⟨by simpa [s] using ENNReal.ofReal_le_ofReal hr⟩
  let g (f : α → ℝ) := if Integrable f μ then f else 0
  have hg (f : α → ℝ) : Integrable (g f) μ := by
    by_cases hf : Integrable f μ <;> simp [g, hf]
  have hgi (f : α → ℝ) : ∫ x, f x ∂μ = ∫ x, g f x ∂μ := by
    by_cases hf : Integrable f μ
    · simp [g, hf]
    · simp [g, hf, integral_undef hf]
  have hga (f : α → ℝ) (x : α) : |g f x| ≤ |f x| := by
    by_cases hf : Integrable f μ <;> simp [g, hf]
  let F (x : α) := WithLp.toLp s (g u x, g v x)
  have hs : s.toReal = r := ENNReal.toReal_ofReal (zero_le_one.trans hr)
  have hn (z : WithLp s (ℝ × ℝ)) : ‖z‖ = (|z.fst| ^ r + |z.snd| ^ r) ^ r⁻¹ := by
    simp only [WithLp.prod_norm_eq_add (by rw [hs]; linarith) z, hs, one_div, Real.norm_eq_abs]
  have hdom : ∀ᵐ x ∂μ, ‖F x‖ ≤ w x := by
    filter_upwards [h] with x hx
    refine le_trans ?_ hx
    rw [hn]
    dsimp only [F, WithLp.toLp_fst, WithLp.toLp_snd]
    gcongr (?_ ^ r + ?_ ^ r) ^ r⁻¹ <;> apply hga
  have hF : Integrable F μ := hw.mono'
    ((WithLp.prodContinuousLinearEquiv s ℝ ℝ ℝ).symm.continuous.comp_aestronglyMeasurable
      ((hg u).1.prodMk (hg v).1)) hdom
  calc
    _ = ‖∫ x, F x ∂μ‖ := by
      have h₁ : ∫ x, g u x ∂μ = (∫ x, F x ∂μ).fst :=
        (WithLp.fstL s ℝ ℝ ℝ).integral_comp_comm hF
      have h₂ : ∫ x, g v x ∂μ = (∫ x, F x ∂μ).snd :=
        (WithLp.sndL s ℝ ℝ ℝ).integral_comp_comm hF
      rw [hgi u, hgi v, hn, h₁, h₂]
    _ ≤ ∫ x, ‖F x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono_ae hF.norm hw hdom

end TauCeti
