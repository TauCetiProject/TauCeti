/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Support

/-!
# Variants of Hölder's inequality

For `1 ≤ p ≤ q` and `1/p + 1/r = 1 + 1/q`, and functions `k g : β → ℝ≥0∞`,

`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`.

This is the pointwise step in the proof of Young's inequality for integral kernels,
`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`: integrating it in the remaining
variable and applying Tonelli's theorem gives the `Lᵖ → L^q` bound for the integral operator.

The statement is in `ℝ≥0∞`, so it needs no integrability hypotheses.

For conjugate exponents `p'` and `p` and `(γ - 1) p' = q`, Hölder's inequality also bounds
`∫⁻ w ^ (γ - 1) ‖g‖ₑ` by `(∫⁻ w ^ q) ^ (1/p') ‖g‖_{Lᵖ}`. This is the step of Maz'ya's truncation
method that bounds the gradient of a power `w ^ γ` of a truncation through the `Lᵖ` norm of the
gradient of the original function.

The file also records the weighted Young inequality for a pairing,
`∫ w ⟪G, η⟫ ≤ (δ / 2) ∫ w ‖η‖² + (2 δ)⁻¹ ∫ w ‖G‖²` for a nonnegative weight `w` and `δ > 0`,
which absorbs a pairing into a coercive term in energy estimates. Absorbing it into a weighted
coercivity estimate `δ ∫ w ‖η‖² ≤ ∫ w ⟪G, η⟫` bounds `∫ w ‖η‖²` by `δ⁻² ∫ w ‖G‖²`.

On a finite measure space, a weight `0 ≤ θ ≤ K` and a function with `‖g‖ ∈ L^{2q}` satisfy

`∫ θ² ‖g‖² ≤ (K^(2q' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(2q))^(1/q)`

for Hölder conjugate exponents `q, q'`, and the same with every exponent `γ ≥ 1` in place of `2`,
so the weighted integral is small when the mean of `θ` is
small. This is how the mean oscillation of the coefficients enters regularity estimates for
divergence-form equations. Combined with a volume ratio `|t| = δ^N |s|`, it turns a decay estimate
for integrals over `t ⊆ s` with such a weighted error into the same estimate for averages.

For a product of `k` functions, the norm of its integral is at most the average of their `k`th
absolute moments. This form of the arithmetic-geometric mean inequality gives uniform bounds on
expected products without any independence assumption.

## Main declarations

* `TauCeti.lintegral_mul_le_of_inv_add_inv_eq`: the three-exponent Hölder inequality.
* `TauCeti.lintegral_rpow_mul_rpow_le_lintegral_mul`: reversed Hölder inequality in `ℝ≥0∞` for
  `0 < p < 1` and `p⁻¹ + q⁻¹ = 1`, with no measurability hypothesis on `f`.
* `TauCeti.lintegral_mul_le_rpow_mul_eLpNorm`: uniform `1 < p ≤ ∞` Hölder bound
  `∫⁻ k g ≤ (∫⁻ k ^ (1 - 1/p)⁻¹) ^ (1 - 1/p) * ‖g‖_p`.
* `TauCeti.lintegral_rpow_sub_one_mul_le`: Hölder's inequality
  `∫⁻ h ^ (P - 1) φ ≤ ‖h‖_P ^ (P - 1) ‖φ‖_P` for `P ≥ 1`.
* `TauCeti.integral_rpow_mul_rpow_le`: Hölder's inequality `∫ f ^ p g ^ q ≤ (∫ f) ^ p (∫ g) ^ q`
  for nonnegative integrable real functions and exponents with `p + q = 1`.
* `TauCeti.lintegral_rpow_le_rpow_mul_rpow`: log-convexity of moments,
  `∫⁻ f ^ ((1 - t) r + t s) ≤ (∫⁻ f ^ r) ^ (1 - t) (∫⁻ f ^ s) ^ t` for `r, s ≥ 0` and
  `0 ≤ t ≤ 1`.
* `TauCeti.lintegral_ofReal_exp_mul_add_mul_le`: log-convexity of exponential moments,
  `∫⁻ exp (a f + b g) ≤ (∫⁻ exp f) ^ a (∫⁻ exp g) ^ b` for `a, b ≥ 0` with `a + b = 1`.
* `TauCeti.lintegral_rpow_mul_rpow_rpow_le`: Hölder's inequality for a geometric mean in `Lʳ`,
  `‖Ψ ^ (1 / q) Φ ^ (1 - 1 / q)‖ᵣ ≤ ‖Ψ‖ᵣ ^ (1 / q) ‖Φ‖ᵣ ^ (1 - 1 / q)` for `1 ≤ q` and `0 < r`.
* `TauCeti.lintegral_ofReal_rpow_mul_eNorm_le`: Hölder's inequality for `w ^ (γ - 1) ‖g‖ₑ`.
* `TauCeti.lintegral_mul_sq_le_weighted`: Cauchy–Schwarz with reciprocal weights.
* `TauCeti.integral_mul_inner_le`: the weighted Young inequality for a pairing.
* `TauCeti.integral_norm_sq_le_two_mul_sq_mul_add`: `∫ ‖f‖² ≤ 2 c² (∫ ‖g‖² + ∫ ‖h‖²)` when
  `‖f‖ ≤ c (‖g‖ + ‖h‖)` almost everywhere.
* `TauCeti.integral_add_integral_le_of_ae_add_le`: `∫ f + ∫ h ≤ ∫ G` for nonnegative `f`, `h`
  with `f + h ≤ G` almost everywhere and `G` integrable, without integrability of `f` or `h`.
* `TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner` and
  `TauCeti.integral_mul_norm_sq_le_of_mul_le_integral_mul_inner_of_le`: weighted coercivity
  `δ ∫ w ‖η‖² ≤ ∫ w ⟪G, η⟫` bounds `∫ w ‖η‖²` by `δ⁻² ∫ w ‖G‖²`, also after changing to a
  comparable weight (`TauCeti.integral_mul_norm_sq_le_mul_of_le`).
* `TauCeti.integral_rpow_mul_norm_rpow_le_of_ae_le`: Hölder's inequality with a bounded weight,
  at every exponent `γ ≥ 1`; `TauCeti.integral_sq_mul_norm_sq_le_of_ae_le` is the case `γ = 2`,
  and `TauCeti.setAverage_rpow_mul_norm_rpow_le_of_ae_le` the form for averages.
* `TauCeti.setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq`: the averaged form of a decay
  estimate whose error is controlled by Hölder's inequality with a bounded weight.
* `MeasureTheory.norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow`:
  the absolute-moment bound for an integral of a finite product.
* `MeasureTheory.sq_lintegral_le`: lower-integral Cauchy–Schwarz inequality; if `f` and `g` are
  a.e. measurable and `h x ^ 2 ≤ f x * g x` almost everywhere with respect to `μ`, then
  `(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`.
* `MeasureTheory.sq_lintegral_le_of_ae_support_subset`: if `u` and `v` are a.e. measurable with
  respect to `μ.restrict N`, `f` vanishes almost everywhere outside `N`,
  `f x ^ 2 ≤ u x * v x` for almost every `x` with respect to `μ.restrict N`, and
  `∫⁻ x in N, u x ∂μ ≤ K`, then `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ`.
* `MeasureTheory.sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset`: the unweighted case; if
  `f` vanishes almost everywhere outside `N` and `μ N ≤ K`, then
  `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ`, with no measurability hypothesis on `f`.
* `MeasureTheory.MemLp.sq_integral_eq_measureReal_univ_mul_integral_sq_iff`: for a finite measure
  `μ` and a real function `f` in `L²(μ)`, equality `(∫ f) ^ 2 = μ(univ) ∫ f ^ 2` in the
  Cauchy–Schwarz inequality against the constant function `1` holds exactly when `f` is a.e. equal
  to its average.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  proof of Proposition 6.36.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, 1952, Theorem 197, for the log-convexity of moments.
* `MeasureTheory.sq_lintegral_le` is adapted from `New.sq_lintegral_le` in
  `grh/src/Lib/General/Measure/IdempotentKernel.lean`
  (https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/IdempotentKernel.lean)
  of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), weakened to an a.e. bound.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Weighted Cauchy–Schwarz for extended nonnegative functions. The weight must be positive
and finite only where the product is nonzero, almost everywhere. -/
theorem lintegral_mul_sq_le_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g w : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hw : AEMeasurable w μ) (hw' : ∀ᵐ x ∂μ, f x * g x ≠ 0 → w x ≠ 0 ∧ w x ≠ ∞) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤
      (∫⁻ x, f x ^ 2 * w x ∂μ) * (∫⁻ x, g x ^ 2 / w x ∂μ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (p := ((2 : ℕ) : ℝ)⁻¹) (q := ((2 : ℕ) : ℝ)⁻¹)
    ((hf.pow_const (2 : ℕ)).mul hw) ((hg.pow_const (2 : ℕ)).div hw)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (fun x ↦ (f x ^ 2 * w x) ^ ((2 : ℕ) : ℝ)⁻¹ * (g x ^ 2 / w x) ^ ((2 : ℕ) : ℝ)⁻¹)
      =ᵐ[μ] fun x ↦ f x * g x := by
    filter_upwards [hw'] with x hx
    by_cases hfg : f x * g x = 0
    · rcases mul_eq_zero.mp hfg with h | h <;> simp [h, div_eq_mul_inv]
    · obtain ⟨h₀, htop⟩ := hx hfg
      have hprod : f x ^ 2 * w x * (g x ^ 2 / w x) = (f x * g x) ^ 2 := by
        calc f x ^ 2 * w x * (g x ^ 2 / w x) = (f x ^ 2 * g x ^ 2) * (w x * (w x)⁻¹) := by
              simp only [div_eq_mul_inv]
              ac_rfl
          _ = (f x * g x) ^ 2 := by simp only [ENNReal.mul_inv_cancel h₀ htop, mul_one, mul_pow]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hprod]
      exact ENNReal.pow_rpow_inv_natCast two_ne_zero _
  simp only [Pi.mul_apply, Pi.div_apply] at h
  rw [lintegral_congr_ae heq] at h
  simpa only [mul_pow, ENNReal.rpow_inv_natCast_pow two_ne_zero] using pow_le_pow_left h 2

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- **Hölder's inequality for Young's exponents.** Let `1 ≤ p ≤ q` and let `r` be the exponent with
`1/p + 1/r = 1 + 1/q`. Then
`∫⁻ k g ≤ (∫⁻ k ^ r g ^ p) ^ (1/q) (∫⁻ k ^ r) ^ (1 - 1/p) (∫⁻ g ^ p) ^ (1/p - 1/q)`. -/
theorem lintegral_mul_le_of_inv_add_inv_eq {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    (hg : AEMeasurable g ν) {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    ∫⁻ y, k y * g y ∂ν ≤ (∫⁻ y, k y ^ r * g y ^ p ∂ν) ^ q⁻¹ * (∫⁻ y, k y ^ r ∂ν) ^ (1 - p⁻¹) *
      (∫⁻ y, g y ^ p ∂ν) ^ (p⁻¹ - q⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ha : 0 ≤ q⁻¹ := by positivity
  have hb : 0 ≤ 1 - p⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hp)
  have hc : 0 ≤ p⁻¹ - q⁻¹ := sub_nonneg.2 (inv_anti₀ hp0 hpq)
  have hr0 : 0 < r := inv_pos.1 (by linarith [inv_pos.2 hq0])
  have hr' : q⁻¹ + (1 - p⁻¹) = r⁻¹ := by linarith
  have hkr : r * (q⁻¹ + (1 - p⁻¹)) = 1 := by rw [hr', mul_inv_cancel₀ hr0.ne']
  have hgp : p * (q⁻¹ + (p⁻¹ - q⁻¹)) = 1 := by rw [add_sub_cancel, mul_inv_cancel₀ hp0.ne']
  -- Hölder's inequality with the three exponents `1/q`, `1 - 1/p` and `1/p - 1/q`, which add up
  -- to `1`, applied to the factorization
  -- `k g = (k ^ r g ^ p) ^ (1/q) (k ^ r) ^ (1 - 1/p) (g ^ p) ^ (1/p - 1/q)`.
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := ν) Finset.univ
    (f := ![fun y => k y ^ r * g y ^ p, fun y => k y ^ r, fun y => g y ^ p])
    (p := ![q⁻¹, 1 - p⁻¹, p⁻¹ - q⁻¹])
    (fun i _ => by
      fin_cases i
      · exact (hk.pow_const r).mul (hg.pow_const p)
      · exact hk.pow_const r
      · exact hg.pow_const p)
    (by simp [Fin.sum_univ_three]; ring)
    (fun i _ => by fin_cases i <;> [exact ha; exact hb; exact hc])
  simp only [Fin.prod_univ_three, Matrix.cons_val] at h
  refine le_trans (lintegral_mono fun y => le_of_eq ?_) h
  -- The pointwise factorization: expand the powers, split the exponents of `k y` and `g y`
  -- with `hkr` and `hgp`, and regroup.
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  calc k y * g y = k y ^ (r * (q⁻¹ + (1 - p⁻¹))) * g y ^ (p * (q⁻¹ + (p⁻¹ - q⁻¹))) := by
        rw [hkr, hgp, ENNReal.rpow_one, ENNReal.rpow_one]
    _ = _ := by
        rw [mul_add, mul_add,
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0.le ha) (mul_nonneg hr0.le hb),
          ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hp0.le ha) (mul_nonneg hp0.le hc)]
        ring

/-- **Reversed Hölder inequality in `ℝ≥0∞`.** For `0 < p < 1`, conjugate negative exponent `q`
satisfying `p⁻¹ + q⁻¹ = 1`, and an a.e. measurable `g : β → ℝ≥0∞`,
`(∫⁻ f ^ p) ^ p⁻¹ * (∫⁻ g ^ q) ^ q⁻¹ ≤ ∫⁻ f * g`, with no measurability hypothesis on `f` and no
finiteness or positivity hypotheses. -/
theorem lintegral_rpow_mul_rpow_le_lintegral_mul {f g : β → ℝ≥0∞} (hg : AEMeasurable g ν)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hpq : p⁻¹ + q⁻¹ = 1) :
    (∫⁻ a, f a ^ p ∂ν) ^ p⁻¹ * (∫⁻ a, g a ^ q ∂ν) ^ q⁻¹ ≤ ∫⁻ a, f a * g a ∂ν := by
  obtain ⟨f', hf'm, hf'le, hf'eq⟩ := exists_measurable_le_lintegral_rpow_eq (μ := ν) f hp0.le
  rw [hf'eq]
  refine le_trans ?_ (lintegral_mono fun a ↦ mul_le_mul_left (hf'le a) (g a))
  have hf : AEMeasurable f' ν := hf'm.aemeasurable
  have hqinv : q⁻¹ < 0 := by linarith [one_lt_inv_iff₀.2 ⟨hp0, hp1⟩]
  have hq : q < 0 := inv_lt_zero.1 hqinv
  by_cases hgtop : ∫⁻ a, g a ^ q ∂ν = ⊤
  · simp [hgtop, ENNReal.top_rpow_of_neg hqinv]
  by_cases hf0 : ∫⁻ a, f' a ^ p ∂ν = 0
  · simp [hf0, ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)]
  by_cases hfgtop : ∫⁻ a, f' a * g a ∂ν = ⊤
  · exact hfgtop ▸ le_top
  have hfgfin : ∀ᵐ a ∂ν, f' a * g a < ⊤ := ae_lt_top' (hf.mul hg) hfgtop
  have hg0 : ∫⁻ a, g a ^ q ∂ν ≠ 0 := fun h0 ↦ hf0 <| (lintegral_eq_zero_iff' (hf.pow_const p)).2 <|
    ((lintegral_eq_zero_iff' (hg.pow_const q)).1 h0 |>.and hfgfin).mono fun a ⟨hga, hfin⟩ ↦ by
      have ht : g a = ⊤ := by simpa [ENNReal.rpow_eq_zero_iff, hq.not_gt, hq] using hga
      have hfa : f' a = 0 := by by_contra hne; exact hfin.ne (by rw [ht, ENNReal.mul_top hne])
      simp [hfa, ENNReal.zero_rpow_of_pos hp0]
  have hae : (fun a ↦ f' a ^ p) =ᵐ[ν] fun a ↦ (f' a * g a) ^ p * (g a ^ q) ^ (1 - p) := by
    filter_upwards [ae_lt_top' (hg.pow_const q) hgtop, hfgfin] with a hga hfin
    rcases eq_or_ne (f' a) 0 with hfa | hfa
    · simp [hfa, ENNReal.zero_rpow_of_pos hp0]
    · exact ENNReal.rpow_eq_mul_rpow_mul_rpow_of_inv_add_inv hp0.ne' hp1.ne hpq (f' a)
        (fun h0 ↦ by simp [h0, ENNReal.zero_rpow_of_neg hq] at hga)
        (fun ht ↦ hfin.ne (by rw [ht, ENNReal.mul_top hfa]))
  have hpow := ENNReal.rpow_le_rpow ((lintegral_congr_ae hae).trans_le <| by
    simpa only [Pi.mul_apply] using ENNReal.lintegral_mul_norm_pow_le
      (hf.mul hg) (hg.pow_const q) hp0.le (sub_nonneg.2 hp1.le) (add_sub_cancel p 1))
    (inv_nonneg.2 hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one] at hpow
  refine (mul_le_mul_left hpow _).trans_eq ?_
  rw [mul_assoc, ← ENNReal.rpow_add _ _ hg0 hgtop,
    show (1 - p) * p⁻¹ + q⁻¹ = 0 by field_simp [hp0.ne'] at hpq ⊢; linarith,
    ENNReal.rpow_zero, mul_one]

/-- **Hölder's inequality against an `eLpNorm` factor.** For `1 < p ≤ ∞` (with `1/∞` read as `0`),
`∫⁻ y, k y * g y ∂ν ≤ (∫⁻ y, k y ^ (1 - 1/p)⁻¹ ∂ν) ^ (1 - 1/p) * ‖g‖_p`. -/
theorem lintegral_mul_le_rpow_mul_eLpNorm {k g : β → ℝ≥0∞} (hk : AEMeasurable k ν)
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∫⁻ y, k y * g y ∂ν ≤
      (∫⁻ y, k y ^ (1 - p.toReal⁻¹)⁻¹ ∂ν) ^ (1 - p.toReal⁻¹) * eLpNorm g p ν := by
  have : ENNReal.HolderTriple (1 - p⁻¹)⁻¹ p 1 :=
    (ENNReal.HolderConjugate.inv_one_sub_inv' hp.le).symm
  have hp_inv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.2 hp
  have hsub_pos : 0 < 1 - p⁻¹ := tsub_pos_of_lt hp_inv_lt
  have hq0 : (1 - p⁻¹)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hq_top : (1 - p⁻¹)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hsub_pos.ne'
  have htoReal : ((1 - p⁻¹)⁻¹).toReal = (1 - p.toReal⁻¹)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hp_inv_lt.le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv]
  calc ∫⁻ y, k y * g y ∂ν
      ≤ eLpNorm (k * g) 1 ν := by
        simpa only [Pi.mul_apply, eNorm_eq_self] using
          lintegral_eNorm_le_eLpNorm_one (f := k * g) (μ := ν)
    _ ≤ eLpNorm k (1 - p⁻¹)⁻¹ ν * eLpNorm g p ν :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos one_pos
    _ = (∫⁻ y, k y ^ (1 - p.toReal⁻¹)⁻¹ ∂ν) ^ (1 - p.toReal⁻¹) * eLpNorm g p ν := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hk.aestronglyMeasurable, htoReal,
          one_div, inv_inv]
        simp only [eNorm_eq_self]

/-- **Hölder's inequality for a power of an `L^P` function.** For `P ≥ 1`,
`∫⁻ h ^ (P - 1) φ ≤ ‖h‖_P ^ (P - 1) ‖φ‖_P`; for `P > 1` this is
`ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow` in `eLpNorm` form. -/
theorem lintegral_rpow_sub_one_mul_le {h φ : β → ℝ≥0∞} (hh : AEMeasurable h ν)
    (hφ : AEMeasurable φ ν) {P : ℝ} (hP : 1 ≤ P) :
    ∫⁻ y, h y ^ (P - 1) * φ y ∂ν ≤
      eLpNorm h (ENNReal.ofReal P) ν ^ (P - 1) * eLpNorm φ (ENNReal.ofReal P) ν := by
  have hP0 : 0 < P := by linarith
  have hp0 : ENNReal.ofReal P ≠ 0 := (ENNReal.ofReal_pos.2 hP0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hφ.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal hP0.le, eNorm_eq_self]
  rcases hP.eq_or_lt with rfl | hP1
  · simp
  have hconj : P.HolderConjugate (P / (P - 1)) := Real.HolderConjugate.conjExponent hP1
  simp_rw [mul_comm (h _ ^ (P - 1))]
  refine (ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hconj hφ hh).trans_eq ?_
  rw [mul_comm, ← ENNReal.rpow_mul]
  congr 2
  field_simp

/-- **Hölder's inequality with weights summing to one.** For nonnegative integrable real functions
`f` and `g` and exponents `p, q ≥ 0` with `p + q = 1`,
`∫ f ^ p g ^ q ≤ (∫ f) ^ p (∫ g) ^ q`. This is the real form of
`ENNReal.lintegral_mul_norm_pow_le`. -/
theorem integral_rpow_mul_rpow_le {f g : β → ℝ} (hf0 : 0 ≤ᵐ[ν] f) (hg0 : 0 ≤ᵐ[ν] g)
    (hf : Integrable f ν) (hg : Integrable g ν) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    ∫ x, f x ^ p * g x ^ q ∂ν ≤ (∫ x, f x ∂ν) ^ p * (∫ x, g x ∂ν) ^ q := by
  have hfi := integral_nonneg_of_ae hf0
  have hgi := integral_nonneg_of_ae hg0
  have hrhs := mul_nonneg (Real.rpow_nonneg hfi p) (Real.rpow_nonneg hgi q)
  by_cases hi : Integrable (fun x ↦ f x ^ p * g x ^ q) ν
  swap
  · rwa [integral_undef hi]
  have hpos : 0 ≤ᵐ[ν] fun x ↦ f x ^ p * g x ^ q := by
    filter_upwards [hf0, hg0] with x hfx hgx
    exact mul_nonneg (Real.rpow_nonneg hfx p) (Real.rpow_nonneg hgx q)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs, ofReal_integral_eq_lintegral_ofReal hi hpos,
    ENNReal.ofReal_mul (Real.rpow_nonneg hfi p), ← ENNReal.ofReal_rpow_of_nonneg hfi hp,
    ← ENNReal.ofReal_rpow_of_nonneg hgi hq, ofReal_integral_eq_lintegral_ofReal hf hf0,
    ofReal_integral_eq_lintegral_ofReal hg hg0]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (ENNReal.lintegral_mul_norm_pow_le
    hf.aemeasurable.ennreal_ofReal hg.aemeasurable.ennreal_ofReal hp hq hpq)
  filter_upwards [hf0, hg0] with x hfx hgx
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hfx p), ENNReal.ofReal_rpow_of_nonneg hfx hp,
    ENNReal.ofReal_rpow_of_nonneg hgx hq]

/-- **Log-convexity of moments.** For an a.e.-measurable `f : β → ℝ≥0∞`, nonnegative exponents
`r` and `s`, and `0 ≤ t ≤ 1`,
`∫⁻ f ^ ((1 - t) r + t s) ≤ (∫⁻ f ^ r) ^ (1 - t) (∫⁻ f ^ s) ^ t`.
No finiteness hypothesis is needed in `ℝ≥0∞`. -/
theorem lintegral_rpow_le_rpow_mul_rpow {f : β → ℝ≥0∞} (hf : AEMeasurable f ν) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∫⁻ x, f x ^ ((1 - t) * r + t * s) ∂ν ≤
      (∫⁻ x, f x ^ r ∂ν) ^ (1 - t) * (∫⁻ x, f x ^ s ∂ν) ^ t := by
  have ht₁' : 0 ≤ 1 - t := sub_nonneg.2 ht₁
  calc ∫⁻ x, f x ^ ((1 - t) * r + t * s) ∂ν = ∫⁻ x, (f x ^ r) ^ (1 - t) * (f x ^ s) ^ t ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _
          (mul_nonneg hr ht₁') (mul_nonneg hs ht₀), mul_comm r, mul_comm s]
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const r) (hf.pow_const s) ht₁' ht₀
          (sub_add_cancel 1 t)

/-- **Log-convexity of exponential moments.** For a.e.-measurable real functions `f` and `g` and
weights `a, b ≥ 0` with `a + b = 1`,
`∫⁻ exp (a f + b g) ≤ (∫⁻ exp f) ^ a (∫⁻ exp g) ^ b`. This is Hölder's inequality for `exp f` and
`exp g`; no finiteness hypothesis is needed in `ℝ≥0∞`. -/
theorem lintegral_ofReal_exp_mul_add_mul_le {f g : β → ℝ} (hf : AEMeasurable f ν)
    (hg : AEMeasurable g ν) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * f x + b * g x)) ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν) ^ a *
        (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂ν) ^ b := by
  refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_) (ENNReal.lintegral_mul_norm_pow_le
    hf.exp.ennreal_ofReal hg.exp.ennreal_ofReal ha hb hab)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, mul_comm a, mul_comm b]

/-- **Hölder's inequality for a geometric mean in `Lʳ`.** For `1 ≤ q` and `0 < r`, the geometric
mean `Ψ ^ (1 / q) Φ ^ (1 - 1 / q)` of two a.e. measurable functions satisfies
`‖Ψ ^ (1 / q) Φ ^ (1 - 1 / q)‖ᵣ ≤ ‖Ψ‖ᵣ ^ (1 / q) ‖Φ‖ᵣ ^ (1 - 1 / q)`, written with integrals.
This is `ENNReal.lintegral_mul_norm_pow_le` for `Ψ ^ r` and `Φ ^ r` with the weights `1 / q` and
`1 - 1 / q`. -/
theorem lintegral_rpow_mul_rpow_rpow_le {Ψ Φ : β → ℝ≥0∞} (hΨ : AEMeasurable Ψ ν)
    (hΦ : AEMeasurable Φ ν) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) :
    (∫⁻ x, (Ψ x ^ q⁻¹ * Φ x ^ ((q - 1) / q)) ^ r ∂ν) ^ r⁻¹ ≤
      (∫⁻ x, Ψ x ^ r ∂ν) ^ (q * r)⁻¹ * (∫⁻ x, Φ x ^ r ∂ν) ^ ((q - 1) / (q * r)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  calc _ ≤ ((∫⁻ x, Ψ x ^ r ∂ν) ^ q⁻¹ * (∫⁻ x, Φ x ^ r ∂ν) ^ ((q - 1) / q)) ^ r⁻¹ := by
        gcongr
        refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_)
          (ENNReal.lintegral_mul_norm_pow_le (hΨ.pow_const r) (hΦ.pow_const r)
            (inv_nonneg.2 hq0.le) (div_nonneg (by linarith) hq0.le) (by field_simp; ring))
        simp only [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul, mul_comm r]
    _ = _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ← ENNReal.rpow_mul]
        congr 2 <;> field_simp

/-- **Hölder's inequality for a power times a norm.** If `p'` and `p` are conjugate exponents and
`(γ - 1) p' = q`, then `∫⁻ w ^ (γ - 1) ‖g‖ₑ ≤ (∫⁻ w ^ q) ^ (1/p') ‖g‖_{Lᵖ}`. -/
theorem lintegral_ofReal_rpow_mul_eNorm_le {F : Type*} [NormedAddCommGroup F] {w : β → ℝ}
    {g : β → F} (hw : AEMeasurable w ν) (hg : AEStronglyMeasurable g ν) {p : ℝ≥0∞} {γ p' q : ℝ}
    (hconj : p'.HolderConjugate p.toReal) (hγp' : (γ - 1) * p' = q) :
    ∫⁻ x, ENNReal.ofReal (w x) ^ (γ - 1) * ‖g x‖ₑ ∂ν ≤
      (∫⁻ x, ENNReal.ofReal (w x) ^ q ∂ν) ^ p'⁻¹ * eLpNorm g p ν := by
  have hp : 0 < p.toReal := zero_lt_one.trans hconj.symm.lt
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
    (f := fun x => ENNReal.ofReal (w x) ^ (γ - 1)) (g := fun x => ‖g x‖ₑ)
    ((ENNReal.measurable_ofReal.comp_aemeasurable hw).pow_const _) hg.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.toReal_pos_iff.1 hp).1.ne'
    (ENNReal.toReal_pos_iff.1 hp).2.ne hg]
  refine h.trans_eq ?_
  simp_rw [← ENNReal.rpow_mul, hγp', one_div]

/-- **Weighted Young inequality for a pairing.** For a nonnegative weight `w` and `δ > 0`,

`∫ w ⟪G, η⟫ ≤ (δ / 2) ∫ w ‖η‖² + (2 δ)⁻¹ ∫ w ‖G‖²`,

provided the two integrals on the right exist. -/
theorem integral_mul_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {w : β → ℝ} {G η : β → F} (hw : ∀ z, 0 ≤ w z)
    (hη : Integrable (fun z ↦ w z * ‖η z‖ ^ 2) ν) (hG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, w z * ⟪G z, η z⟫_ℝ ∂ν ≤
      δ / 2 * (∫ z, w z * ‖η z‖ ^ 2 ∂ν) + 1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  have i₁ := hη.const_mul (δ / 2)
  have i₂ := hG.const_mul (1 / (2 * δ))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  by_cases hi : Integrable (fun z ↦ w z * ⟪G z, η z⟫_ℝ) ν
  · refine integral_mono hi (i₁.add i₂) fun z ↦ ?_
    have h := real_inner_le_norm (G z) (η z)
    have hq : ‖G z‖ * ‖η z‖ ≤ δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 := by
      have e : δ / 2 * ‖η z‖ ^ 2 + 1 / (2 * δ) * ‖G z‖ ^ 2 =
          (δ ^ 2 * ‖η z‖ ^ 2 + ‖G z‖ ^ 2) / (2 * δ) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ * ‖η z‖ - ‖G z‖)]
    have := mul_le_mul_of_nonneg_left (h.trans hq) (hw z)
    linarith
  · rw [integral_undef hi]
    exact integral_nonneg fun z ↦ by
      have := hw z
      positivity

/-- **Comparing weighted `L²` integrals.** A pointwise comparison `w ≤ E W` of the nonnegative
weight `w` with `W` integrates against `‖g‖²`: `∫ w ‖g‖² ≤ E ∫ W ‖g‖²`, provided the integral on
the right exists. -/
theorem integral_mul_norm_sq_le_mul_of_le {F : Type*} [NormedAddCommGroup F] {w W : β → ℝ}
    {g : β → F} {E : ℝ} (hw : ∀ z, 0 ≤ w z) (hwW : ∀ z, w z ≤ E * W z)
    (hW : Integrable (fun z ↦ W z * ‖g z‖ ^ 2) ν) :
    ∫ z, w z * ‖g z‖ ^ 2 ∂ν ≤ E * ∫ z, W z * ‖g z‖ ^ 2 ∂ν := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ mul_nonneg (hw z) (sq_nonneg _))
    (hW.const_mul E) (ae_of_all _ fun z ↦ ?_)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hwW z) (sq_nonneg ‖g z‖)

/-- **Coercivity bounds a weighted norm.** For a nonnegative weight `w` and `δ > 0`, the weighted
coercivity `δ ∫ w ‖η‖² ≤ ∫ w ⟪G, η⟫` gives `∫ w ‖η‖² ≤ δ⁻² ∫ w ‖G‖²`, provided the integrals of
`w ‖η‖²` and `w ‖G‖²` exist. -/
theorem integral_mul_norm_sq_le_of_mul_le_integral_mul_inner {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w : β → ℝ} {G η : β → F} (hw : ∀ z, 0 ≤ w z)
    (hη : Integrable (fun z ↦ w z * ‖η z‖ ^ 2) ν) (hG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    {δ : ℝ} (hδ : 0 < δ) (h : δ * (∫ z, w z * ‖η z‖ ^ 2 ∂ν) ≤ ∫ z, w z * ⟪G z, η z⟫_ℝ ∂ν) :
    ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ 1 / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  have hP := integral_mul_inner_le hw hη hG hδ
  -- `δ I ≤ δ I / 2 + J / (2 δ)`, so `δ² I ≤ J`.
  have h₁ : δ / 2 * ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ 1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
    linarith [h.trans hP]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  calc (∫ z, w z * ‖η z‖ ^ 2 ∂ν) * δ ^ 2 = 2 * δ * (δ / 2 * ∫ z, w z * ‖η z‖ ^ 2 ∂ν) := by ring
    _ ≤ 2 * δ * (1 / (2 * δ) * ∫ z, w z * ‖G z‖ ^ 2 ∂ν) := by gcongr
    _ = ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by field_simp

/-- **Coercivity with a comparable weight.** If the nonnegative weights satisfy `w ≤ E W` and
`W ≤ E w`, then the weighted coercivity `δ ∫ W ‖η‖² ≤ ∫ W ⟪G, η⟫` with `δ > 0` gives
`∫ w ‖η‖² ≤ E² / δ² ∫ w ‖G‖²`. This transfers an estimate proved with a convenient weight `W`,
such as a smoothing of `w`, to the weight `w`. -/
theorem integral_mul_norm_sq_le_of_mul_le_integral_mul_inner_of_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w W : β → ℝ} {G η : β → F} {δ E : ℝ}
    (hδ : 0 < δ) (hE : 0 ≤ E) (hw : ∀ z, 0 ≤ w z) (hW : ∀ z, 0 ≤ W z)
    (hwW : ∀ z, w z ≤ E * W z) (hWw : ∀ z, W z ≤ E * w z)
    (hWη : Integrable (fun z ↦ W z * ‖η z‖ ^ 2) ν) (hWG : Integrable (fun z ↦ W z * ‖G z‖ ^ 2) ν)
    (hwG : Integrable (fun z ↦ w z * ‖G z‖ ^ 2) ν)
    (h : δ * (∫ z, W z * ‖η z‖ ^ 2 ∂ν) ≤ ∫ z, W z * ⟪G z, η z⟫_ℝ ∂ν) :
    ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ E * E / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by
  calc ∫ z, w z * ‖η z‖ ^ 2 ∂ν ≤ E * ∫ z, W z * ‖η z‖ ^ 2 ∂ν :=
        integral_mul_norm_sq_le_mul_of_le hw hwW hWη
    _ ≤ E * (1 / δ ^ 2 * (E * ∫ z, w z * ‖G z‖ ^ 2 ∂ν)) := by
      gcongr
      exact (integral_mul_norm_sq_le_of_mul_le_integral_mul_inner hW hWη hWG hδ h).trans
        (by gcongr; exact integral_mul_norm_sq_le_mul_of_le hW hWw hwG)
    _ = E * E / δ ^ 2 * ∫ z, w z * ‖G z‖ ^ 2 ∂ν := by ring

/-- **Hölder's inequality with a bounded weight, at exponent `γ`.** On a finite measure space, let
`θ` be a measurable weight with `0 ≤ θ ≤ K` almost everywhere, let `γ ≥ 1`, and let
`‖g‖ ∈ L^{γq}` for a pair of Hölder conjugate exponents `q, q'`. Then
`∫ θ^γ ‖g‖^γ ≤ (K^(γq' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(γq))^(1/q)`. -/
theorem integral_rpow_mul_norm_rpow_le_of_ae_le {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure ν] {θ : β → ℝ} {g : β → E} {K γ q q' : ℝ} (hγ : 1 ≤ γ)
    (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ ν)
    (hθ : ∀ᵐ x ∂ν, 0 ≤ θ x ∧ θ x ≤ K) (hg : MemLp g (ENNReal.ofReal (γ * q)) ν) :
    ∫ x, θ x ^ γ * ‖g x‖ ^ γ ∂ν ≤
      (K ^ (γ * q' - 1) * ∫ x, θ x ∂ν) ^ q'⁻¹ * (∫ x, ‖g x‖ ^ (γ * q) ∂ν) ^ q⁻¹ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hθi : Integrable θ ν := Integrable.of_bound hθm K (hθ.mono fun x hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  -- Hölder's inequality with exponents `q'` and `q`.
  have hgγ : MemLp (fun x => ‖g x‖ ^ γ) (ENNReal.ofReal q) ν := by
    have h := hg.norm_rpow_div (q := ENNReal.ofReal γ) (Or.inr (by simpa using hγ0))
      ENNReal.ofReal_ne_top
    rwa [← ENNReal.ofReal_div_of_pos hγ0, ENNReal.toReal_ofReal hγ0.le,
      show γ * q / γ = q by field_simp] at h
  have hθγ : MemLp (fun x => θ x ^ γ) (ENNReal.ofReal q') ν :=
    MemLp.of_bound (hθm.aemeasurable.pow_const γ).aestronglyMeasurable (K ^ γ)
      (hθ.mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _)]
        exact Real.rpow_le_rpow hx.1 hx.2 hγ0.le)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hq.symm
    (hθ.mono fun x hx => Real.rpow_nonneg hx.1 γ)
    (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg (g x)) γ) hθγ hgγ
  -- Since `0 ≤ θ ≤ K`, `(θ^γ)^q' = θ^(γq' - 1) θ ≤ K^(γq' - 1) θ`.
  have hθq : ∫ x, (θ x ^ γ) ^ q' ∂ν ≤ K ^ (γ * q' - 1) * ∫ x, θ x ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (hθ.mono fun x hx => Real.rpow_nonneg
      (Real.rpow_nonneg hx.1 γ) q') (hθi.const_mul _) (hθ.mono fun x hx => ?_)
    have h1 : 0 < γ * q' - 1 := by nlinarith [hq.symm.lt]
    calc (θ x ^ γ) ^ q' = θ x ^ (γ * q' - 1) * θ x := by
          rw [← Real.rpow_mul hx.1, ← Real.rpow_add_one' hx.1 (by linarith), sub_add_cancel]
      _ ≤ K ^ (γ * q' - 1) * θ x :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.1 hx.2 h1.le) hx.1
  have hgq : ∫ x, (‖g x‖ ^ γ) ^ q ∂ν = ∫ x, ‖g x‖ ^ (γ * q) ∂ν :=
    integral_congr_ae (ae_of_all _ fun x => (Real.rpow_mul (norm_nonneg _) γ q).symm)
  refine hHolder.trans ?_
  rw [hgq, one_div, one_div]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (integral_nonneg_of_ae
    (hθ.mono fun x hx => Real.rpow_nonneg (Real.rpow_nonneg hx.1 γ) q')) hθq hq.symm.inv_nonneg)
    (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)

/-- **Hölder's inequality with a bounded weight, for averages.** Let `θ` be a measurable weight
with `0 ≤ θ ≤ K` almost everywhere on a set `s`, let `γ ≥ 1`, and let `‖g‖ ∈ L^{γq}(s)` for a
pair of Hölder conjugate exponents `q, q'`. Then
`⨍_s θ^γ ‖g‖^γ ≤ (K^(γq' - 1) ⨍_s θ)^(1/q') (⨍_s ‖g‖^(γq))^(1/q)`: the normalization
`|s|⁻¹ = |s|^(-1/q') |s|^(-1/q)` splits between the two factors. -/
theorem setAverage_rpow_mul_norm_rpow_le_of_ae_le {E : Type*} [NormedAddCommGroup E] {s : Set β}
    {θ : β → ℝ} {g : β → E} {K γ q q' : ℝ} (hγ : 1 ≤ γ)
    (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ (ν.restrict s))
    (hθ : ∀ᵐ x ∂ν.restrict s, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (γ * q)) (ν.restrict s)) :
    ⨍ x in s, θ x ^ γ * ‖g x‖ ^ γ ∂ν ≤
      (K ^ (γ * q' - 1) * ⨍ x in s, θ x ∂ν) ^ q'⁻¹ * (⨍ x in s, ‖g x‖ ^ (γ * q) ∂ν) ^ q⁻¹ := by
  -- On a set of infinite measure every average vanishes.
  rcases eq_or_ne (ν s) ∞ with hs | hs
  · simp only [setAverage_eq, measureReal_def, hs, ENNReal.toReal_top, inv_zero, zero_smul]
    rw [mul_zero, Real.zero_rpow (inv_ne_zero hq.symm.pos.ne'), zero_mul]
  have : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.2 hs
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_left_comm (K ^ (γ * q' - 1)), Real.mul_rpow_mul_mul_rpow_of_add_eq_one
      (inv_nonneg.2 measureReal_nonneg) hq.symm.inv_add_inv_eq_one]
  exact mul_le_mul_of_nonneg_left (integral_rpow_mul_norm_rpow_le_of_ae_le hγ hq hθm hθ hg)
    (inv_nonneg.2 measureReal_nonneg)

/-- **Hölder's inequality with a bounded weight.** On a finite measure space, let `θ` be a
measurable weight with `0 ≤ θ ≤ K` almost everywhere, and let `‖g‖ ∈ L^{2q}` for a pair of Hölder
conjugate exponents `q, q'`. Then
`∫ θ² ‖g‖² ≤ (K^(2q' - 1) ∫ θ)^(1/q') (∫ ‖g‖^(2q))^(1/q)`. This is the case `γ = 2` of
`TauCeti.integral_rpow_mul_norm_rpow_le_of_ae_le`. -/
theorem integral_sq_mul_norm_sq_le_of_ae_le {E : Type*} [NormedAddCommGroup E]
    [IsFiniteMeasure ν] {θ : β → ℝ} {g : β → E} {K q q' : ℝ} (hq : q.HolderConjugate q')
    (hθm : AEStronglyMeasurable θ ν) (hθ : ∀ᵐ x ∂ν, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) ν) :
    ∫ x, θ x ^ 2 * ‖g x‖ ^ 2 ∂ν ≤
      (K ^ (2 * q' - 1) * ∫ x, θ x ∂ν) ^ q'⁻¹ * (∫ x, ‖g x‖ ^ (2 * q) ∂ν) ^ q⁻¹ := by
  simpa only [Real.rpow_two] using
    integral_rpow_mul_norm_rpow_le_of_ae_le one_le_two hq hθm hθ hg

/-- **Averaged form of a decay estimate with a Hölder-controlled error.** Let `|t| = δ^N |s|` with
`δ > 0` and `0 < |s| < ∞`, let `θ` be measurable on `s` with `0 ≤ θ ≤ K` there, and let
`‖g‖ ∈ L^{2q}(s)` for a pair of Hölder conjugate exponents `q, q'`. If

`∫_t f ≤ C₁ δ^(N + 2) ∫_s F + C₂ (M ∫_s θ² ‖g‖² + ∫_s G)`

with `C₂, M ≥ 0`, then

`⨍_t f ≤ C₁ δ² ⨍_s F + C₂ δ^(-N) (M (K^(2q' - 1) ⨍_s θ)^(1/q') (⨍_s ‖g‖^(2q))^(1/q) + ⨍_s G)`.

This passes a Campanato-type decay estimate with a coefficient error to averages, which are
invariant under dilations. -/
theorem setAverage_le_of_setIntegral_le_add_sq_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s t : Set β} {f F G θ : β → ℝ} {g : β → E} {C₁ C₂ K M δ q q' : ℝ} {N : ℕ}
    (hs : 0 < ν.real s) (hδ : 0 < δ) (ht : ν.real t = δ ^ N * ν.real s) (hC₂ : 0 ≤ C₂)
    (hM : 0 ≤ M) (hq : q.HolderConjugate q') (hθm : AEStronglyMeasurable θ (ν.restrict s))
    (hθ : ∀ᵐ x ∂ν.restrict s, 0 ≤ θ x ∧ θ x ≤ K)
    (hg : MemLp g (ENNReal.ofReal (2 * q)) (ν.restrict s))
    (h : ∫ x in t, f x ∂ν ≤ C₁ * δ ^ (N + 2) * ∫ x in s, F x ∂ν +
      C₂ * (M * ∫ x in s, θ x ^ 2 * ‖g x‖ ^ 2 ∂ν + ∫ x in s, G x ∂ν)) :
    ⨍ x in t, f x ∂ν ≤ C₁ * δ ^ 2 * ⨍ x in s, F x ∂ν +
      C₂ * δ⁻¹ ^ N * (M * ((K ^ (2 * q' - 1) * ⨍ x in s, θ x ∂ν) ^ q'⁻¹ *
        (⨍ x in s, ‖g x‖ ^ (2 * q) ∂ν) ^ q⁻¹) + ⨍ x in s, G x ∂ν) := by
  have : IsFiniteMeasure (ν.restrict s) :=
    isFiniteMeasure_restrict.2 fun h => by simp [Measure.real, h] at hs
  have hΘ := integral_sq_mul_norm_sq_le_of_ae_le hq hθm hθ hg
  simp only [setAverage_eq, smul_eq_mul, ht]
  set V := ν.real s
  set Iθ := ∫ x in s, θ x ∂ν
  set Ig := ∫ x in s, ‖g x‖ ^ (2 * q) ∂ν
  have hsplit : (K ^ (2 * q' - 1) * (V⁻¹ * Iθ)) ^ q'⁻¹ * (V⁻¹ * Ig) ^ q⁻¹ =
      V⁻¹ * ((K ^ (2 * q' - 1) * Iθ) ^ q'⁻¹ * Ig ^ q⁻¹) := by
    rw [mul_left_comm (K ^ (2 * q' - 1)) V⁻¹ Iθ]
    exact Real.mul_rpow_mul_mul_rpow_of_add_eq_one (inv_nonneg.2 hs.le)
      hq.symm.inv_add_inv_eq_one
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hΘ hM) le_rfl) hC₂))) (by positivity)).trans_eq ?_
  have hV0 : V ≠ 0 := hs.ne'
  rw [inv_pow]
  field_simp
  ring

/-- **Squared integral bound from a pointwise bound by a sum.** If `‖f‖ ≤ c (‖g‖ + ‖h‖)` almost
everywhere, with `‖g‖²` and `‖h‖²` integrable, then `∫ ‖f‖² ≤ 2 c² (∫ ‖g‖² + ∫ ‖h‖²)`. The
functions are sections of families of seminormed groups, such as the fibres of a vector bundle. -/
theorem integral_norm_sq_le_two_mul_sq_mul_add {c : ℝ} {E₁ E₂ E₃ : β → Type*}
    [∀ x, SeminormedAddCommGroup (E₁ x)] [∀ x, SeminormedAddCommGroup (E₂ x)]
    [∀ x, SeminormedAddCommGroup (E₃ x)] {f : (x : β) → E₁ x} {g : (x : β) → E₂ x}
    {h : (x : β) → E₃ x} (hg : Integrable (fun x ↦ ‖g x‖ ^ 2) ν)
    (hh : Integrable (fun x ↦ ‖h x‖ ^ 2) ν) (hf : ∀ᵐ x ∂ν, ‖f x‖ ≤ c * (‖g x‖ + ‖h x‖)) :
    ∫ x, ‖f x‖ ^ 2 ∂ν ≤ 2 * c ^ 2 * (∫ x, ‖g x‖ ^ 2 ∂ν + ∫ x, ‖h x‖ ^ 2 ∂ν) := by
  rw [← integral_add hg hh, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) ((hg.add hh).const_mul _) ?_
  filter_upwards [hf] with x hx
  have hsq : ‖f x‖ ^ 2 ≤ (c * (‖g x‖ + ‖h x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  nlinarith [sq_nonneg (‖g x‖ - ‖h x‖)]

/-- **Integrable majorant of a sum of nonnegative functions.** If `0 ≤ f`, `0 ≤ h` and
`f + h ≤ G` almost everywhere with `G` integrable, then `∫ f + ∫ h ≤ ∫ G`. No integrability of `f`
or `h` is needed, since a non-integrable one has integral zero. -/
theorem integral_add_integral_le_of_ae_add_le {f h G : β → ℝ} (hf : 0 ≤ᵐ[ν] f)
    (hh : 0 ≤ᵐ[ν] h) (hG : Integrable G ν) (hle : ∀ᵐ x ∂ν, f x + h x ≤ G x) :
    ∫ x, f x ∂ν + ∫ x, h x ∂ν ≤ ∫ x, G x ∂ν := by
  by_cases hfi : Integrable f ν
  · by_cases hhi : Integrable h ν
    · rw [← integral_add hfi hhi]
      exact integral_mono_ae (hfi.add hhi) hG hle
    · rw [integral_undef hhi, add_zero]
      refine integral_mono_of_nonneg hf hG ?_
      filter_upwards [hh, hle] with x h₁ h₂
      simp only [Pi.zero_apply] at h₁
      linarith
  · rw [integral_undef hfi, zero_add]
    refine integral_mono_of_nonneg hh hG ?_
    filter_upwards [hf, hle] with x h₁ h₂
    simp only [Pi.zero_apply] at h₁
    linarith

end TauCeti

namespace MeasureTheory

open scoped ENNReal

/-- For a nonempty finite set `s` of cardinality `k`, the norm of the integral of the product
over `s` is bounded by the average of the `k`th absolute moments. No independence or finiteness
of the underlying measure is needed. -/
theorem norm_integral_prod_le_inv_card_mul_sum_integral_norm_pow {Ω ι 𝕜 : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [NormedCommRing 𝕜] [NormedSpace ℝ 𝕜]
    (f : ι → Ω → 𝕜) {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Integrable (fun x ↦ ‖f i x‖ ^ s.card) μ) :
    ‖∫ x, ∏ i ∈ s, f i x ∂μ‖ ≤
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, ∫ x, ‖f i x‖ ^ s.card ∂μ := by
  classical
  have hk : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hpoint (x : Ω) : ‖∏ i ∈ s, f i x‖ ≤
      ∑ i ∈ s, (s.card : ℝ)⁻¹ * ‖f i x‖ ^ s.card := by
    refine (Finset.norm_prod_le' s hs (fun i ↦ f i x)).trans ?_
    have h := Real.geom_mean_le_arith_mean_weighted s
      (fun _ : ι ↦ (s.card : ℝ)⁻¹)
      (fun i ↦ ‖f i x‖ ^ s.card)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [hk]) (fun _ _ ↦ by positivity)
    convert h using 1
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hk,
      Real.rpow_one]
  have hbound := norm_integral_le_of_norm_le
    (integrable_finsetSum _ fun i hi ↦ (hf i hi).const_mul (s.card : ℝ)⁻¹)
    (Filter.Eventually.of_forall hpoint)
  simpa only [integral_finsetSum _ fun i hi ↦ (hf i hi).const_mul _, integral_const_mul,
    Finset.mul_sum] using hbound

/-- **Cauchy–Schwarz inequality for lower Lebesgue integrals.** If `f` and `g` are a.e. measurable
and `h x ^ 2 ≤ f x * g x` almost everywhere with respect to `μ`, then
`(∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`. -/
theorem sq_lintegral_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {f g h : Z → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (h_sq : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  rw [ENNReal.sq_le_mul_iff]
  calc ∫⁻ x, h x ∂μ
      ≤ ∫⁻ x, f x ^ (2 : ℝ)⁻¹ * g x ^ (2 : ℝ)⁻¹ ∂μ :=
        lintegral_mono_ae (h_sq.mono fun _ hx ↦ ENNReal.sq_le_mul_iff.mp hx)
    _ ≤ (∫⁻ x, f x ∂μ) ^ (2 : ℝ)⁻¹ * (∫⁻ x, g x ∂μ) ^ (2 : ℝ)⁻¹ :=
        ENNReal.lintegral_mul_norm_pow_le hf hg (by positivity) (by positivity) (by norm_num)

/-- Support-restricted weighted Cauchy–Schwarz inequality for Lebesgue integrals: if `f` vanishes
almost everywhere outside `N`, `u` and `v` are a.e. measurable with respect to `μ.restrict N`,
`f x ^ 2 ≤ u x * v x` for almost every `x ∈ N`, and `∫⁻ x in N, u x ∂μ ≤ K`, then
`(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ`.

Adapted from `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sq_lintegral_le_of_ae_support_subset {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {N : Set Z} {f u v : Z → ℝ≥0∞} {K : ℝ≥0∞} (hsupp : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ N)
    (hu : AEMeasurable u (μ.restrict N)) (hv : AEMeasurable v (μ.restrict N))
    (h_mass : ∫⁻ x in N, u x ∂μ ≤ K) (h_bound : ∀ᵐ x ∂μ.restrict N, f x ^ 2 ≤ u x * v x) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, v x ∂μ := by
  calc (∫⁻ x, f x ∂μ) ^ 2
    _ = (∫⁻ x in N, f x ∂μ) ^ 2 := by
      rw [setLIntegral_eq_lintegral_of_ae_compl_eq_zero (hsupp.mono fun _ ↦ not_imp_comm.1)]
    _ ≤ (∫⁻ x in N, u x ∂μ) * ∫⁻ x in N, v x ∂μ := sq_lintegral_le hu hv h_bound
    _ ≤ K * ∫⁻ x, v x ∂μ := mul_le_mul' h_mass (setLIntegral_le_lintegral N v)

/-- Unweighted case of `MeasureTheory.sq_lintegral_le_of_ae_support_subset`: if `f` vanishes
almost everywhere outside `N` and `μ N ≤ K`, then `(∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ`.
No measurability of `f` is needed.

Adapted from `New.Floors.PlaceData.IsPairingKernel.pivotL1Norm_sq_le_of_floorMassLe_one` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {N : Set Z} {f : Z → ℝ≥0∞} {K : ℝ≥0∞}
    (hsupp : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ N) (h_mass : μ N ≤ K) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ K * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := μ.restrict N) (u := f)
    (r := 2) one_le_two
  rw [Measure.restrict_apply_univ, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h
  simp_rw [ENNReal.rpow_two] at h
  calc (∫⁻ x, f x ∂μ) ^ 2
    _ = (∫⁻ x in N, f x ∂μ) ^ 2 := by
      rw [setLIntegral_eq_lintegral_of_ae_compl_eq_zero (hsupp.mono fun _ ↦ not_imp_comm.1)]
    _ ≤ μ N * ∫⁻ x in N, f x ^ 2 ∂μ := h
    _ ≤ K * ∫⁻ x, f x ^ 2 ∂μ := mul_le_mul' h_mass (setLIntegral_le_lintegral N _)

/-- **The equality case of the Cauchy–Schwarz inequality against a constant.** For a finite
measure `μ` and a real function `f` in `L²(μ)`, `(∫ f) ^ 2 = μ(univ) ∫ f ^ 2` if and only if `f` is
almost everywhere equal to its average `⨍ x, f x ∂μ`. -/
theorem MemLp.sq_integral_eq_measureReal_univ_mul_integral_sq_iff {Z : Type*}
    [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {f : Z → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 = μ.real Set.univ * ∫ x, f x ^ 2 ∂μ ↔ f =ᵐ[μ] fun _ ↦ ⨍ x, f x ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [Filter.EventuallyEq]
  have hM : μ.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  constructor
  · intro heq
    -- Equality in Jensen's inequality for the strictly convex function `x ↦ x ^ 2`.
    refine ((Even.strictConvexOn_pow even_two two_ne_zero).ae_eq_const_or_map_average_lt
      (continuous_pow 2).continuousOn isClosed_univ (by simp) (hf.integrable one_le_two)
      hf.integrable_sq).resolve_right (Eq.not_gt ?_)
    simp only [average_eq, smul_eq_mul, mul_pow, heq]
    field_simp
  · intro h
    have hsq : ∫ x, f x ^ 2 ∂μ = μ.real Set.univ * (⨍ x, f x ∂μ) ^ 2 := by
      rw [integral_congr_ae (h.mono fun x hx ↦ congrArg (· ^ 2) hx), integral_const, smul_eq_mul]
    rw [hsq, average_eq, smul_eq_mul]
    field_simp

end MeasureTheory
