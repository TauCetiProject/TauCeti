/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Schur's test with a factorized kernel

Schur's test (`TauCeti.lintegral_rpow_lintegral_mul_le`) bounds the integral operator with a
nonnegative kernel `k` on `Lᵖ` by bounds for the row integrals `∫ k(x, y) dν(y)` and the column
integrals `∫ k(x, y) dμ(x)`. If one of these is infinite, the operator can still be bounded. It
suffices that `k ≤ a ^ (1/q) * b ^ (1/p)`, with `1/p + 1/q = 1`, for kernels `a` with bounded row
integrals and `b` with bounded column integrals.

The example to have in mind is the kernel `‖x - y‖ ^ (-m)` between a surface of dimension `m`,
over which it is not integrable, and the surrounding space of dimension `m + 1`. It is the
geometric mean of `‖x - y‖ ^ (ε - m)`, integrable over the surface, and `‖x - y‖ ^ (-ε - m)`,
integrable over bounded subsets of the space, for `0 < ε < 1`.

## Main declarations

* `TauCeti.lintegral_rpow_lintegral_mul_le_of_le_rpow_mul_rpow`: Schur's test for a kernel bounded
  by a product `a ^ (1/q) * b ^ (1/p)`, with row bounds for `a` and column bounds for `b`.

## References

* G. B. Folland, *Real Analysis*, 2nd ed., Theorem 6.18, whose proof by Hölder's inequality and
  Tonelli's theorem is followed here.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

/-- **Schur's test with a factorized kernel.** Let `p` and `q` be conjugate exponents and let the
kernel `k` be at most `a ^ (1/q) * b ^ (1/p)` almost everywhere. If the row integrals
`∫⁻ y, a x y ∂ν` are at most `A` for almost every `x` and the column integrals `∫⁻ x, b x y ∂μ` are
at most `B` for almost every `y`, then
`∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν`.

Schur's test `TauCeti.lintegral_rpow_lintegral_mul_le` is the case `a = b = k`. The factorized form
applies to kernels whose own row or column integrals are infinite. -/
theorem lintegral_rpow_lintegral_mul_le_of_le_rpow_mul_rpow [SFinite μ] [SFinite ν]
    {k a b : α → β → ℝ≥0∞} (ha : ∀ᵐ x ∂μ, AEMeasurable (a x) ν)
    (hb : AEMeasurable (Function.uncurry b) (μ.prod ν)) {g : β → ℝ≥0∞} (hg : AEMeasurable g ν)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, k x y ≤ a x y ^ q⁻¹ * b x y ^ p⁻¹) {A B : ℝ≥0∞}
    (hA : ∀ᵐ x ∂μ, ∫⁻ y, a x y ∂ν ≤ A) (hB : ∀ᵐ y ∂ν, ∫⁻ x, b x y ∂μ ≤ B) :
    ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ ≤ A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν := by
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hjoint : AEMeasurable (Function.uncurry fun x y ↦ b x y * g y ^ p) (μ.prod ν) :=
    hb.mul (hg.pow_const p).comp_snd
  have hbrow : ∀ᵐ x ∂μ, AEMeasurable (b x) ν := hb.prodMk_left
  have hbcol : ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ b x y) μ := hb.prod_swap.prodMk_left
  -- Hölder's inequality for almost every fixed `x`, then Tonelli's theorem.
  have hrow : ∀ᵐ x ∂μ, (∫⁻ y, k x y * g y ∂ν) ^ p ≤ A ^ (p - 1) * ∫⁻ y, b x y * g y ^ p ∂ν := by
    filter_upwards [ha, hbrow, hk, hA] with x hax hbx hkx hAx
    calc (∫⁻ y, k x y * g y ∂ν) ^ p
        ≤ (∫⁻ y, a x y ^ q⁻¹ * (b x y ^ p⁻¹ * g y) ∂ν) ^ p := by
          refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hkx.mono fun y hy ↦ ?_)) hp.le
          rw [← mul_assoc]
          gcongr
      _ ≤ ((∫⁻ y, (a x y ^ q⁻¹) ^ q ∂ν) ^ (1 / q) *
            (∫⁻ y, (b x y ^ p⁻¹ * g y) ^ p ∂ν) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
            (hax.pow_const _) ((hbx.pow_const _).mul hg)) hp.le
      _ = (∫⁻ y, a x y ∂ν) ^ (p - 1) * ∫⁻ y, b x y * g y ^ p ∂ν := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            inv_mul_cancel₀ hq.ne', inv_mul_cancel₀ hp.ne', one_div_mul_cancel hp.ne',
            ENNReal.rpow_one, one_div, inv_mul_eq_div, hpq.div_conj_eq_sub_one]
      _ ≤ _ := by
          have := hpq.sub_one_pos.le
          gcongr
  calc ∫⁻ x, (∫⁻ y, k x y * g y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, A ^ (p - 1) * ∫⁻ y, b x y * g y ^ p ∂ν ∂μ := lintegral_mono_ae hrow
    _ = A ^ (p - 1) * ∫⁻ y, ∫⁻ x, b x y * g y ^ p ∂μ ∂ν := by
        have hmeas : AEMeasurable (fun x ↦ ∫⁻ y, b x y * g y ^ p ∂ν) μ :=
          hjoint.lintegral_prod_right'
        rw [lintegral_const_mul'' _ hmeas, lintegral_lintegral_swap hjoint]
    _ ≤ A ^ (p - 1) * ∫⁻ y, B * g y ^ p ∂ν := by
        gcongr 1
        refine lintegral_mono_ae ?_
        filter_upwards [hB, hbcol] with y hy hby
        rw [lintegral_mul_const'' _ hby]
        gcongr
    _ = A ^ (p - 1) * B * ∫⁻ y, g y ^ p ∂ν := by
        rw [lintegral_const_mul'' _ (hg.pow_const p), mul_assoc]

end TauCeti
