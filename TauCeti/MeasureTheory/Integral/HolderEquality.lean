/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Equality in the integral Hölder and Minkowski inequalities

For conjugate real exponents `p, q` and measurable `f, g : α → ℝ≥0∞` with `∫ f ^ p` and `∫ g ^ q`
finite and nonzero, equality holds in Hölder's inequality
`∫ f g ≤ (∫ f ^ p) ^ (1 / p) (∫ g ^ q) ^ (1 / q)` exactly when `f ^ p` and `g ^ q` are proportional
almost everywhere. For `1 < p` and `∫ f ^ p`, `∫ g ^ p` finite and nonzero, equality holds in
Minkowski's inequality `‖f + g‖_p ≤ ‖f‖_p + ‖g‖_p` exactly when `f` and `g` are proportional almost
everywhere. For real functions, Hölder's inequality `|∫ f g| ≤ ‖f‖_p ‖g‖_q` is an equality exactly
when moreover `f g` has constant sign almost everywhere.

Against the constant `1` on a finite measure space, Hölder's inequality reads
`(∫ f) ^ p ≤ μ(univ) ^ (p - 1) ∫ f ^ p`. For `p > 1` and `∫ f ^ p` finite, equality holds exactly
when `f` is almost everywhere constant; here `∫ f ^ p = 0` is allowed.

In the first two statements the integrals have to be nonzero: if `∫ g ^ q = 0`, both sides of
either inequality agree for every `f`, while `f` is a positive multiple of `g` only if it vanishes
almost everywhere. For `p = 1` Minkowski's inequality is always an equality.

Hölder's inequality itself, `∫ f g ≤ ‖f‖_p ‖g‖_q` for `f, g : α → ℝ≥0∞`, is stated here in terms of
`eLpNorm` for Hölder conjugate exponents `p, q ∈ [1, ∞]`, including the endpoints `1` and `∞`.

The Hölder case restates Mathlib's `ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top`,
where the two normalised functions agree. The Minkowski case follows from it as in the usual proof
of the inequality: `∫ (f + g) ^ p` is the sum of the integrals of `f (f + g) ^ (p - 1)` and
`g (f + g) ^ (p - 1)`, and Hölder's inequality has to be an equality for both. For functions with
values in a strictly convex space see `MeasureTheory.eLpNorm_add_eq_add_iff`.

## Main results

* `TauCeti.lintegral_mul_le_eLpNorm_mul_eLpNorm`: Hölder's inequality in `ℝ≥0∞`, in terms of
  `eLpNorm`.
* `TauCeti.lintegral_mul_eq_iff`: the equality case of Hölder's inequality in `ℝ≥0∞`.
* `TauCeti.lintegral_rpow_mul_rpow_one_sub_eq_iff`: the same for the form
  `∫ f ^ p * g ^ (1 - p) ≤ (∫ f) ^ p * (∫ g) ^ (1 - p)`, `0 < p < 1`, of the inequality.
* `TauCeti.rpow_lintegral_eq_measure_univ_rpow_mul_iff`: the equality case of Hölder's inequality
  against the constant `1`, `(∫ f) ^ p ≤ μ(univ) ^ (p - 1) ∫ f ^ p`, on a finite measure space.
* `TauCeti.lintegral_Lp_add_eq_iff`: the equality case of Minkowski's inequality in `ℝ≥0∞`.
* `TauCeti.eNorm_integral_mul_eq_iff`: the equality case of Hölder's inequality for real functions.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 2nd edition, Cambridge University
  Press, 1952, Theorem 189, p. 140, and Theorem 198, p. 146.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- **Hölder's inequality** `∫ u v ≤ ‖u‖_p ‖v‖_q` for functions with values in `ℝ≥0∞` and Hölder
conjugate exponents `p` and `q`, including `1` and `∞`. -/
theorem lintegral_mul_le_eLpNorm_mul_eLpNorm {p q : ℝ≥0∞} [p.HolderConjugate q] {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤ eLpNorm u p μ * eLpNorm v q μ := by
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm_of_pos (μ := μ) (p := p) (q := q)
    (r := 1) (fun a b : ℝ≥0∞ ↦ a * b) 1 (f := u) (g := v)
    (fun _ _ ↦ (hu.mul hv).aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp) zero_lt_one
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ u x * v x)
    (hu.mul hv).aestronglyMeasurable] at h
  simpa only [eNorm_eq_self, one_mul] using h

/-- **Equality in Hölder's inequality**: for conjugate exponents `p` and `q` and
`∫ f ^ p`, `∫ g ^ q` finite and nonzero, `∫ f g = (∫ f ^ p) ^ (1 / p) (∫ g ^ q) ^ (1 / q)` exactly
when `f ^ p = c g ^ q` almost everywhere for some `c > 0`. -/
theorem lintegral_mul_eq_iff {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf0 : ∫⁻ a, f a ^ p ∂μ ≠ 0) (hftop : ∫⁻ a, f a ^ p ∂μ ≠ ∞)
    (hg0 : ∫⁻ a, g a ^ q ∂μ ≠ 0) (hgtop : ∫⁻ a, g a ^ q ∂μ ≠ ∞) :
    ∫⁻ a, f a * g a ∂μ = (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * (∫⁻ a, g a ^ q ∂μ) ^ (1 / q) ↔
      ∃ c : ℝ≥0, 0 < c ∧ (fun a ↦ f a ^ p) =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * g a ^ q := by
  have key := ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hpq hf hg hftop hgtop
    hf0 hg0
  simp only [Pi.mul_apply] at key
  rw [key]
  constructor
  · intro h
    have hc := ENNReal.div_ne_top hftop hg0
    refine ⟨((∫⁻ a, f a ^ p ∂μ) / ∫⁻ a, g a ^ q ∂μ).toNNReal,
      ENNReal.toNNReal_pos (ENNReal.div_ne_zero.2 ⟨hf0, hgtop⟩) hc, ?_⟩
    filter_upwards [h] with a ha
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at ha
    rw [ENNReal.coe_toNNReal hc, div_eq_mul_inv, mul_assoc, ← ha, ← mul_assoc,
      ENNReal.mul_inv_cancel hf0 hftop, one_mul]
  · rintro ⟨c, hc, h⟩
    have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc.ne'
    rw [lintegral_congr_ae h, lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    filter_upwards [h] with a ha
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, ha]
    rw [ENNReal.mul_inv (.inl hc0) (.inl ENNReal.coe_ne_top), mul_mul_mul_comm,
      ENNReal.inv_mul_cancel hc0 ENNReal.coe_ne_top, one_mul]

/-- **Equality in Hölder's inequality** in the form
`∫ f ^ p * g ^ (1 - p) ≤ (∫ f) ^ p * (∫ g) ^ (1 - p)` for `0 < p < 1`
(`ENNReal.lintegral_mul_norm_pow_le`): if `∫ f` and `∫ g` are finite and nonzero, equality holds
exactly when `f = c g` almost everywhere for some `c > 0`. -/
theorem lintegral_rpow_mul_rpow_one_sub_eq_iff {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hf0 : ∫⁻ a, f a ∂μ ≠ 0) (hftop : ∫⁻ a, f a ∂μ ≠ ∞)
    (hg0 : ∫⁻ a, g a ∂μ ≠ 0) (hgtop : ∫⁻ a, g a ∂μ ≠ ∞) :
    ∫⁻ a, f a ^ p * g a ^ (1 - p) ∂μ = (∫⁻ a, f a ∂μ) ^ p * (∫⁻ a, g a ∂μ) ^ (1 - p) ↔
      ∃ c : ℝ≥0, 0 < c ∧ f =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * g a := by
  have hfp (a : α) : (f a ^ p) ^ p⁻¹ = f a := ENNReal.rpow_rpow_inv hp0.ne' _
  have hgp (a : α) : (g a ^ (1 - p)) ^ (1 - p)⁻¹ = g a :=
    ENNReal.rpow_rpow_inv (sub_pos.2 hp1).ne' _
  simpa only [hfp, hgp, one_div, inv_inv] using
    lintegral_mul_eq_iff (hf.pow_const p) (hg.pow_const (1 - p))
      (Real.HolderConjugate.inv_one_sub_inv hp0 hp1)
      (by simpa only [hfp] using hf0) (by simpa only [hfp] using hftop)
      (by simpa only [hgp] using hg0) (by simpa only [hgp] using hgtop)

/-- **Equality in Hölder's inequality against the constant `1`**: for a finite measure `μ`,
`p > 1` and `∫ f ^ p < ∞`, the inequality `(∫ f) ^ p ≤ μ(univ) ^ (p - 1) ∫ f ^ p`
(`TauCeti.rpow_lintegral_le_measure_univ_rpow_mul`) is an equality exactly when `f` is almost
everywhere constant. -/
theorem rpow_lintegral_eq_measure_univ_rpow_mul_iff [IsFiniteMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) (hftop : ∫⁻ a, f a ^ p ∂μ ≠ ∞) :
    (∫⁻ a, f a ∂μ) ^ p = μ Set.univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂μ ↔
      ∃ c : ℝ≥0∞, f =ᵐ[μ] fun _ ↦ c := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro h
    rcases eq_or_ne (∫⁻ a, f a ^ p ∂μ) 0 with h0 | h0
    · refine ⟨0, ((lintegral_eq_zero_iff' (hf.pow_const p)).1 h0).mono fun a ha ↦ ?_⟩
      exact (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 ha
    have hμ : μ Set.univ ≠ 0 := fun hμ ↦ h0 (by simp [Measure.measure_univ_eq_zero.1 hμ])
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
    have hexp : (p - 1) * (1 / p) = 1 / (p / (p - 1)) := by
      rw [one_div_div, mul_one_div]
    -- Taking `p`-th roots gives equality in Hölder's inequality for `f` and `1`.
    have hroot : ∫⁻ a, f a * 1 ∂μ = (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) *
        (∫⁻ _, (1 : ℝ≥0∞) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) := by
      simp only [mul_one, ENNReal.one_rpow, lintegral_const, one_mul]
      rw [← hexp, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm,
        ← h, one_div, ENNReal.rpow_rpow_inv hp0.ne']
    obtain ⟨c, -, hc⟩ := (lintegral_mul_eq_iff hf aemeasurable_const hpq h0 hftop
      (by simpa using hμ) (by simp)).1 hroot
    refine ⟨(c : ℝ≥0∞) ^ p⁻¹, hc.mono fun a ha ↦ ?_⟩
    simp only [ENNReal.one_rpow, mul_one] at ha
    rw [← ha, ENNReal.rpow_rpow_inv hp0.ne']
  · rintro ⟨c, hc⟩
    rw [lintegral_congr_ae hc, lintegral_congr_ae (hc.mono fun a ha ↦ congrArg (· ^ p) ha),
      lintegral_const, lintegral_const, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.rpow_eq_mul_rpow_sub_one (μ Set.univ) hp.le]
    ring

/-- If Minkowski's inequality is an equality for `f` and `g`, then `f ^ p` is a positive multiple of
`(f + g) ^ p` almost everywhere. -/
private theorem exists_rpow_eq_mul_add_rpow {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p)
    (hf0 : ∫⁻ a, f a ^ p ∂μ ≠ 0) (hftop : ∫⁻ a, f a ^ p ∂μ ≠ ∞) (hgtop : ∫⁻ a, g a ^ p ∂μ ≠ ∞)
    (h : (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) =
      (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, g a ^ p ∂μ) ^ (1 / p)) :
    ∃ c : ℝ≥0, 0 < c ∧ (fun a ↦ f a ^ p) =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * (f a + g a) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  set q := p.conjExponent
  set N := ∫⁻ a, (f a + g a) ^ p ∂μ
  have hNtop : N ≠ ∞ := (ENNReal.lintegral_rpow_add_lt_top_of_lintegral_rpow_lt_top hf
    hftop.lt_top hgtop.lt_top hp.le).ne
  have hN0 : N ≠ 0 := fun h0 ↦ hf0 (nonpos_iff_eq_zero.1 (h0 ▸ lintegral_mono fun a ↦
    ENNReal.rpow_le_rpow le_self_add hp0.le))
  -- The `q`-th power of `w = (f + g) ^ (p - 1)` is `(f + g) ^ p`.
  set w : α → ℝ≥0∞ := fun a ↦ (f a + g a) ^ (p - 1)
  have hw : AEMeasurable w μ := (hf.add hg).pow_const _
  have hwq (a : α) : w a ^ q = (f a + g a) ^ p := by
    rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
  have hwN : ∫⁻ a, w a ^ q ∂μ = N := lintegral_congr hwq
  have hsum : ∫⁻ a, f a * w a ∂μ + ∫⁻ a, g a * w a ∂μ = N := by
    rw [← lintegral_add_left' (hf.fun_mul hw)]
    refine lintegral_congr fun a ↦ ?_
    rw [← add_mul]
    nth_rw 1 [← ENNReal.rpow_one (f a + g a)]
    rw [← ENNReal.rpow_add_of_nonneg 1 _ zero_le_one (sub_nonneg.2 hp.le), add_sub_cancel]
  have hNq : N ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hpq.symm.one_div_nonneg hNtop
  have hfw : ∫⁻ a, f a * w a ∂μ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * N ^ (1 / q) :=
    ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq hf (hf.add hg)
  have hgw : ∫⁻ a, g a * w a ∂μ ≤ (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) * N ^ (1 / q) :=
    ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq hg (hf.add hg)
  -- The two Hölder bounds add up to `N ^ (1 / p) * N ^ (1 / q) = N`, so both are equalities.
  have htot : (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * N ^ (1 / q) +
      (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) * N ^ (1 / q) = N := by
    rw [← add_mul, ← h, ← ENNReal.rpow_add _ _ hN0 hNtop, one_div, one_div,
      hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hgw' : (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) * N ^ (1 / q) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hpq.one_div_nonneg hgtop) hNq
  have heq := hfw.antisymm (ENNReal.le_of_add_le_add_right hgw'
    ((htot.trans hsum.symm).trans_le (add_le_add_right hgw _)))
  rw [← hwN] at heq
  obtain ⟨c, hc, hcf⟩ := (lintegral_mul_eq_iff hf hw hpq hf0 hftop (hwN ▸ hN0) (hwN ▸ hNtop)).1 heq
  exact ⟨c, hc, by simpa only [hwq] using hcf⟩

/-- **Equality in Minkowski's inequality**: for `1 < p` and `∫ f ^ p`, `∫ g ^ p` finite and nonzero,
`(∫ (f + g) ^ p) ^ (1 / p) = (∫ f ^ p) ^ (1 / p) + (∫ g ^ p) ^ (1 / p)` exactly when `f = c g`
almost everywhere for some `c > 0`. -/
theorem lintegral_Lp_add_eq_iff {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {p : ℝ} (hp : 1 < p) (hf0 : ∫⁻ a, f a ^ p ∂μ ≠ 0) (hftop : ∫⁻ a, f a ^ p ∂μ ≠ ∞)
    (hg0 : ∫⁻ a, g a ^ p ∂μ ≠ 0) (hgtop : ∫⁻ a, g a ^ p ∂μ ≠ ∞) :
    (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) =
        (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) + (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) ↔
      ∃ c : ℝ≥0, 0 < c ∧ f =ᵐ[μ] fun a ↦ (c : ℝ≥0∞) * g a := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  constructor
  · intro h
    obtain ⟨c, hc, hcf⟩ := exists_rpow_eq_mul_add_rpow hf hg hp hf0 hftop hgtop h
    obtain ⟨d, hd, hdg⟩ := exists_rpow_eq_mul_add_rpow hg hf hp hg0 hgtop hftop (by
      simpa only [add_comm] using h)
    refine ⟨(c / d) ^ p⁻¹, NNReal.rpow_pos (div_pos hc hd), ?_⟩
    filter_upwards [hcf, hdg] with a hfa hga
    have hd0 : (d : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hd.ne'
    have hfg : f a ^ p = ((c / d : ℝ≥0) : ℝ≥0∞) * g a ^ p := by
      rw [hfa, hga, add_comm (g a), ENNReal.coe_div hd.ne', ← mul_assoc,
        ENNReal.div_mul_cancel hd0 ENNReal.coe_ne_top]
    rw [← ENNReal.rpow_rpow_inv hp0.ne' (f a), hfg,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ENNReal.rpow_rpow_inv hp0.ne',
      ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hp0.le)]
  · rintro ⟨c, -, h⟩
    have hmul (b : ℝ≥0∞) (hb : b ≠ ∞) :
        (∫⁻ a, (b * g a) ^ p ∂μ) ^ (1 / p) = b * (∫⁻ a, g a ^ p ∂μ) ^ (1 / p) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le hb),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), one_div,
        ENNReal.rpow_rpow_inv hp0.ne']
    have hadd : ∫⁻ a, (f a + g a) ^ p ∂μ = ∫⁻ a, ((c + 1 : ℝ≥0∞) * g a) ^ p ∂μ :=
      lintegral_congr_ae (h.mono fun a ha ↦ by simp only [ha, add_mul, one_mul])
    have hfc : ∫⁻ a, f a ^ p ∂μ = ∫⁻ a, ((c : ℝ≥0∞) * g a) ^ p ∂μ :=
      lintegral_congr_ae (h.mono fun a ha ↦ by simp only [ha])
    rw [hadd, hfc, hmul _ (by finiteness), hmul _ ENNReal.coe_ne_top, add_mul, one_mul]

/-- For `0 < p` and a function `f ∈ L^p` which does not vanish almost everywhere, `‖f‖_p` is the
`p`-th root of the integral of `|f| ^ p`, which is finite and nonzero. -/
private theorem eLpNorm_ofReal_eq_and_lintegral_ne {f : α → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : MemLp f (.ofReal p) μ) (hf0 : ¬ f =ᵐ[μ] 0) :
    eLpNorm f (.ofReal p) μ = (∫⁻ a, ‖f a‖ₑ ^ p ∂μ) ^ (1 / p) ∧
      ∫⁻ a, ‖f a‖ₑ ^ p ∂μ ≠ 0 ∧ ∫⁻ a, ‖f a‖ₑ ^ p ∂μ ≠ ∞ := by
  have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have h : eLpNorm f (.ofReal p) μ = (∫⁻ a, ‖f a‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
  refine ⟨h, fun h0 ↦ hf0 ((eLpNorm_eq_zero_iff hp').1 ?_), fun htop ↦ hf.eLpNorm_lt_top.ne ?_⟩
  · rw [h, h0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp)]
  · rw [h, htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hp)]

/-- If `g ∈ L^q`, `|f| ^ p = c |g| ^ q` and `f g ≥ 0` almost everywhere, then `f ∈ L^p`: such an `f`
is `c ^ (1 / p) |g| ^ (q / p)` times the sign of `g`. -/
private theorem memLp_of_abs_rpow_eq_of_mul_nonneg {f g : α → ℝ} {p q c : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hc : 0 < c) (hg : MemLp g (.ofReal q) μ)
    (h : (fun a ↦ |f a| ^ p) =ᵐ[μ] fun a ↦ c * |g a| ^ q) (hfg : 0 ≤ᵐ[μ] fun a ↦ f a * g a) :
    MemLp f (.ofReal p) μ := by
  have habs : ∀ᵐ a ∂μ, |f a| = c ^ p⁻¹ * |g a| ^ (q / p) := h.mono fun a ha ↦ by
    simp only at ha
    rw [← Real.rpow_rpow_inv (abs_nonneg (f a)) hp.ne', ha, Real.mul_rpow hc.le (by positivity),
      ← Real.rpow_mul (abs_nonneg _), div_eq_mul_inv]
  have hsign : f =ᵐ[μ] fun a ↦ c ^ p⁻¹ * |g a| ^ (q / p) * (g a / |g a|) := by
    filter_upwards [habs, hfg] with a ha hfga
    rw [← ha]
    rcases lt_trichotomy (g a) 0 with hga | hga | hga
    · rw [abs_of_neg hga, div_neg, div_self hga.ne,
        abs_of_nonpos (nonpos_of_mul_nonneg_left hfga hga)]
      ring
    · have h0 : |f a| = 0 := by
        rw [ha, hga, abs_zero, Real.zero_rpow (div_pos hq hp).ne', mul_zero]
      rw [h0, abs_eq_zero.1 h0, zero_mul]
    · rw [abs_of_pos hga, div_self hga.ne', mul_one,
        abs_of_nonneg (nonneg_of_mul_nonneg_left hfga hga)]
  have hgm : AEMeasurable g μ := hg.aestronglyMeasurable.aemeasurable
  have hfm : AEStronglyMeasurable f μ :=
    (AEMeasurable.aestronglyMeasurable (by fun_prop)).congr hsign.symm
  have hpow := hg.norm_rpow_div (q := .ofReal (q / p))
    (.inl (ENNReal.ofReal_pos.2 hq).ne') ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (div_pos hq hp).le, ← ENNReal.ofReal_div_of_pos (div_pos hq hp),
    div_div_cancel₀ hq.ne'] at hpow
  refine hpow.of_le_mul (c := c ^ p⁻¹) hfm (habs.mono fun a ha ↦ ?_)
  rw [Real.norm_eq_abs, ha, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]

/-- The equality case of Hölder's inequality for real `f ∈ L^p` and `g ∈ L^q`. -/
private theorem eNorm_integral_mul_eq_iff_of_memLp {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : MemLp f (.ofReal p) μ) (hg : MemLp g (.ofReal q) μ)
    (hf0 : ¬ f =ᵐ[μ] 0) (hg0 : ¬ g =ᵐ[μ] 0) :
    ‖∫ a, f a * g a ∂μ‖ₑ = eLpNorm f (.ofReal p) μ * eLpNorm g (.ofReal q) μ ↔
      (∃ c : ℝ, 0 < c ∧ (fun a ↦ |f a| ^ p) =ᵐ[μ] fun a ↦ c * |g a| ^ q) ∧
        ((0 ≤ᵐ[μ] fun a ↦ f a * g a) ∨ (fun a ↦ f a * g a) ≤ᵐ[μ] 0) := by
  have hcoe (x : ℝ) {r : ℝ} (hr : 0 < r) : ‖x‖ₑ ^ r = ENNReal.ofReal (|x| ^ r) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hr.le, Real.norm_eq_abs]
  obtain ⟨hfE, hF0, hFtop⟩ := eLpNorm_ofReal_eq_and_lintegral_ne hpq.pos hf hf0
  obtain ⟨hgE, hG0, hGtop⟩ := eLpNorm_ofReal_eq_and_lintegral_ne hpq.symm.pos hg hg0
  have hfm := hf.aestronglyMeasurable.eNorm
  have hgm := hg.aestronglyMeasurable.eNorm
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have hint : Integrable (fun a ↦ f a * g a) μ := hf.integrable_mul hg
  -- The two inequalities `|∫ f g| ≤ ∫ |f| |g| ≤ ‖f‖_p ‖g‖_q` have to be equalities.
  have hnorm : ∫⁻ a, ‖f a‖ₑ * ‖g a‖ₑ ∂μ = ENNReal.ofReal (∫ a, |f a * g a| ∂μ) := by
    simp only [← eNorm_mul, ← Real.norm_eq_abs, ofReal_integral_norm_eq_lintegral_eNorm hint]
  have habs : ‖∫ a, f a * g a ∂μ‖ₑ = ENNReal.ofReal |∫ a, f a * g a ∂μ| := by
    rw [← ofReal_norm, Real.norm_eq_abs]
  have h₁ : ‖∫ a, f a * g a ∂μ‖ₑ ≤ ∫⁻ a, ‖f a‖ₑ * ‖g a‖ₑ ∂μ := by
    rw [habs, hnorm]
    exact ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
  have h₂ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfm hgm
  simp only [Pi.mul_apply] at h₂
  have hsplit : ‖∫ a, f a * g a ∂μ‖ₑ = eLpNorm f (.ofReal p) μ * eLpNorm g (.ofReal q) μ ↔
      ∫⁻ a, ‖f a‖ₑ * ‖g a‖ₑ ∂μ = (∫⁻ a, ‖f a‖ₑ ^ p ∂μ) ^ (1 / p) *
        (∫⁻ a, ‖g a‖ₑ ^ q ∂μ) ^ (1 / q) ∧
      ‖∫ a, f a * g a ∂μ‖ₑ = ∫⁻ a, ‖f a‖ₑ * ‖g a‖ₑ ∂μ := by
    rw [hfE, hgE]
    exact ⟨fun h ↦ ⟨h₂.antisymm (h ▸ h₁), h₁.antisymm (h ▸ h₂)⟩, fun h ↦ h.2.trans h.1⟩
  rw [hsplit]
  refine and_congr ?_ ?_
  · rw [lintegral_mul_eq_iff hfm hgm hpq hF0 hFtop hG0 hGtop]
    have hiff (c : ℝ) (hc : 0 < c) (a : α) :
        ‖f a‖ₑ ^ p = ENNReal.ofReal c * ‖g a‖ₑ ^ q ↔ |f a| ^ p = c * |g a| ^ q := by
      rw [hcoe _ hpq.pos, hcoe _ hpq.symm.pos, ← ENNReal.ofReal_mul hc.le,
        ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, h.mono fun a ha ↦ (hiff c hc a).1 (by simpa using ha)⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c.toNNReal, Real.toNNReal_pos.2 hc, h.mono fun a ha ↦ (hiff c hc a).2 ha⟩
  · rw [habs, hnorm, ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _)
      (integral_nonneg fun a ↦ abs_nonneg _), MeasureTheory.abs_integral_eq_integral_abs_iff hint]

/-- **Equality in Hölder's inequality for real functions**: for conjugate exponents `p` and `q`,
`g ∈ L^q` and `f`, neither of them zero almost everywhere, `|∫ f g| = ‖f‖_p ‖g‖_q` exactly when
`|f| ^ p = c |g| ^ q` almost everywhere for some `c > 0` and `f g` has constant sign almost
everywhere. If `f ∉ L^p`, then neither side holds. -/
theorem eNorm_integral_mul_eq_iff {f g : α → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hg : MemLp g (.ofReal q) μ) (hf0 : ¬ f =ᵐ[μ] 0) (hg0 : ¬ g =ᵐ[μ] 0) :
    ‖∫ a, f a * g a ∂μ‖ₑ = eLpNorm f (.ofReal p) μ * eLpNorm g (.ofReal q) μ ↔
      (∃ c : ℝ, 0 < c ∧ (fun a ↦ |f a| ^ p) =ᵐ[μ] fun a ↦ c * |g a| ^ q) ∧
        ((0 ≤ᵐ[μ] fun a ↦ f a * g a) ∨ (fun a ↦ f a * g a) ≤ᵐ[μ] 0) := by
  by_cases hf : MemLp f (.ofReal p) μ
  · exact eNorm_integral_mul_eq_iff_of_memLp hpq hf hg hf0 hg0
  refine iff_of_false (fun h ↦ ?_) fun ⟨⟨c, hc, h⟩, hs⟩ ↦ hf ?_
  · have hg' : eLpNorm g (.ofReal q) μ ≠ 0 := fun h0 ↦
      hg0 ((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hpq.symm.pos).ne').1 h0)
    rw [not_lt_top_iff.1 ((memLp_iff_eLpNorm_of_pos
      (ENNReal.ofReal_pos.2 hpq.pos)).not.1 hf), ENNReal.top_mul hg'] at h
    exact eNorm_ne_top h
  · rcases hs with hs | hs
    · exact memLp_of_abs_rpow_eq_of_mul_nonneg hpq.pos hpq.symm.pos hc hg h hs
    · refine memLp_of_abs_rpow_eq_of_mul_nonneg hpq.pos hpq.symm.pos hc hg.neg ?_ ?_
      · simpa only [Pi.neg_apply, abs_neg] using h
      · exact hs.mono fun a ha ↦ by simpa using ha

end TauCeti
