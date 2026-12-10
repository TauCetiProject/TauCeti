/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Kernel
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Pairing
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.WeilForm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.RiemannZeta

/-!
# Weil's form at the truncated Li kernels

Li's test function `Gₙ(s) = 1 - (1 - 1 / s) ^ n` is the Mellin transform of Li's kernel `gₙ` on
`0 < Re s`, and the pairing `∑_ρ m_ρ Gₙ(ρ) conj (Gₖ(1 - conj ρ))` over the zeros of `ζ` is
`λₙ + λₖ - λ_|n - k|`, in terms of the Li coefficients `λₙ`. The kernels `gₙ` are not
compactly supported in `(0, ∞)`, but their truncations `g_{n, ε} = (Ioi ε).indicator gₙ` are.
This file shows that Weil's form `W(g_{n, ε}, g_{k, ε})` tends to the pairing
`λₙ + λₖ - λ_|n - k|` as `ε → 0+`. In particular, if `λₙ < 0` then `Re W(g_{n, ε}, g_{n, ε}) < 0`
for all small `ε > 0`: a negative Li coefficient produces a compactly supported function on
which Weil's form is negative.

For each zero the Mellin transforms of `g_{n, ε}` at `ρ` and at `1 - conj ρ` tend to `Gₙ(ρ)` and
`Gₙ(1 - conj ρ)`, and the statement is an exchange of limit and sum. The truncation error at `s`
is of size `ε ^ (Re s) (1 + |log ε|) ^ (n - 1) / ‖s‖`, which is bounded uniformly in `ε` only
by `(Re s) ^ (1 - n) / ‖s‖`, and the real parts of the zeros are not bounded away from `0` or `1`.
The classical zero-free region supplies the missing control: every zero has
`c / log (|Im ρ| + 3) ≤ Re ρ ≤ 1 - c / log (|Im ρ| + 3)`. The resulting majorant is
`O(log (‖ρ‖ + 3) ^ (n - 1) / ‖ρ‖)`, so the products of majorants are summable over the zeros
because their exponent of convergence is `1`.

## Main results

* `TauCeti.LFunctions.exists_div_log_le_re_of_zetaZeroMult_ne_zero`: the zero-free region on both
  sides of the critical strip, for the points of positive zero multiplicity.
* `TauCeti.LFunctions.tendsto_weilForm_indicator_Ioi_liKernel`: as `ε → 0+`,
  `W(g_{n, ε}, g_{k, ε}) → λₙ + λₖ - λ_|n - k|`.
* `TauCeti.LFunctions.tendsto_weilForm_indicator_Ioi_liKernel_self`: as `ε → 0+`,
  `W(g_{n, ε}, g_{n, ε}) → 2 λₙ`.
* `TauCeti.LFunctions.eventually_re_weilForm_indicator_Ioi_liKernel_self_neg`: if `λₙ < 0`, then
  `Re W(g_{n, ε}, g_{n, ε}) < 0` for all small `ε > 0`.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §3, (3.4), p. 193.
-/

public section

open Asymptotics Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- **The zero-free region on both sides of the critical strip.** There is `c > 0` such that every
point `ρ` of positive zero multiplicity satisfies
`c / log (|Im ρ| + 3) ≤ Re ρ ≤ 1 - c / log (|Im ρ| + 3)`. -/
theorem exists_div_log_le_re_of_zetaZeroMult_ne_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, zetaZeroMult ρ ≠ 0 →
      c / Real.log (|ρ.im| + 3) ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨c, hc, hζ⟩ := riemannZeta_zeroFreeRegion
  have hre {ρ : ℂ} (hρ : zetaZeroMult ρ ≠ 0) : ρ.re < 1 - c / Real.log (|ρ.im| + 3) := by
    obtain ⟨h0, -, h1⟩ := zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hρ
    by_contra h
    exact hζ ρ h1 (not_lt.mp h) h0
  refine ⟨c, hc, fun ρ hρ ↦ ⟨?_, (hre hρ).le⟩⟩
  -- The left bound is the right bound at the reflected zero `1 - ρ`.
  have h := hre (ρ := 1 - ρ) (by rwa [zetaZeroMult_one_sub])
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at h
  linarith

/-- A majorant, uniform in `0 < ε ≤ 1`, of the Mellin transform of the truncated Li kernel
`g_{n, ε}` at points `s` of the region `c / log (|Im s| + 3) ≤ Re s ≤ 1`. -/
private noncomputable def kernelMajorant (c : ℝ) (n : ℕ) (s : ℂ) : ℝ :=
  ‖liTestFunction n s‖ + 2 ^ n * Real.exp 1 * (n - 1).factorial / c ^ (n - 1) *
    (Real.log (|s.im| + 3) ^ (n - 1) * max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖)

private theorem kernelMajorant_nonneg {c : ℝ} (hc : 0 < c) (n : ℕ) (s : ℂ) :
    0 ≤ kernelMajorant c n s := by
  have : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  unfold kernelMajorant
  positivity

private theorem norm_mellin_indicator_Ioi_liKernel_le_kernelMajorant (n : ℕ) {c : ℝ}
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℂ}
    (hs : c / Real.log (|s.im| + 3) ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖mellin ((Ioi ε).indicator (liKernel n)) s‖ ≤ kernelMajorant c n s := by
  have hL : 0 < Real.log (|s.im| + 3) := Real.log_pos (by linarith [abs_nonneg s.im])
  have hσ : 0 < s.re := (div_pos hc hL).trans_le hs
  refine (norm_mellin_indicator_Ioi_liKernel_le n hε hε1 hσ).trans ?_
  unfold kernelMajorant
  -- `exp (Re s) ≤ e` and `(Re s) ^ (1 - n) ≤ (log (|Im s| + 3) / c) ^ (n - 1)`.
  have hpow : 1 / s.re ^ (n - 1) ≤ Real.log (|s.im| + 3) ^ (n - 1) / c ^ (n - 1) := by
    rw [← one_div_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ hL] at hs
    rw [div_le_div_iff₀ hσ hc]
    linarith
  have hexp : Real.exp s.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hs1
  gcongr _ + ?_
  calc 2 ^ n * (Real.exp s.re * (n - 1).factorial / s.re ^ (n - 1)) * max 1 ‖s‖⁻¹ ^ (n - 1) /
        ‖s‖ = 2 ^ n * Real.exp s.re * (n - 1).factorial * (1 / s.re ^ (n - 1)) *
          max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖ := by ring
    _ ≤ 2 ^ n * Real.exp 1 * (n - 1).factorial *
          (Real.log (|s.im| + 3) ^ (n - 1) / c ^ (n - 1)) * max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖ := by
        gcongr
    _ = _ := by ring

/-- The majorant decays like `‖s‖ ^ (-3 / 4)` at infinity. -/
private theorem isBigO_kernelMajorant (c : ℝ) (n : ℕ) :
    kernelMajorant c n =O[Bornology.cobounded ℂ] fun s ↦ ‖s‖⁻¹ ^ (3 / 4 : ℝ) := by
  have hinv : (fun s : ℂ ↦ s⁻¹) =O[Bornology.cobounded ℂ] fun s ↦ ‖s‖⁻¹ ^ (3 / 4 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with s hs
    have h0 : 0 < ‖s‖⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hs)
    rw [norm_inv, one_mul, Real.norm_of_nonneg (by positivity)]
    simpa using Real.rpow_le_rpow_of_exponent_ge h0 (inv_le_one_of_one_le₀ hs)
      (by norm_num : (3 / 4 : ℝ) ≤ 1)
  -- `log (x + 3) ^ (n - 1) / x = O(x ^ (-3 / 4))` as `x → ∞`.
  have hφ : (fun x : ℝ ↦ Real.log (x + 3) ^ (n - 1) / x) =O[atTop]
      fun x ↦ x⁻¹ ^ (3 / 4 : ℝ) := by
    have hlog : (fun x : ℝ ↦ Real.log (x + 3) ^ (n - 1)) =O[atTop]
        fun x ↦ (x + 3) ^ (1 / 4 : ℝ) := by
      simpa only [Function.comp_def, id, Real.rpow_natCast] using
        ((isLittleO_log_rpow_rpow_atTop ((n - 1 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
          |>.isBigO.comp_tendsto (tendsto_atTop_add_const_right _ 3 tendsto_id))
    have hshift : (fun x : ℝ ↦ (x + 3) ^ (1 / 4 : ℝ)) =O[atTop] fun x ↦ x ^ (1 / 4 : ℝ) := by
      refine IsBigO.of_bound ((4 : ℝ) ^ (1 / 4 : ℝ)) ?_
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        ← Real.mul_rpow (by norm_num) (by linarith)]
      gcongr
      linarith
    refine ((hlog.trans hshift).mul (isBigO_refl (fun x : ℝ ↦ x⁻¹) atTop)).congr'
      (Eventually.of_forall fun x ↦ div_eq_mul_inv _ _) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg_one, ← Real.rpow_add hx, ← Real.rpow_neg hx.le]
    norm_num
  have hlog := hφ.comp_tendsto (tendsto_norm_cobounded_atTop (E := ℂ))
  refine ((isBigO_liTestFunction n).norm_left.trans hinv).add
    ((IsBigO.trans ?_ hlog).const_mul_left _)
  -- Away from the unit disc, `max 1 ‖s‖⁻¹ = 1` and `|Im s| ≤ ‖s‖`.
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with s hs
  have h0 : 0 < ‖s‖ := zero_lt_one.trans_le hs
  have hL : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hlog_le : Real.log (|s.im| + 3) ≤ Real.log (‖s‖ + 3) :=
    Real.log_le_log (by positivity) (by linarith [abs_im_le_norm s])
  rw [max_eq_left (inv_le_one_of_one_le₀ hs), one_pow, mul_one, one_mul, Function.comp_apply,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity [hL.trans hlog_le])]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hL hlog_le _) h0.le

private theorem summable_zetaZeroMult_mul_kernelMajorant_sq (c : ℝ) (n : ℕ) :
    Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * kernelMajorant c n ρ ^ 2 := by
  have h := (isBigO_kernelMajorant c n).pow 2
  simpa only [nsmul_eq_mul] using summable_zetaZeroMult_smul_of_isBigO_rpow
    (by norm_num : (1 : ℝ) < 3 / 2) (h.congr_right fun s ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num)

/-- **Weil's form at the truncated Li kernels.** As `ε → 0+`, Weil's form
`W(g_{n, ε}, g_{k, ε})` at the truncated Li kernels `g_{n, ε} = (Ioi ε).indicator gₙ` tends to
`λₙ + λₖ - λ_|n - k|`, where `λₙ = liCoeff n`. -/
theorem tendsto_weilForm_indicator_Ioi_liKernel (n k : ℕ) :
    Tendsto (fun ε : ℝ ↦
        weilForm ((Ioi ε).indicator (liKernel n)) ((Ioi ε).indicator (liKernel k)))
      (𝓝[>] 0) (𝓝 ((liCoeff n : ℂ) + liCoeff k - liCoeff (max n k - min n k))) := by
  obtain ⟨c, hc, hzero⟩ := exists_div_log_le_re_of_zetaZeroMult_ne_zero
  have hrefl (ρ : ℂ) : (1 - conj ρ).re = 1 - ρ.re ∧ |(1 - conj ρ).im| = |ρ.im| := by simp
  rw [← tsum_zetaZeroMult_mul_liTestFunction_mul_conj]
  simp only [weilForm_def]
  -- Dominate each term by `m_ρ (B n ρ ^ 2 + B k (1 - conj ρ) ^ 2)`, where `B` is the majorant.
  refine tendsto_tsum_of_dominated_convergence (bound := fun ρ ↦ (zetaZeroMult ρ : ℝ) *
      (kernelMajorant c n ρ ^ 2 + kernelMajorant c k (1 - conj ρ) ^ 2))
    ?_ (fun ρ ↦ ?_) ?_
  · -- The reflection `ρ ↦ 1 - conj ρ` preserves multiplicities, so both pieces are summable.
    let e : ℂ ≃ ℂ := ⟨fun ρ ↦ 1 - conj ρ, fun ρ ↦ 1 - conj ρ, fun ρ ↦ by simp, fun ρ ↦ by simp⟩
    have hk : Summable fun ρ : ℂ ↦ (zetaZeroMult ρ : ℝ) * kernelMajorant c k (1 - conj ρ) ^ 2 :=
      (e.summable_iff.mpr (summable_zetaZeroMult_mul_kernelMajorant_sq c k)).congr
        fun ρ ↦ by simp only [e, Equiv.coe_fn_mk, Function.comp_apply, zetaZeroMult_one_sub_conj]
    simpa only [mul_add] using (summable_zetaZeroMult_mul_kernelMajorant_sq c n).add hk
  · rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
    · simp [hm]
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have h1' : 0 < (1 - conj ρ).re := by rw [(hrefl ρ).1]; linarith
    exact ((tendsto_mellin_indicator_Ioi_liKernel n h0).mul ((continuous_conj.tendsto _).comp
      (tendsto_mellin_indicator_Ioi_liKernel k h1'))).const_mul _
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε ρ
    rcases eq_or_ne (zetaZeroMult ρ) 0 with hm | hm
    · simp [hm]
    obtain ⟨hlo, hhi⟩ := hzero ρ hm
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_zetaZeroMult_ne_zero hm
    have hn := norm_mellin_indicator_Ioi_liKernel_le_kernelMajorant n hc hε.1 hε.2 hlo h1.le
    have hk := norm_mellin_indicator_Ioi_liKernel_le_kernelMajorant k hc hε.1 hε.2
      (s := 1 - conj ρ) (by rw [(hrefl ρ).1, (hrefl ρ).2]; linarith)
      (by rw [(hrefl ρ).1]; linarith)
    have hBn := kernelMajorant_nonneg hc n ρ
    have hBk := kernelMajorant_nonneg hc k (1 - conj ρ)
    rw [norm_mul, norm_mul, norm_conj, Complex.norm_natCast]
    gcongr
    nlinarith [mul_le_mul hn hk (norm_nonneg _) hBn, two_mul_le_add_sq (kernelMajorant c n ρ)
      (kernelMajorant c k (1 - conj ρ)), mul_nonneg hBn hBk]

/-- As `ε → 0+`, the diagonal value `W(g_{n, ε}, g_{n, ε})` of Weil's form at the truncated Li
kernel `g_{n, ε} = (Ioi ε).indicator gₙ` tends to `2 λₙ`, where `λₙ = liCoeff n`. -/
theorem tendsto_weilForm_indicator_Ioi_liKernel_self (n : ℕ) :
    Tendsto (fun ε : ℝ ↦
        weilForm ((Ioi ε).indicator (liKernel n)) ((Ioi ε).indicator (liKernel n)))
      (𝓝[>] 0) (𝓝 (2 * liCoeff n : ℂ)) := by
  simpa [two_mul] using tendsto_weilForm_indicator_Ioi_liKernel n n

/-- If the Li coefficient `λₙ = liCoeff n` is negative, then Weil's form is negative at the
truncated Li kernel `g_{n, ε} = (Ioi ε).indicator gₙ` for all small `ε > 0`:
`Re W(g_{n, ε}, g_{n, ε}) < 0`. -/
theorem eventually_re_weilForm_indicator_Ioi_liKernel_self_neg {n : ℕ} (hn : liCoeff n < 0) :
    ∀ᶠ ε in 𝓝[>] 0,
      (weilForm ((Ioi ε).indicator (liKernel n)) ((Ioi ε).indicator (liKernel n))).re < 0 := by
  refine ((continuous_re.tendsto _).comp (tendsto_weilForm_indicator_Ioi_liKernel_self n))
    |>.eventually_lt_const ?_
  simpa using mul_neg_of_pos_of_neg two_pos hn

end TauCeti.LFunctions
