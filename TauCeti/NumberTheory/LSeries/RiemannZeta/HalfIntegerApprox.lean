/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.RiemannZeta.DirichletCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.MellinTransform.Sawtooth
import TauCeti.NumberTheory.LSeries.RiemannZeta.EulerMaclaurin

/-!
# Approximation of the Riemann zeta function at a half-integer cutoff

Passing to the upper limit `b = (N + M) + 1 / 2 → ∞` in the finite half-integer Dirichlet-sum
estimate (`TauCeti.norm_dirichletSum_sub_cutoffApprox_le`) against the first-order Euler–Maclaurin
continuation (`TauCeti.riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half`) gives the
half-integer approximation of `ζ(s)` for `Re s > 0`, `s ≠ 1`, and a half-integer
`a = N + 1 / 2 > |Im s| / (2π)`:

`ζ(s) = ∑_{1 ≤ n ≤ N} n^(-s) + a^(1 - s) / (s - 1) - c_ϑ a^(-s) + O*(C_{σ,ϑ} a^(-σ - 1))`,

where `ϑ = Im s / (2πa)`, `c_ϑ = (i / 2) (1 / sin (πϑ) - 1 / (πϑ))` (`c_0 = 0`), and
`C_{σ,ϑ} = (σ / 2) (1 / sin² (πϑ) - 1 / (πϑ)²) + (|ϑ| / (2π²)) (1 / (1 - |ϑ|)³ + 2 ζ(3) - 1)`
(`C_{σ,0} = σ / 6`). Holding `Im s` fixed while letting `Re s → 0⁺` extends the bound to the
vertical line `Re s = 0` (`s ≠ 1`) by continuity.

## Main results

* `TauCeti.norm_riemannZeta_sub_halfIntegerApprox_le`: the half-integer approximation of
  `riemannZeta s` for `0 ≤ s.re`, `s ≠ 1`, `|s.im| / (2 * π) < N + 1 / 2`, written with
  `TauCeti.dirichletCutoffCorrection` and `TauCeti.dirichletCutoffErrorConstant`.
* `TauCeti.riemannZeta_eq_partialSum_halfInteger`: the explicit form with secondary term
  `-c_ϑ a^(-s)` and remainder `C_{σ,ϑ} / a^(σ + 1)`.
* `TauCeti.norm_riemannZeta_sub_partialSum_halfInteger_of_real`: the real-axis specialization
  (`0 ≤ σ`, `σ ≠ 1`), where `c_0 = 0` and `C_{σ,0} = σ / 6`.

## References

* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`proposition_dadaro`][PNT-half-integer] (with its `b → ∞` and `Re s = 0` helpers in
  [`IEANTN/ZetaAppendix.lean`][PNT-half-integer-steps]). The limit argument and continuity
  extension are adapted to Tau Ceti's own Euler–Maclaurin and finite-cutoff lemmas.

[PNT-half-integer]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L5770-L5790
[PNT-half-integer-steps]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L5130-L5769
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Topology

namespace TauCeti

private theorem halfInteger_eq_sub_decomp {s : ℂ} (hσ : 0 < s.re) (hs₁ : s ≠ 1) (N M : ℕ) :
    let a : ℝ := (N : ℝ) + 1 / 2
    let b : ℝ := ((N + M : ℕ) : ℝ) + 1 / 2
    riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a) =
      ((∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s)) -
        (((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) +
          (dirichletCutoffCorrection s a - dirichletCutoffCorrection s b))) -
        dirichletCutoffCorrection s b -
        s * ∫ x in Set.Ioi b, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  dsimp only
  have hζ := riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half (N + M) hσ hs₁
  set a : ℝ := (N : ℝ) + 1 / 2
  set b : ℝ := ((N + M : ℕ) : ℝ) + 1 / 2
  have hfa : ⌊a⌋₊ = N :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  have hfb : ⌊b⌋₊ = N + M :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩
  have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_add_one_left_eq_Ioc 0 n
  have hsum : ∑ n ∈ Finset.Icc 1 (N + M), (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + ∑ n ∈ Finset.Ioc N (N + M), (n : ℂ) ^ (-s) := by
    rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le N) (Nat.le_add_right N M)]
  have hbcast : ((N + M : ℕ) : ℂ) + 1 / 2 = (b : ℂ) := by simp [b]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.symm
  rw [hζ, hsum, hfa, hfb, hbcast]
  field_simp [hs1, h1s]
  ring

private theorem norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos {s : ℂ} (hσ : 0 < s.re)
    (hs₁ : s ≠ 1) (N : ℕ) (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    let a : ℝ := (N : ℝ) + 1 / 2
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a)‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  dsimp only
  set a : ℝ := (N : ℝ) + 1 / 2
  set C : ℝ := a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a)
  set b : ℕ → ℝ := fun M ↦ ((N + M : ℕ) : ℝ) + 1 / 2
  have ha' : |s.im / (2 * Real.pi)| < a := by
    rwa [abs_div, abs_of_pos Real.two_pi_pos]
  have hb_atTop : Tendsto b atTop atTop := by
    have h : Tendsto (fun M : ℕ ↦ (N : ℝ) + (M : ℝ) + 1 / 2) atTop atTop :=
      (tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    exact h.congr fun M ↦ by simp [b]
  have hcorr : Tendsto (fun M : ℕ ↦ ‖dirichletCutoffCorrection s (b M)‖) atTop (𝓝 0) := by
    have h := (tendsto_dirichletCutoffCorrection_atTop (by linarith)).norm.comp hb_atTop
    simpa only [Function.comp_def, norm_zero] using h
  have htail : Tendsto (fun M : ℕ ↦ ‖s‖ * ((b M) ^ (-s.re) / (2 * s.re))) atTop (𝓝 0) := by
    have h := (((tendsto_rpow_neg_atTop hσ).comp hb_atTop).div_const (2 * s.re)).const_mul ‖s‖
    simpa using h
  have hrhs : Tendsto (fun M : ℕ ↦ C + ‖dirichletCutoffCorrection s (b M)‖ +
      ‖s‖ * ((b M) ^ (-s.re) / (2 * s.re))) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds.add hcorr).add htail
  refine ge_of_tendsto hrhs (Eventually.of_forall fun M ↦ ?_)
  have hab : a ≤ b M := by simp only [a, b, Nat.cast_add]; linarith
  have hb0 : 0 < b M := by dsimp only [b]; positivity
  have hfin := norm_dirichletSum_sub_cutoffApprox_le hσ.le hs₁ hab
    ⟨N, by simp [a]⟩ ⟨N + M, by simp [b]⟩ ha'
  have hint := norm_integral_sawtooth_mul_cpow_le hb0 hσ
  rw [halfInteger_eq_sub_decomp hσ hs₁ N M]
  calc _ ≤ ‖((∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b M⌋₊, (n : ℂ) ^ (-s)) -
        (((b M : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) +
          (dirichletCutoffCorrection s a - dirichletCutoffCorrection s (b M)))) -
        dirichletCutoffCorrection s (b M)‖ +
        ‖s * ∫ x in Set.Ioi (b M), (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
          norm_sub_le _ _
    _ ≤ (‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b M⌋₊, (n : ℂ) ^ (-s)) -
        (((b M : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) +
          (dirichletCutoffCorrection s a - dirichletCutoffCorrection s (b M)))‖ +
        ‖dirichletCutoffCorrection s (b M)‖) +
        ‖s‖ * ‖∫ x in Set.Ioi (b M),
          (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ := by
          rw [norm_mul]
          gcongr
          exact norm_sub_le _ _
    _ ≤ C + ‖dirichletCutoffCorrection s (b M)‖ + ‖s‖ * ((b M) ^ (-s.re) / (2 * s.re)) := by
          gcongr

private theorem tendsto_halfIntegerApprox_fixed_im {s : ℂ} (hs₁ : s ≠ 1) (N : ℕ)
    {seq : ℕ → ℂ} (hseq : Tendsto seq atTop (𝓝 s)) (him : ∀ k, (seq k).im = s.im) :
    let a : ℝ := (N : ℝ) + 1 / 2
    Tendsto (fun k : ℕ ↦ ‖riemannZeta (seq k) - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-seq k) +
        (a : ℂ) ^ (1 - seq k) / (seq k - 1) + dirichletCutoffCorrection (seq k) a)‖) atTop
      (𝓝 ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a)‖) := by
  dsimp only
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hζ : Tendsto (fun k ↦ riemannZeta (seq k)) atTop (𝓝 (riemannZeta s)) :=
    (differentiableAt_riemannZeta hs₁).continuousAt.tendsto.comp hseq
  have hsum : Tendsto (fun k ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-seq k)) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))) :=
    tendsto_finsetSum _ fun n hn ↦
      (continuousAt_const_cpow
        (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1]))).tendsto.comp hseq.neg
  have hpole : Tendsto (fun k ↦ (a : ℂ) ^ (1 - seq k) / (seq k - 1)) atTop
      (𝓝 ((a : ℂ) ^ (1 - s) / (s - 1))) :=
    ((continuousAt_const_cpow ha0).tendsto.comp (tendsto_const_nhds.sub hseq)).div
      (hseq.sub tendsto_const_nhds) (sub_ne_zero.mpr hs₁)
  have hcorr : Tendsto (fun k ↦ dirichletCutoffCorrection (seq k) a) atTop
      (𝓝 (dirichletCutoffCorrection s a)) := by
    let c : ℂ := -(I / 2 * ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * a))) -
      1 / (Real.pi * (s.im / (2 * Real.pi * a))) : ℝ) : ℂ))
    have h : Tendsto (fun k ↦ c * (a : ℂ) ^ (-seq k)) atTop (𝓝 (c * (a : ℂ) ^ (-s))) :=
      ((continuousAt_const_cpow ha0).tendsto.comp hseq.neg).const_mul c
    rw [dirichletCutoffCorrection_eq_neg_mul_cpow]
    exact h.congr fun k ↦ by rw [dirichletCutoffCorrection_eq_neg_mul_cpow, him k]
  exact (hζ.sub ((hsum.add hpole).add hcorr)).norm

private theorem norm_riemannZeta_sub_halfIntegerApprox_le_of_re_eq_zero {s : ℂ} (h0 : 0 = s.re)
    (N : ℕ) (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    let a : ℝ := (N : ℝ) + 1 / 2
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a)‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  dsimp only
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : 0 < a := by positivity
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at h0
  set seq : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ) + (s.im : ℂ) * I
  have hre : ∀ k, (seq k).re = 1 / ((k : ℝ) + 2) := fun k ↦ by
    simp only [seq, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
  have him : ∀ k, (seq k).im = s.im := fun k ↦ by
    simp only [seq, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
  have hre0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
  have hre_tendsto : Tendsto (fun k : ℕ ↦ (seq k).re) atTop (𝓝 s.re) := by
    simpa only [hre, ← h0] using hre0
  have hseq : Tendsto seq atTop (𝓝 s) := by
    have hs_eq : ((0 : ℝ) : ℂ) + (s.im : ℂ) * I = s := Complex.ext (by simp [← h0]) (by simp)
    have h : Tendsto seq atTop (𝓝 (((0 : ℝ) : ℂ) + (s.im : ℂ) * I)) :=
      ((continuous_ofReal.tendsto 0).comp hre0).add tendsto_const_nhds
    rwa [hs_eq] at h
  have hrhs : Tendsto (fun k : ℕ ↦ a ^ (-(seq k).re - 1) *
      dirichletCutoffErrorConstant (seq k).re (s.im / (2 * Real.pi) / a)) atTop
      (𝓝 (a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a))) := by
    have hpow : Tendsto (fun k : ℕ ↦ a ^ (-(seq k).re - 1)) atTop (𝓝 (a ^ (-s.re - 1))) :=
      ((continuousAt_const_rpow ha0.ne').tendsto).comp (hre_tendsto.neg.sub tendsto_const_nhds)
    have hconst : Continuous (fun σ : ℝ ↦
        dirichletCutoffErrorConstant σ (s.im / (2 * Real.pi) / a)) := by
      simp_rw [dirichletCutoffErrorConstant_def]
      split_ifs <;> fun_prop
    exact hpow.mul (hconst.continuousAt.tendsto.comp hre_tendsto)
  refine le_of_tendsto_of_tendsto' (tendsto_halfIntegerApprox_fixed_im hs₁ N hseq him) hrhs
    fun k ↦ ?_
  have hk_ne : seq k ≠ 1 := fun h ↦ by
    have h1 : (seq k).re = 1 := by simpa using congrArg Complex.re h
    rw [hre k, div_eq_iff (by positivity : (k : ℝ) + 2 ≠ 0)] at h1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbound := norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos
    (by rw [hre k]; positivity) hk_ne N (by rw [him k]; exact ha)
  dsimp only at hbound
  rwa [him k] at hbound

/-- **Approximation of `ζ` at a half-integer cutoff** (in terms of
`TauCeti.dirichletCutoffCorrection` and `TauCeti.dirichletCutoffErrorConstant`). For `s` with
`0 ≤ s.re`, `s ≠ 1`, and a half-integer `a = N + 1 / 2 > |s.im| / (2π)`:
`‖ζ(s) - (∑_{1 ≤ n ≤ N} n^(-s) + a^(1 - s) / (s - 1) + dirichletCutoffCorrection s a)‖ ≤`
`a^(-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2π) / a)`. -/
theorem norm_riemannZeta_sub_halfIntegerApprox_le {s : ℂ} (hσ : 0 ≤ s.re) (hs₁ : s ≠ 1) (N : ℕ)
    (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    let a : ℝ := (N : ℝ) + 1 / 2
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a)‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  rcases hσ.eq_or_lt with h0 | hpos
  · exact norm_riemannZeta_sub_halfIntegerApprox_le_of_re_eq_zero h0 N ha
  · exact norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos hpos hs₁ N ha

/-- **The approximation of `ζ` by a partial sum at a half-integer.** For `s = σ + iτ` with
`0 ≤ σ`, `s ≠ 1`, and a half-integer `a = N + 1 / 2 > |τ| / (2π)`, setting `ϑ = τ / (2πa)`:
`ζ(s) = ∑_{1 ≤ n ≤ N} n^(-s) + a^(1 - s) / (s - 1) - c_ϑ a^(-s) + O*(C_{σ,ϑ} / a^(σ + 1))`,
where `c_ϑ = (i / 2) (1 / sin (πϑ) - 1 / (πϑ))` and
`C_{σ,ϑ} = (σ / 2) (1 / sin² (πϑ) - 1 / (πϑ)²) + (|ϑ| / (2π²)) (1 / (1 - |ϑ|)³ + 2 ζ(3) - 1)`
for `ϑ ≠ 0`, and `c_0 = 0`, `C_{σ,0} = σ / 6`. -/
theorem riemannZeta_eq_partialSum_halfInteger {s : ℂ} (hσ : 0 ≤ s.re) (hs₁ : s ≠ 1) (N : ℕ)
    (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    let a : ℝ := (N : ℝ) + 1 / 2
    let ϑ : ℝ := s.im / (2 * Real.pi * a)
    let c : ℂ := if ϑ = 0 then 0 else
      I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ)
    let C : ℝ := if ϑ = 0 then s.re / 6 else
      s.re / 2 * (1 / Real.sin (Real.pi * ϑ) ^ 2 - 1 / (Real.pi * ϑ) ^ 2) +
        |ϑ| / (2 * Real.pi ^ 2) * (1 / (1 - |ϑ|) ^ 3 + 2 * (riemannZeta 3).re - 1)
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) -
        c * (a : ℂ) ^ (-s))‖ ≤ C / a ^ (s.re + 1) := by
  dsimp only
  have hbound := norm_riemannZeta_sub_halfIntegerApprox_le hσ hs₁ N ha
  dsimp only at hbound
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : 0 < a := by positivity
  have hc : (if s.im / (2 * Real.pi * a) = 0 then (0 : ℂ) else
      I / 2 * ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * a))) -
        1 / (Real.pi * (s.im / (2 * Real.pi * a))) : ℝ) : ℂ)) * (a : ℂ) ^ (-s) =
      -dirichletCutoffCorrection s a := by
    rw [dirichletCutoffCorrection_eq_neg_mul_cpow, neg_mul, neg_neg]
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [hc, sub_neg_eq_add]
  rw [div_div, dirichletCutoffErrorConstant_def] at hbound
  refine hbound.trans_eq ?_
  rw [← neg_add', Real.rpow_neg ha0.le, inv_mul_eq_div]
  congr 1
  split_ifs <;> ring

/-- The real-axis specialization of `TauCeti.riemannZeta_eq_partialSum_halfInteger`: for real
`0 ≤ σ`, `σ ≠ 1`, and any natural cutoff `N`, the cosecant correction vanishes and the remainder
constant reduces to `σ / 6`. -/
theorem norm_riemannZeta_sub_partialSum_halfInteger_of_real {σ : ℝ} (hσ : 0 ≤ σ) (hσ₁ : σ ≠ 1)
    (N : ℕ) :
    let a : ℝ := (N : ℝ) + 1 / 2
    ‖riemannZeta (σ : ℂ) - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(σ : ℂ)) +
        (a : ℂ) ^ (1 - (σ : ℂ)) / ((σ : ℂ) - 1))‖ ≤ σ / 6 / a ^ (σ + 1) := by
  have h := riemannZeta_eq_partialSum_halfInteger (s := (σ : ℂ)) (by simpa using hσ)
    (by exact_mod_cast hσ₁) N (by simp only [ofReal_im, abs_zero, zero_div]; positivity)
  simpa using h

end TauCeti
