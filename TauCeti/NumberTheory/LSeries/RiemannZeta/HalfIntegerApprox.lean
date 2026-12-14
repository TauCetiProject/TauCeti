/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LSeries.RiemannZeta.DirichletCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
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

* `TauCeti.norm_dirichletCutoffCorrection_le`: for `|s.im| ≤ 2 * x`,
  `‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1)`.
* `TauCeti.tendsto_dirichletCutoffCorrection_atTop`: for `-1 < s.re`,
  `dirichletCutoffCorrection s x → 0` as `x → ∞`.
* `TauCeti.norm_riemannZeta_sub_halfIntegerApprox_le`: the half-integer approximation of
  `riemannZeta s` for `0 ≤ s.re`, `s ≠ 1`, `|s.im| / (2 * π) < N + 1 / 2`, written with
  `TauCeti.dirichletCutoffCorrection` and `TauCeti.dirichletCutoffErrorConstant`.
* `TauCeti.riemannZeta_eq_partialSum_halfInteger`: the explicit form matching the
  `ExplicitZetaBounds` §4.5c target statement.
* `TauCeti.norm_riemannZeta_sub_partialSum_halfInteger_of_real`: the real-axis specialization
  (`0 ≤ σ`, `σ ≠ 1`), where `c_0 = 0` and `C_{σ,0} = σ / 6`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real
open scoped Topology

namespace TauCeti

private theorem abs_one_div_sin_sub_one_div_le {u : ℝ} (hu0 : u ≠ 0) (hu1 : |u| ≤ 1) :
    |1 / Real.sin u - 1 / u| ≤ |u| / 5 := by
  have hpos : ∀ {v : ℝ}, 0 < v → v ≤ 1 → |1 / Real.sin v - 1 / v| ≤ v / 5 := by
    intro v hv0 hv1
    have hlt : Real.sin v < v := Real.sin_lt hv0
    have hgt : v - v ^ 3 / 6 < Real.sin v := Real.sin_gt_sub_cube hv0
    have hv3 : v ^ 3 ≤ v := by nlinarith [sq_nonneg v]
    have hlow : 5 / 6 * v < Real.sin v := by linarith
    have hsin0 : 0 < Real.sin v := lt_trans (by positivity) hlow
    have hdiff : 0 < 1 / Real.sin v - 1 / v := by
      rw [sub_pos, one_div_lt_one_div hv0 hsin0]
      exact hlt
    have hsub : 1 / Real.sin v - 1 / v = (v - Real.sin v) / (Real.sin v * v) := by
      field_simp [hsin0.ne', hv0.ne']
    rw [abs_of_pos hdiff, hsub, div_le_iff₀ (mul_pos hsin0 hv0)]
    nlinarith [sq_nonneg v]
  rcases hu0.lt_or_gt with hlt | hgt
  · have h := hpos (neg_pos.mpr hlt) (by simpa [abs_of_neg hlt] using hu1)
    have heq : 1 / Real.sin (-u) - 1 / (-u) = -(1 / Real.sin u - 1 / u) := by
      rw [Real.sin_neg]
      ring
    rw [heq, abs_neg] at h
    simpa [abs_of_neg hlt] using h
  · simpa [abs_of_pos hgt] using hpos hgt (by simpa [abs_of_pos hgt] using hu1)

/-- For `|s.im| ≤ 2 * x`, the cosecant boundary correction decays as
`‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1)`. -/
theorem norm_dirichletCutoffCorrection_le {s : ℂ} {x : ℝ} (hix : |s.im| ≤ 2 * x) :
    ‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1) := by
  rcases eq_or_ne s.im 0 with him | him
  · simp [him]
  have hx : 0 < x := by
    have : 0 < |s.im| := abs_pos.mpr him
    linarith
  let u : ℝ := s.im / (2 * x)
  have hu0 : u ≠ 0 := div_ne_zero him (by positivity)
  have hu1 : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x), div_le_one (by positivity)]
    exact hix
  have hπt : (Real.pi : ℂ) * ((s.im / (2 * Real.pi) / x : ℝ) : ℂ) = (u : ℂ) := by
    rw [← ofReal_mul]
    congr 1
    dsimp only [u]
    field_simp [Real.pi_ne_zero, hx.ne']
  have hfac : 1 / Complex.sin ((Real.pi : ℂ) * ((s.im / (2 * Real.pi) / x : ℝ) : ℂ)) -
      1 / ((Real.pi : ℂ) * ((s.im / (2 * Real.pi) / x : ℝ) : ℂ)) =
      ((1 / Real.sin u - 1 / u : ℝ) : ℂ) := by
    rw [hπt, ← ofReal_sin]
    push_cast
    rfl
  rw [dirichletCutoffCorrection_def]
  dsimp only
  rw [hfac, norm_mul, norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, norm_real,
    Real.norm_eq_abs, norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsub : x ^ (-s.re - 1) = x ^ (-s.re) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  calc x ^ (-s.re) / 2 * |1 / Real.sin u - 1 / u|
      ≤ x ^ (-s.re) / 2 * (|u| / 5) := by
        gcongr
        exact abs_one_div_sin_sub_one_div_le hu0 hu1
    _ = |s.im| / 20 * (x ^ (-s.re) * x⁻¹) := by
        dsimp only [u]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x)]
        field_simp [hx.ne']
        ring
    _ = |s.im| / 20 * x ^ (-s.re - 1) := by rw [hsub]

/-- When `-1 < s.re`, the cosecant boundary correction vanishes as the cutoff tends to `+∞`. -/
theorem tendsto_dirichletCutoffCorrection_atTop {s : ℂ} (hσ : -1 < s.re) :
    Tendsto (dirichletCutoffCorrection s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun x : ℝ ↦ |s.im| / 20 * x ^ (-s.re - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).const_mul (|s.im| / 20)
    rw [mul_zero] at h
    exact h.congr fun x ↦ by congr 2; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
  filter_upwards [eventually_ge_atTop (|s.im| / 2)] with x hix
  exact norm_dirichletCutoffCorrection_le (by linarith)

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
  have hζ := riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half (N + M) hσ hs₁
  have hb_def : ((N + M : ℕ) : ℝ) + 1 / 2 = b := rfl
  have hbcast : ((N + M : ℕ) : ℂ) + 1 / 2 = (b : ℂ) := by simp [b]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.symm
  rw [hb_def] at hζ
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
      (𝓝 (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))) := by
    have hstep : ∀ S : Finset ℕ, (∀ n ∈ S, (n : ℂ) ≠ 0) →
        Tendsto (fun k ↦ ∑ n ∈ S, (n : ℂ) ^ (-seq k)) atTop (𝓝 (∑ n ∈ S, (n : ℂ) ^ (-s))) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert m S hm ih =>
        intro hne
        simp only [Finset.sum_insert hm]
        exact ((continuousAt_const_cpow (hne m (Finset.mem_insert_self m S))).tendsto.comp
          hseq.neg).add (ih fun n hn ↦ hne n (Finset.mem_insert_of_mem hn))
    exact hstep _ fun n hn ↦ Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hn).1])
  have hpole : Tendsto (fun k ↦ (a : ℂ) ^ (1 - seq k) / (seq k - 1)) atTop
      (𝓝 ((a : ℂ) ^ (1 - s) / (s - 1))) :=
    ((continuousAt_const_cpow ha0).tendsto.comp (tendsto_const_nhds.sub hseq)).div
      (hseq.sub tendsto_const_nhds) (sub_ne_zero.mpr hs₁)
  have hcorr : Tendsto (fun k ↦ dirichletCutoffCorrection (seq k) a) atTop
      (𝓝 (dirichletCutoffCorrection s a)) := by
    let fac : ℂ := 1 / Complex.sin ((Real.pi : ℂ) * ((s.im / (2 * Real.pi) / a : ℝ) : ℂ)) -
      1 / ((Real.pi : ℂ) * ((s.im / (2 * Real.pi) / a : ℝ) : ℂ))
    have h : Tendsto (fun k ↦ (a : ℂ) ^ (-seq k) / (2 * I) * fac) atTop
        (𝓝 ((a : ℂ) ^ (-s) / (2 * I) * fac)) :=
      (((continuousAt_const_cpow ha0).tendsto.comp hseq.neg).div_const _).mul_const fac
    rw [dirichletCutoffCorrection_def]
    dsimp only
    exact h.congr fun k ↦ by
      rw [dirichletCutoffCorrection_def]
      dsimp only
      rw [him k]
  exact (hζ.sub ((hsum.add hpole).add hcorr)).norm

private theorem norm_riemannZeta_sub_halfIntegerApprox_le_of_re_eq_zero {s : ℂ} (h0 : 0 = s.re)
    (hs₁ : s ≠ 1) (N : ℕ) (ha : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2) :
    let a : ℝ := (N : ℝ) + 1 / 2
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
        dirichletCutoffCorrection s a)‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  dsimp only
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : 0 < a := by positivity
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
    have h : Tendsto seq atTop (𝓝 (((0 : ℝ) : ℂ) + (s.im : ℂ) * I)) :=
      ((continuous_ofReal.tendsto 0).comp hre0).add tendsto_const_nhds
    rwa [show ((0 : ℝ) : ℂ) + (s.im : ℂ) * I = s from Complex.ext (by simp [← h0]) (by simp)] at h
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
  · exact norm_riemannZeta_sub_halfIntegerApprox_le_of_re_eq_zero h0 hs₁ N ha
  · exact norm_riemannZeta_sub_halfIntegerApprox_le_of_re_pos hpos hs₁ N ha

private theorem dirichletCutoffCorrection_eq_neg_mul {s : ℂ} {a : ℝ} (ha0 : 0 < a) :
    let ϑ : ℝ := s.im / (2 * Real.pi * a)
    dirichletCutoffCorrection s a = -(if ϑ = 0 then (0 : ℂ) else
      I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ)) * (a : ℂ) ^ (-s) := by
  dsimp only
  set ϑ : ℝ := s.im / (2 * Real.pi * a)
  have hϑ : s.im / (2 * Real.pi) / a = ϑ := by dsimp only [ϑ]; rw [div_div]
  split_ifs with h0
  · have him : s.im = 0 := (div_eq_zero_iff.mp h0).resolve_right (by positivity)
    simp [him]
  · rw [dirichletCutoffCorrection_def]
    dsimp only
    rw [hϑ, show Complex.sin ((Real.pi : ℂ) * (ϑ : ℂ)) = ((Real.sin (Real.pi * ϑ) : ℝ) : ℂ) by
      rw [← ofReal_mul, ← ofReal_sin]]
    have hdiv : (1 : ℂ) / (2 * I) = -(I / 2) := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
      ring_nf
      simp
    calc (a : ℂ) ^ (-s) / (2 * I) *
          (1 / ((Real.sin (Real.pi * ϑ) : ℝ) : ℂ) - 1 / ((Real.pi : ℂ) * (ϑ : ℂ)))
        = ((1 : ℂ) / (2 * I)) *
          ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ) * (a : ℂ) ^ (-s) := by
            push_cast
            ring
      _ = -(I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ)) *
          (a : ℂ) ^ (-s) := by
            rw [hdiv]
            ring

/-- **The approximation of `ζ` by a partial sum at a half-integer** (`ExplicitZetaBounds` §4.5c).
For `s = σ + iτ` with `0 ≤ σ`, `s ≠ 1`, and a half-integer `a = N + 1 / 2 > |τ| / (2π)`, setting
`ϑ = τ / (2πa)`:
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
  set a : ℝ := (N : ℝ) + 1 / 2
  have ha0 : 0 < a := by positivity
  have hbound := norm_riemannZeta_sub_halfIntegerApprox_le hσ hs₁ N ha
  dsimp only at hbound
  change ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
      dirichletCutoffCorrection s a)‖ ≤
    a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) at hbound
  rw [div_div, dirichletCutoffErrorConstant_def, dirichletCutoffCorrection_eq_neg_mul ha0,
    neg_mul, ← sub_eq_add_neg] at hbound
  refine hbound.trans_eq ?_
  rw [show -s.re - 1 = -(s.re + 1) by ring, Real.rpow_neg ha0.le, inv_mul_eq_div]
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
