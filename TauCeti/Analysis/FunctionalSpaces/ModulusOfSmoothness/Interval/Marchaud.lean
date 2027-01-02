/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Interval
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Module
import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness.Marchaud
import TauCeti.Analysis.SumIntegralComparisons.Dyadic
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Marchaud's inequality on an interval

For the modulus of smoothness `ω_r(f, t)_{p,[a,b]}` on an interval (`TauCeti.intervalModulus`),
orders `k < r`, an exponent `p` and `ρ = min 1 p`, Marchaud's inequality bounds the modulus of
order `k` by an integral of the modulus of order `r` and the size of `f`:

`ω_k(f, t)_{p,[a,b]} ^ ρ ≤ C t ^ (k ρ) ((2 r / (b - a)) ^ (k ρ) ‖f‖_{Lᵖ[a,b]} ^ ρ +
  ∫_t^{b-a} (u ^ (-k) ω_r(f, u)_{p,[a,b]}) ^ ρ du / u)`,

with `C = 2 · 2 ^ (k ρ) (2 · 2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`, depending on `k`, `r` and `ρ`
only. The term in `‖f‖_{Lᵖ[a,b]}` cannot be dropped: a polynomial of degree less than `r` has
vanishing modulus of order `r` but not of order `k` when its degree is at least `k`. This is the
inequality that compares moduli of different orders on an interval, and hence Besov quasi-norms on
an interval built from them.

On the whole line the proof rests on the doubling bound
`ω_k(f, t) ^ ρ ≤ 2 ^ (-k ρ) ω_k(f, 2 t) ^ ρ + 2 ^ k ω_{k+1}(f, t) ^ ρ`. On `[a, b]` the difference
`Δ_{2h}^k f` is only defined on `[a, b - 2 k h]`, shorter than the interval `[a, b - k h]` of
`Δ_h^k f`, so the doubling bound cannot be applied to the modulus on `[a, b]` as it stands. We
therefore double on the fixed interval `[a, m]`, `m = (a + b) / 2`, where the doubled differences
remain defined as long as `2 k h ≤ (b - a) / 2`: the bound
`‖Δ_h^j g‖_{Lᵖ[a,c]} ^ ρ ≤ 2 ^ (-j ρ) ‖Δ_{2h}^j g‖_{Lᵖ[a,c]} ^ ρ +
2 ^ j ‖Δ_h^{j+1} g‖_{Lᵖ[a,c+jh]} ^ ρ` iterates without loss.
The other half `[m, b - k h]` is the reflection of `[a, m - k h]` under
`x ↦ a + b - k h - x`, which turns `Δ_h^k f` into `± Δ_h^k` of `f (a + b - ·)`, whose modulus on
`[a, b]` is that of `f`. The two halves cost a factor `2`, once, in the bound of `ω_k` by
`ω_{k+1}`; the induction on `r - k` is `TauCeti.le_mul_add_sum_of_le_mul_add_sum_succ`, shared with
the whole line, and comparing the dyadic sum with the integral gives the integral form.

## Main declarations

* `TauCeti.eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le_two_mul_add`: the doubling bound on a
  fixed interval.
* `TauCeti.intervalModulus_rpow_min_le_sum`: Marchaud's inequality in discrete form, with `N`
  dyadic steps from `t` as long as `2 ^ N t ≤ (b - a) / (2 r)`.
* `TauCeti.intervalModulus_rpow_min_le_lintegral_Ioc`: **Marchaud's inequality on an interval**.

## References

* R. A. DeVore, G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer, 1993,
  Chapter 2, §8.
* Yu. Kolomoitsev, S. Tikhonov, *Properties of moduli of smoothness in `L_p(ℝ^d)`*,
  J. Approx. Theory 257 (2020), Property 7 and Remark 2.
-/

public section

noncomputable section

open MeasureTheory Set
open Finset (range sum_range_succ)
open scoped ENNReal fwdDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}

/-- The inductive step of the doubling bound on an interval: by
`Δ_h = 2⁻¹ Δ_{2h} - 2⁻¹ Δ_h²` and the expansion of `Δ_{2h}^j` into `2 ^ j` translates of `Δ_h^j`,
`‖Δ_{2h}^j (Δ_h g)‖_{Lᵖ[a,c]} ^ ρ ≤ 2 ^ (-ρ) ‖Δ_{2h}^{j+1} g‖_{Lᵖ[a,c]} ^ ρ +
2 ^ (-ρ) 2 ^ j ‖Δ_h^{j+2} g‖_{Lᵖ[a,c+(j+1)h]} ^ ρ`. -/
private theorem eLpNorm_fwdDiff_iter_two_mul_fwdDiff_restrict_Icc_rpow_min_le (hp : p ≠ 0)
    (g : ℝ → F) {h : ℝ} (hh : 0 ≤ h) (a c : ℝ) (j : ℕ) :
    eLpNorm (Δ_[2 * h]^[j] (Δ_[h] g)) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal ≤
      (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal *
          eLpNorm (Δ_[2 * h]^[j + 1] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal +
        (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal * (2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p
          (volume.restrict (Icc a (c + (j + 1 : ℕ) * h))) ^ (min 1 p).toReal) := by
  set ρ := (min 1 p).toReal
  have hhalf : ‖(2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ ∧ ‖(-2⁻¹ : ℝ)‖ₑ ^ ρ = (2⁻¹ : ℝ≥0∞) ^ ρ := by
    simp [eNorm_eq_nnNorm, ENNReal.coe_inv]
  -- `Δ_h g = 2⁻¹ • Δ_{2h} g - 2⁻¹ • Δ_h (Δ_h g)`
  have hsplit : Δ_[h] g = (2⁻¹ : ℝ) • Δ_[2 * h] g + (-2⁻¹ : ℝ) • Δ_[h] (Δ_[h] g) := by
    ext x
    simp only [fwdDiff, two_mul, Pi.add_apply, Pi.smul_apply, ← add_assoc]
    module
  -- `Δ_{2h}^j` is a sum of `2 ^ j` translates of `Δ_h^j` by at most `j h`
  have hsecond : eLpNorm (Δ_[2 * h]^[j] (Δ_[h] (Δ_[h] g))) p (volume.restrict (Icc a c)) ^ ρ ≤
      2 ^ j * eLpNorm (Δ_[h]^[j + 1 + 1] g) p
        (volume.restrict (Icc a (c + (j + 1 : ℕ) * h))) ^ ρ := by
    rw [show 2 * h = 2 • h by rw [two_nsmul, two_mul]]
    refine (eLpNorm_fwdDiff_iter_nsmul_restrict_Icc_rpow_min_le hp _ hh a c 2 j).trans ?_
    simp only [Nat.cast_ofNat, Function.iterate_succ_apply]
    gcongr
    push_cast
    linarith
  rw [hsplit, fwdDiff_iter_add, fwdDiff_iter_const_smul, fwdDiff_iter_const_smul]
  refine (eLpNorm_add_rpow_min_le _ _).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, hhalf.1, hhalf.2,
    Function.iterate_succ_apply]
  gcongr

/-- **Doubling the step of a difference on an interval**: for `h ≥ 0` and `ρ = min 1 p`,
`‖Δ_h^j g‖_{Lᵖ[a,c]} ^ ρ ≤ 2 ^ (-j ρ) ‖Δ_{2h}^j g‖_{Lᵖ[a,c]} ^ ρ +
2 ^ j ‖Δ_h^{j+1} g‖_{Lᵖ[a,c+jh]} ^ ρ`. Unlike
`TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le_two_nsmul_add` on a whole group, the doubled difference
is measured on the same interval `[a, c]`, while the difference of order `j + 1` is measured on
the interval extended by `j h`. -/
theorem eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le_two_mul_add (g : ℝ → F) {h : ℝ}
    (hh : 0 ≤ h) (a c : ℝ) (j : ℕ) :
    eLpNorm (Δ_[h]^[j] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ j *
          eLpNorm (Δ_[2 * h]^[j] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal +
        2 ^ j * eLpNorm (Δ_[h]^[j + 1] g) p
          (volume.restrict (Icc a (c + j * h))) ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  set ρ := (min 1 p).toReal
  have ha : (2⁻¹ : ℝ≥0∞) ^ ρ ≤ 1 := ENNReal.rpow_le_one (by norm_num) ENNReal.toReal_nonneg
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    set X := eLpNorm (Δ_[h]^[j + 1 + 1] g) p (volume.restrict (Icc a (c + (j + 1 : ℕ) * h))) ^ ρ
    set Y := eLpNorm (Δ_[2 * h]^[j + 1] g) p (volume.restrict (Icc a c)) ^ ρ
    -- the difference of order `j + 2` from the induction hypothesis, on a larger interval
    have hmono : eLpNorm (Δ_[h]^[j + 1] (Δ_[h] g)) p (volume.restrict (Icc a (c + j * h))) ^ ρ ≤
        X := by
      simp only [X, Function.iterate_succ_apply]
      gcongr
      exact j.le_succ
    calc eLpNorm (Δ_[h]^[j + 1] g) p (volume.restrict (Icc a c)) ^ ρ
        ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j *
            eLpNorm (Δ_[2 * h]^[j] (Δ_[h] g)) p (volume.restrict (Icc a c)) ^ ρ + 2 ^ j * X := by
          simpa only [Function.iterate_succ_apply] using
            (ih (Δ_[h] g)).trans (add_le_add_right (mul_le_mul_right hmono _) _)
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ j * ((2⁻¹ : ℝ≥0∞) ^ ρ * Y + (2⁻¹ : ℝ≥0∞) ^ ρ * (2 ^ j * X)) +
            2 ^ j * X := by
          gcongr
          exact eLpNorm_fwdDiff_iter_two_mul_fwdDiff_restrict_Icc_rpow_min_le hp g hh a c j
      _ = ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * Y +
            (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j) * X := by
          ring
      _ ≤ ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * Y + 2 ^ (j + 1) * X := by
          gcongr
          calc ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j + 1) * 2 ^ j + 2 ^ j ≤ 1 * 2 ^ j + 2 ^ j := by
                gcongr
                exact pow_le_one₀ bot_le ha
            _ = 2 ^ (j + 1) := by ring

/-- The doubling bound on a fixed interval iterated `N` times:
`‖Δ_h^k g‖_{Lᵖ[a,c]} ^ ρ ≤ 2 ^ (-N k ρ) ‖Δ_{2^N h}^k g‖_{Lᵖ[a,c]} ^ ρ +
2 ^ k ∑_{j < N} 2 ^ (-j k ρ) ‖Δ_{2^j h}^{k+1} g‖_{Lᵖ[a, c + k 2^j h]} ^ ρ`. -/
private theorem eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le_sum (g : ℝ → F) {h : ℝ}
    (hh : 0 ≤ h) (a c : ℝ) (k N : ℕ) :
    eLpNorm (Δ_[h]^[k] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal ≤
      ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) *
          eLpNorm (Δ_[2 ^ N * h]^[k] g) p (volume.restrict (Icc a c)) ^ (min 1 p).toReal +
        2 ^ k * ∑ j ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (j * k) *
          eLpNorm (Δ_[2 ^ j * h]^[k + 1] g) p
            (volume.restrict (Icc a (c + k * (2 ^ j * h)))) ^ (min 1 p).toReal := by
  set ρ := (min 1 p).toReal
  set a' : ℝ≥0∞ := 2⁻¹ ^ ρ
  induction N with
  | zero => simp
  | succ N ih =>
    refine ih.trans ?_
    have hstep := eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le_two_mul_add (p := p) g
      (h := 2 ^ N * h) (by positivity) a c k
    rw [show (2 : ℝ) * (2 ^ N * h) = 2 ^ (N + 1) * h by ring] at hstep
    calc a' ^ (N * k) * eLpNorm (Δ_[2 ^ N * h]^[k] g) p (volume.restrict (Icc a c)) ^ ρ +
          2 ^ k * ∑ j ∈ range N, a' ^ (j * k) * eLpNorm (Δ_[2 ^ j * h]^[k + 1] g) p
            (volume.restrict (Icc a (c + k * (2 ^ j * h)))) ^ ρ
        ≤ a' ^ (N * k) * (a' ^ k * eLpNorm (Δ_[2 ^ (N + 1) * h]^[k] g) p
            (volume.restrict (Icc a c)) ^ ρ + 2 ^ k * eLpNorm (Δ_[2 ^ N * h]^[k + 1] g) p
              (volume.restrict (Icc a (c + k * (2 ^ N * h)))) ^ ρ) +
          2 ^ k * ∑ j ∈ range N, a' ^ (j * k) * eLpNorm (Δ_[2 ^ j * h]^[k + 1] g) p
            (volume.restrict (Icc a (c + k * (2 ^ j * h)))) ^ ρ := by
          gcongr
      _ = _ := by
          rw [sum_range_succ]
          ring

variable {a b : ℝ} (f : ℝ → F)

/-- The condition `2 ^ N t ≤ (b - a) / (2 r)` on the dyadic steps, for an order `k < r`, gives
the room `(2 k + 1) 2 ^ N t ≤ b - a` that the doubled differences of order `k` need. -/
private theorem two_mul_add_one_mul_le_of_le_div {k r : ℕ} (hkr : k < r) {s : ℝ} (hs : 0 ≤ s)
    (hsr : s ≤ (b - a) / (2 * r)) : (2 * k + 1) * s ≤ b - a := by
  have hr : (0 : ℝ) < 2 * r := by
    have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    linarith
  have hkr' : (2 * k + 1 : ℝ) ≤ 2 * r := by
    have : (k + 1 : ℝ) ≤ r := by exact_mod_cast hkr
    linarith
  calc (2 * k + 1) * s ≤ 2 * r * s := by gcongr
    _ ≤ b - a := by rwa [le_div_iff₀ hr, mul_comm] at hsr

/-- The doubling bound iterated on the left half `[a, (a + b) / 2]` of `[a, b]`, with the
differences of order `k + 1` bounded by the modulus on `[a, b]`; this needs
`(2 k + 1) 2 ^ N t ≤ b - a`. -/
private theorem eLpNorm_fwdDiff_iter_restrict_Icc_midpoint_rpow_min_le {k N : ℕ} {t h : ℝ}
    (hh : h ∈ Ioc 0 t) (hNt : (2 * k + 1) * (2 ^ N * t) ≤ b - a) :
    eLpNorm (Δ_[h]^[k] f) p (volume.restrict (Icc a ((a + b) / 2))) ^ (min 1 p).toReal ≤
      2 ^ k * (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) *
          eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal +
        ∑ j ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (j * k) *
          intervalModulus p (k + 1) a b f (2 ^ j * t) ^ (min 1 p).toReal) := by
  have h0 : 0 < h := hh.1
  have hN : (2 * k + 1) * (2 ^ N * h) ≤ b - a :=
    le_trans (by gcongr; exact hh.2) hNt
  refine (eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le_sum f hh.1.le a _ k N).trans ?_
  rw [mul_add, mul_left_comm]
  gcongr with j hj
  · -- the last difference of order `k` is bounded by `f`, as `(a + b) / 2 ≤ b - k 2 ^ N h`
    refine le_trans ?_ (eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le f
      (h := 2 ^ N * h) (by positivity) a b k)
    gcongr
    have : 0 ≤ (2 : ℝ) ^ N * h := by positivity
    nlinarith
  · -- the differences of order `k + 1` with step `2 ^ j h` live on `[a, b - (k + 1) 2 ^ j h]`
    refine le_trans ?_ (eLpNorm_fwdDiff_iter_le_intervalModulus (r := k + 1) (h := 2 ^ j * h)
      (t := 2 ^ j * t) ⟨by positivity, mul_le_mul_of_nonneg_left hh.2 (by positivity)⟩)
    refine eLpNorm_mono_measure _ (Measure.restrict_mono (Icc_subset_Icc le_rfl ?_) le_rfl)
    have h2j : (2 : ℝ) ^ j * 2 ≤ 2 ^ N := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hj)
    have : 0 ≤ (2 : ℝ) ^ j * h := by positivity
    have : (2 * k + 1) * (2 ^ j * h) * 2 ≤ b - a := by
      calc (2 * k + 1) * (2 ^ j * h) * 2 = ((2 * k + 1) * h) * (2 ^ j * 2) := by ring
        _ ≤ ((2 * k + 1) * h) * 2 ^ N := by gcongr
        _ = (2 * k + 1) * (2 ^ N * h) := by ring
        _ ≤ b - a := hN
    push_cast
    nlinarith

/-- The doubling bound on `[a, b]`, iterated `N` times and closed off by the bound of the modulus
by `f`: `ω_k(f, t) ^ ρ ≤ 2 · 2 ^ k (2 ^ (-N k ρ) ‖f‖ ^ ρ +
∑_{j < N} 2 ^ (-j k ρ) ω_{k+1}(f, 2^j t) ^ ρ)` for `k < r` and `2 ^ N t ≤ (b - a) / (2 r)`.
The left half of `[a, b - k h]` is treated directly and the right half by reflection. -/
private theorem intervalModulus_rpow_min_le_succ {k r : ℕ} (hkr : k < r) (N : ℕ) {t : ℝ}
    (hNt : 2 ^ N * t ≤ (b - a) / (2 * r)) :
    intervalModulus p k a b f t ^ (min 1 p).toReal ≤
      2 * 2 ^ k * (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) *
          eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal +
        ∑ j ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (j * k) *
          intervalModulus p (k + 1) a b f (2 ^ j * t) ^ (min 1 p).toReal) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [_root_.min_zero, ENNReal.toReal_zero, ENNReal.rpow_zero, mul_one, one_pow]
    calc (1 : ℝ≥0∞) = 1 * 1 * 1 := by ring
      _ ≤ 2 * 2 ^ k * (1 + ∑ j ∈ range N, 1) := by
        gcongr
        exacts [one_le_two, one_le_pow₀ one_le_two, le_self_add]
  rcases le_or_gt t 0 with ht | ht
  · rw [intervalModulus_of_nonpos ht, ENNReal.zero_rpow_of_pos (ENNReal.toReal_min_one_pos hp)]
    exact bot_le
  set ρ := (min 1 p).toReal
  set E := ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) * eLpNorm f p (volume.restrict (Icc a b)) ^ ρ +
    ∑ j ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (j * k) * intervalModulus p (k + 1) a b f (2 ^ j * t) ^ ρ
  have hNt' := two_mul_add_one_mul_le_of_le_div hkr (by positivity) hNt
  -- the reflection `f (a + b - ·)` has the same modulus and the same norm on `[a, b]`
  have hg : eLpNorm (fun x ↦ f (a + b - x)) p (volume.restrict (Icc a b)) =
      eLpNorm f p (volume.restrict (Icc a b)) := by
    simpa using eLpNorm_fwdDiff_iter_comp_sub_left_restrict_Icc (p := p) f (a + b) 0 0 a b
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  have hleft := eLpNorm_fwdDiff_iter_restrict_Icc_midpoint_rpow_min_le (p := p) f hh hNt'
  have hright := eLpNorm_fwdDiff_iter_restrict_Icc_midpoint_rpow_min_le (p := p)
    (fun x ↦ f (a + b - x)) hh hNt'
  simp only [intervalModulus_comp_sub_left, hg] at hright
  -- the right half `[(a + b) / 2, b - k h]` is the reflection of a part of the left half
  have hreflect : eLpNorm (Δ_[h]^[k] f) p (volume.restrict (Icc ((a + b) / 2) (b - k * h))) ≤
      eLpNorm (Δ_[h]^[k] fun x ↦ f (a + b - x)) p (volume.restrict (Icc a ((a + b) / 2))) := by
    rw [eLpNorm_fwdDiff_iter_comp_sub_left_restrict_Icc]
    have : 0 ≤ (k : ℝ) * h := by have := hh.1; positivity
    exact eLpNorm_mono_measure _
      (Measure.restrict_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl)
  calc eLpNorm (Δ_[h]^[k] f) p (volume.restrict (Icc a (b - k * h))) ^ ρ
      ≤ eLpNorm (Δ_[h]^[k] f) p
          (volume.restrict (Icc a ((a + b) / 2) ∪ Icc ((a + b) / 2) (b - k * h))) ^ ρ := by
        gcongr
        exact Icc_subset_Icc_union_Icc
    _ ≤ eLpNorm (Δ_[h]^[k] f) p (volume.restrict (Icc a ((a + b) / 2))) ^ ρ +
          eLpNorm (Δ_[h]^[k] f) p (volume.restrict (Icc ((a + b) / 2) (b - k * h))) ^ ρ :=
        eLpNorm_restrict_union_rpow_min_le _ _ _
    _ ≤ 2 ^ k * E + 2 ^ k * E :=
        add_le_add hleft ((ENNReal.rpow_le_rpow hreflect ENNReal.toReal_nonneg).trans hright)
    _ = 2 * 2 ^ k * E := by ring

/-- **Marchaud's inequality on an interval**, discrete form with a finite number of dyadic steps:
for orders `k < r` and `ρ = min 1 p`,
`ω_k(f, t)_{p,[a,b]} ^ ρ ≤ C (2 ^ (-N k ρ) ‖f‖_{Lᵖ[a,b]} ^ ρ +
∑_{m < N} 2 ^ (-m k ρ) ω_r(f, 2^m t)_{p,[a,b]} ^ ρ)` with
`C = (2 · 2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`, for every `N` with `2 ^ N t ≤ (b - a) / (2 r)`. -/
theorem intervalModulus_rpow_min_le_sum {k r : ℕ} (hkr : k < r) (N : ℕ) {t : ℝ}
    (hNt : 2 ^ N * t ≤ (b - a) / (2 * r)) :
    intervalModulus p k a b f t ^ (min 1 p).toReal ≤
      (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
        (((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (N * k) *
            eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal +
          ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal) ^ (m * k) *
            intervalModulus p r a b f (2 ^ m * t) ^ (min 1 p).toReal) :=
  le_mul_add_sum_of_le_mul_add_sum_succ
    (ω := fun k t ↦ intervalModulus p k a b f t ^ (min 1 p).toReal) one_le_two
    (fun _ hk N _ hNt ↦ intervalModulus_rpow_min_le_succ f hk N hNt) hkr N hNt

/-- For `T = (b - a) / (2 r)`, `((t / T) ^ k) ^ ρ = (t ^ k) ^ ρ ((2 r / (b - a)) ^ k) ^ ρ`. -/
private theorem ofReal_div_pow_rpow {t : ℝ} (ht : 0 ≤ t) (hab : a < b) (r k : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (ENNReal.ofReal (t / ((b - a) / (2 * r))) ^ k) ^ ρ =
      (ENNReal.ofReal t ^ k) ^ ρ * ((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ ρ := by
  rw [div_div_eq_mul_div, mul_div_assoc, ENNReal.ofReal_mul ht,
    ENNReal.ofReal_div_of_pos (sub_pos.2 hab), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_pow, ENNReal.mul_rpow_of_nonneg _ _ hρ]

/-- The case `0 < t ≤ (b - a) / (2 r)` of Marchaud's inequality on an interval: the discrete form
with `N` steps, `2 ^ N t ≤ (b - a) / (2 r) < 2 ^ (N + 1) t`, and the comparison of the dyadic sum
with the integral. -/
private theorem intervalModulus_rpow_min_le_lintegral_Ioc_of_le_div {k r : ℕ} (hkr : k < r)
    (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) (hab : a < b) (htT : t ≤ (b - a) / (2 * r)) :
    intervalModulus p k a b f t ^ (min 1 p).toReal ≤
      2 * (2 ^ k) ^ (min 1 p).toReal *
        (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
          (ENNReal.ofReal t ^ k) ^ (min 1 p).toReal *
            (((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ (min 1 p).toReal *
                eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal +
              ∫⁻ u in Ioc t (b - a), ((ENNReal.ofReal u)⁻¹ ^ k *
                intervalModulus p r a b f u) ^ (min 1 p).toReal / ENNReal.ofReal u) := by
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  set C := (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k)
  set X := (ENNReal.ofReal t ^ k) ^ ρ
  set Y := ((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ ρ
  set F := eLpNorm f p (volume.restrict (Icc a b)) ^ ρ
  set J := ∫⁻ u in Ioc t (b - a), ((ENNReal.ofReal u)⁻¹ ^ k *
    intervalModulus p r a b f u) ^ ρ / ENNReal.ofReal u
  have hr : (1 : ℝ) ≤ r := Nat.one_le_cast.2 (by omega)
  set T := (b - a) / (2 * r)
  have hT : 0 < T := div_pos (sub_pos.2 hab) (by positivity)
  obtain ⟨N, hN, hweight⟩ := exists_two_pow_mul_le_one_and_pow_le (div_pos ht hT)
    ((div_le_one hT).2 htT) k hρ.le
  rw [ofReal_div_pow_rpow ht.le hab r k hρ.le] at hweight
  have hNt : 2 ^ N * t ≤ T := by
    rwa [← mul_div_assoc, div_le_one hT] at hN
  have hTba : T ≤ b - a := div_le_self (sub_pos.2 hab).le (by linarith)
  calc intervalModulus p k a b f t ^ ρ
      ≤ C * (((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (N * k) * F + ∑ m ∈ range N, ((2⁻¹ : ℝ≥0∞) ^ ρ) ^ (m * k) *
          intervalModulus p r a b f (2 ^ m * t) ^ ρ) :=
        intervalModulus_rpow_min_le_sum f hkr N hNt
    _ ≤ C * ((2 ^ k) ^ ρ * (X * Y) * F + 2 * (2 ^ k) ^ ρ * X * J) := by
        gcongr
        refine ((intervalModulus_mono (p := p) (r := r) (a := a) (b := b) (f := f)
          ).sum_rpow_le_lintegral_Ioc k hρ.le ht N).trans ?_
        gcongr
        exact lintegral_mono_set (Ioc_subset_Ioc_right (hNt.trans hTba))
    _ ≤ C * (2 * (2 ^ k) ^ ρ * (X * Y) * F + 2 * (2 ^ k) ^ ρ * X * J) := by
        gcongr
        exact le_mul_of_one_le_left bot_le one_le_two
    _ = _ := by ring

omit [NormedSpace ℝ F] in
/-- The case `(b - a) / (2 r) < t` of Marchaud's inequality on an interval, where no dyadic step
is needed: `ω_k(f, t) ^ ρ ≤ 2 ^ k ‖f‖ ^ ρ`, and `(t / T) ^ (k ρ) ≥ 1` for `T = (b - a) / (2 r)`. -/
private theorem intervalModulus_rpow_min_le_mul_of_div_lt {k r : ℕ} (hkr : k < r) (hp : p ≠ 0)
    {t : ℝ} (hab : a < b) (htT : (b - a) / (2 * r) < t) :
    intervalModulus p k a b f t ^ (min 1 p).toReal ≤
      2 * (2 ^ k) ^ (min 1 p).toReal *
        (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
          (ENNReal.ofReal t ^ k) ^ (min 1 p).toReal *
            (((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ (min 1 p).toReal *
                eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal) := by
  set ρ := (min 1 p).toReal
  have hρ : 0 < ρ := ENNReal.toReal_min_one_pos hp
  have hone {x : ℝ≥0∞} (hx : 1 ≤ x) : 1 ≤ x ^ ρ := by
    simpa using ENNReal.rpow_le_rpow hx hρ.le
  have hT : 0 < (b - a) / (2 * r) := div_pos (sub_pos.2 hab) (by
    have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    positivity)
  have hXY : 1 ≤ (ENNReal.ofReal t ^ k) ^ ρ * ((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ ρ := by
    rw [← ofReal_div_pow_rpow (hT.trans htT).le hab r k hρ.le]
    exact hone (one_le_pow₀ (ENNReal.one_le_ofReal.2 ((one_lt_div hT).2 htT).le))
  have hg : (1 : ℝ≥0∞) ≤ (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹ := ENNReal.one_le_inv.2 tsub_le_self
  -- the constant of the discrete form exceeds `2 ^ k`
  have hC : (2 : ℝ≥0∞) ^ k ≤ (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k) := by
    calc (2 : ℝ≥0∞) ^ k ≤ 1 * 2 ^ r * 1 := by
          rw [one_mul, mul_one]
          exact pow_le_pow_right₀ one_le_two hkr.le
      _ ≤ 2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹ := by gcongr; exact one_le_two
      _ ≤ _ := le_self_pow₀ (one_le_mul (one_le_mul one_le_two (one_le_pow₀ one_le_two)) hg)
          (by omega)
  calc intervalModulus p k a b f t ^ ρ
      ≤ 1 * 2 ^ k * 1 * eLpNorm f p (volume.restrict (Icc a b)) ^ ρ := by
        simpa using intervalModulus_rpow_min_le_two_pow_mul f k t
    _ ≤ 2 * (2 ^ k) ^ ρ * (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ ρ)⁻¹) ^ (r - k) *
          ((ENNReal.ofReal t ^ k) ^ ρ * ((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ ρ) *
            eLpNorm f p (volume.restrict (Icc a b)) ^ ρ := by
        gcongr
        exact one_le_mul one_le_two (hone (one_le_pow₀ one_le_two))
    _ = _ := by ring

/-- **Marchaud's inequality on an interval**: for orders `k < r` and `ρ = min 1 p`,

`ω_k(f, t)_{p,[a,b]} ^ ρ ≤ C t ^ (k ρ) ((2 r / (b - a)) ^ (k ρ) ‖f‖_{Lᵖ[a,b]} ^ ρ +
  ∫_t^{b-a} (u ^ (-k) ω_r(f, u)_{p,[a,b]}) ^ ρ du / u)`

with `C = 2 · 2 ^ (k ρ) (2 · 2 ^ r (1 - 2 ^ (-ρ))⁻¹) ^ (r - k)`, for every `t`. The norm term
cannot be dropped, since the polynomials of degree less than `r` have vanishing modulus of
order `r`. -/
theorem intervalModulus_rpow_min_le_lintegral_Ioc {k r : ℕ} (hkr : k < r) (t : ℝ) :
    intervalModulus p k a b f t ^ (min 1 p).toReal ≤
      2 * (2 ^ k) ^ (min 1 p).toReal *
        (2 * 2 ^ r * (1 - (2⁻¹ : ℝ≥0∞) ^ (min 1 p).toReal)⁻¹) ^ (r - k) *
          (ENNReal.ofReal t ^ k) ^ (min 1 p).toReal *
            (((2 * r / ENNReal.ofReal (b - a)) ^ k) ^ (min 1 p).toReal *
                eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal +
              ∫⁻ u in Ioc t (b - a), ((ENNReal.ofReal u)⁻¹ ^ k *
                intervalModulus p r a b f u) ^ (min 1 p).toReal / ENNReal.ofReal u) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the constant is infinite
    simp [show r - k ≠ 0 by omega, ENNReal.top_pow]
  have hρ : 0 < (min 1 p).toReal := ENNReal.toReal_min_one_pos hp
  rcases le_or_gt t 0 with ht | ht
  · rw [intervalModulus_of_nonpos ht, ENNReal.zero_rpow_of_pos hρ]
    exact bot_le
  rcases le_or_gt b a with hba | hab
  · -- `[a, b]` is a null set
    have h0 : volume.restrict (Icc a b) = 0 := by
      rw [Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    refine (intervalModulus_rpow_min_le_two_pow_mul f k t).trans ?_
    rw [h0, eLpNorm_measure_zero, ENNReal.zero_rpow_of_pos hρ, mul_zero]
    exact bot_le
  rcases le_or_gt t ((b - a) / (2 * r)) with htT | htT
  · exact intervalModulus_rpow_min_le_lintegral_Ioc_of_le_div f hkr hp ht hab htT
  · exact (intervalModulus_rpow_min_le_mul_of_div_lt f hkr hp hab htT).trans
      (mul_le_mul_right le_self_add _)

end TauCeti
