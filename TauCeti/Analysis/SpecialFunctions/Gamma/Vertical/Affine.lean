/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
public import Mathlib.Basic.Real.Sign
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Gamma function of an affine argument on vertical strips and lines

Mellin–Barnes kernels are products of factors `Γ(c + d s)` and `Γ(c + d s)⁻¹` with a complex
shift `c` and a real slope `d`. This file transfers Stirling's formula on vertical strips
(`TauCeti/Analysis/SpecialFunctions/Gamma/Stirling/Vertical.lean`) to such factors, measured
against the imaginary part of `s` rather than that of `c + d s`:

* on a strip `u ≤ Re s ≤ v`, away from the poles,
  `‖Γ(c + d s)‖ ≤ C (1 + |Im s|) ^ K e^{-π |d| |Im s| / 2}`;
* on the whole strip, `‖Γ(c + d s)⁻¹‖ ≤ C (1 + |Im s|) ^ K e^{π |d| |Im s| / 2}`;
* on a vertical line, for `t ≠ 0`,
  `log ‖Γ(w + t τ i)‖ = (Re w - 1/2) log τ - π |t| τ / 2 + (Re w - 1/2) log |t|
  - π sgn(t) Im w / 2 + log (2π) / 2 + o(1)` as `τ → +∞`.

Multiplying these over the factors gives the decay rate `πΔ/2` of a Fox `H` kernel on vertical
strips and its exact size on vertical lines.

## Main declarations

* `TauCeti.exists_norm_Gamma_add_mul_le`: the upper bound for `Γ(c + d s)` away from the poles.
* `TauCeti.exists_norm_inv_Gamma_add_mul_le`: the upper bound for `Γ(c + d s)⁻¹`.
* `TauCeti.tendsto_log_norm_Gamma_add_mul_I_sub`: the size of `Γ(w + t τ i)` as `τ → +∞`.
* `TauCeti.eventually_Gamma_add_mul_I_ne_zero`: `Γ(w + t τ i) ≠ 0` for large `τ`.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, (2.4.4), p. 64.
* [DLMF 5.11.9](https://dlmf.nist.gov/5.11.E9).
-/

public section

open Complex ComplexConjugate Real Filter Set Topology

namespace TauCeti

/-- For `y = c' + d t`, `1 + |y| ≤ (1 + |c'|) (1 + |d|) (1 + |t|)`. -/
private theorem one_add_abs_add_mul_le (c' d t : ℝ) :
    1 + |c' + d * t| ≤ (1 + |c'|) * (1 + |d|) * (1 + |t|) := by
  have h := abs_add_le c' (d * t)
  rw [abs_mul] at h
  nlinarith [abs_nonneg c', abs_nonneg d, abs_nonneg t, mul_nonneg (abs_nonneg c') (abs_nonneg d),
    mul_nonneg (mul_nonneg (abs_nonneg c') (abs_nonneg d)) (abs_nonneg t),
    mul_nonneg (abs_nonneg c') (abs_nonneg t)]

/-- For `y = c' + d t`, `|d| |t| - |c'| ≤ |y| ≤ |c'| + |d| |t|`. -/
private theorem abs_add_mul_bounds (c' d t : ℝ) :
    |d| * |t| - |c'| ≤ |c' + d * t| ∧ |c' + d * t| ≤ |c'| + |d| * |t| := by
  rw [← abs_mul]
  refine ⟨?_, abs_add_le _ _⟩
  have := abs_sub_abs_le_abs_sub (d * t) (-c')
  rw [abs_neg, sub_neg_eq_add, add_comm (d * t)] at this
  exact this

/-- The polynomial factor of the affine bounds: for `y = c' + d t` and `K : ℕ`,
`(1 + |y|) ^ K ≤ ((1 + |c'|) (1 + |d|)) ^ K (1 + |t|) ^ K`. -/
private theorem one_add_abs_add_mul_pow_le (c' d t : ℝ) (K : ℕ) :
    (1 + |c' + d * t|) ^ K ≤ ((1 + |c'|) * (1 + |d|)) ^ K * (1 + |t|) ^ K := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (one_add_abs_add_mul_le c' d t) K

/-- The real part of `c + d s` lies within `|d| max |u| |v|` of `Re c` when `u ≤ Re s ≤ v`. -/
private theorem re_add_mul_mem_Icc (c : ℂ) (d : ℝ) {u v : ℝ} {s : ℂ} (hu : u ≤ s.re)
    (hv : s.re ≤ v) :
    (c + d * s).re ∈ Icc (c.re - |d| * max |u| |v|) (c.re + |d| * max |u| |v|) := by
  have h : |d * s.re| ≤ |d| * max |u| |v| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hu hv) (abs_nonneg d)
  have hre : (c + d * s).re = c.re + d * s.re := by simp
  rw [hre]
  exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩

/-- **The Gamma function of an affine argument on a vertical strip, away from its poles.** For a
complex shift `c`, a real slope `d`, real `u`, `v` and `η > 0` there are `C > 0` and `K : ℕ` with
`‖Γ(c + d s)‖ ≤ C (1 + |Im s|) ^ K e^{-π |d| |Im s| / 2}` whenever `u ≤ Re s ≤ v` and
`‖c + d s + n‖ ≥ η` for every `n : ℕ`. -/
theorem exists_norm_Gamma_add_mul_le (c : ℂ) (d : ℝ) {u v η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v → (∀ n : ℕ, η ≤ ‖c + d * s + n‖) →
      ‖Gamma (c + d * s)‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (-(π / 2) * |d| * |s.im|) := by
  obtain ⟨C, hC, K, h⟩ := exists_norm_Gamma_le (u := c.re - |d| * max |u| |v|)
    (v := c.re + |d| * max |u| |v|) hη
  refine ⟨C * ((1 + |c.im|) * (1 + |d|)) ^ K * Real.exp (π / 2 * |c.im|), by positivity, K,
    fun s hu hv hsep => ?_⟩
  have hz : (((c + d * s).re : ℂ) + ((c + d * s).im : ℂ) * I) = c + d * s := re_add_im _
  have hx := re_add_mul_mem_Icc c d hu hv
  have hbound := h _ (c + d * s).im hx.1 hx.2 fun n => by rw [hz]; exact hsep n
  rw [hz] at hbound
  have him : (c + d * s).im = c.im + d * s.im := by simp
  rw [him] at hbound
  obtain ⟨hlow, -⟩ := abs_add_mul_bounds c.im d s.im
  have hexp : Real.exp (-(π / 2) * |c.im + d * s.im|) ≤
      Real.exp (π / 2 * |c.im|) * Real.exp (-(π / 2) * |d| * |s.im|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  calc ‖Gamma (c + d * s)‖
      ≤ C * (1 + |c.im + d * s.im|) ^ K * Real.exp (-(π / 2) * |c.im + d * s.im|) := hbound
    _ ≤ C * (((1 + |c.im|) * (1 + |d|)) ^ K * (1 + |s.im|) ^ K) *
          (Real.exp (π / 2 * |c.im|) * Real.exp (-(π / 2) * |d| * |s.im|)) := by
        gcongr
        exact one_add_abs_add_mul_pow_le _ _ _ _
    _ = C * ((1 + |c.im|) * (1 + |d|)) ^ K * Real.exp (π / 2 * |c.im|) * (1 + |s.im|) ^ K *
          Real.exp (-(π / 2) * |d| * |s.im|) := by ring

/-- **The reciprocal Gamma function of an affine argument on a vertical strip.** For a complex
shift `c`, a real slope `d` and real `u`, `v` there are `C > 0` and `K : ℕ` with
`‖Γ(c + d s)⁻¹‖ ≤ C (1 + |Im s|) ^ K e^{π |d| |Im s| / 2}` whenever `u ≤ Re s ≤ v`. -/
theorem exists_norm_inv_Gamma_add_mul_le (c : ℂ) (d : ℝ) (u v : ℝ) :
    ∃ C > 0, ∃ K : ℕ, ∀ s : ℂ, u ≤ s.re → s.re ≤ v →
      ‖(Gamma (c + d * s))⁻¹‖ ≤ C * (1 + |s.im|) ^ K * Real.exp (π / 2 * |d| * |s.im|) := by
  obtain ⟨C, hC, h⟩ := exists_norm_inv_Gamma_vertical_strip_le (c.re - |d| * max |u| |v|)
    (c.re + |d| * max |u| |v|)
  set K := ⌈1 / 2 - (c.re - |d| * max |u| |v|)⌉₊
  refine ⟨C * ((1 + |c.im|) * (1 + |d|)) ^ K * Real.exp (π / 2 * |c.im|), by positivity, K,
    fun s hu hv => ?_⟩
  have hx := re_add_mul_mem_Icc c d hu hv
  have hbound := h _ hx
  have him : (c + d * s).im = c.im + d * s.im := by simp
  rw [him] at hbound
  obtain ⟨-, hup⟩ := abs_add_mul_bounds c.im d s.im
  have hpow : (1 + |c.im + d * s.im|) ^ (1 / 2 - (c + d * s).re) ≤
      (1 + |c.im + d * s.im|) ^ K := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (c.im + d * s.im)])
      (by linarith [hx.1, Nat.le_ceil (1 / 2 - (c.re - |d| * max |u| |v|))])
  have hexp : Real.exp (π / 2 * |c.im + d * s.im|) ≤
      Real.exp (π / 2 * |c.im|) * Real.exp (π / 2 * |d| * |s.im|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  calc ‖(Gamma (c + d * s))⁻¹‖
      ≤ C * (1 + |c.im + d * s.im|) ^ (1 / 2 - (c + d * s).re) *
          Real.exp (π / 2 * |c.im + d * s.im|) := hbound
    _ ≤ C * (((1 + |c.im|) * (1 + |d|)) ^ K * (1 + |s.im|) ^ K) *
          (Real.exp (π / 2 * |c.im|) * Real.exp (π / 2 * |d| * |s.im|)) := by
        gcongr
        exact hpow.trans (one_add_abs_add_mul_pow_le _ _ _ _)
    _ = C * ((1 + |c.im|) * (1 + |d|)) ^ K * Real.exp (π / 2 * |c.im|) * (1 + |s.im|) ^ K *
          Real.exp (π / 2 * |d| * |s.im|) := by ring

/-- The Gamma function on a vertical line with a positive slope `t`: as `τ → +∞`,
`log ‖Γ(w + t τ i)‖ - ((Re w - 1/2) log τ - π t τ / 2) → (Re w - 1/2) log t - π Im w / 2 +
log (2π) / 2`. -/
private theorem tendsto_log_norm_Gamma_add_mul_I_sub_of_pos (w : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun τ : ℝ => Real.log ‖Gamma (w + t * τ * I)‖ -
        ((w.re - 1 / 2) * Real.log τ - π / 2 * t * τ)) atTop
      (𝓝 ((w.re - 1 / 2) * Real.log t - π / 2 * w.im + Real.log (2 * π) / 2)) := by
  -- The height `y = Im w + t τ` of the argument tends to `+∞`.
  set y : ℝ → ℝ := fun τ => w.im + t * τ with hy
  have hyt : Tendsto y atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop ht)
  -- Stirling's remainder on the line `Re z = Re w` tends to `0` along the height.
  have hE : Tendsto (fun τ => Real.log ‖Gamma (w.re + y τ * I)‖ -
      ((w.re - 1 / 2) * Real.log |y τ| - π * |y τ| / 2 + Real.log (2 * π) / 2)) atTop (𝓝 0) :=
    ((isBigO_log_norm_Gamma_vertical_line_sub w.re).comp_tendsto
      (hyt.mono_right atTop_le_cocompact)).trans_tendsto
      (tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp hyt))
  -- `log (y / τ) → log t`, since `y / τ = t + Im w / τ`.
  have hratio : Tendsto (fun τ => Real.log |y τ| - Real.log τ) atTop (𝓝 (Real.log t)) := by
    have hq : Tendsto (fun τ : ℝ => t + w.im * τ⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul w.im)
    refine ((Real.continuousAt_log ht.ne').tendsto.comp hq).congr' ?_
    filter_upwards [eventually_gt_atTop 0, hyt.eventually (eventually_gt_atTop 0)] with τ hτ hyτ
    rw [Function.comp_apply, abs_of_pos hyτ, ← Real.log_div hyτ.ne' hτ.ne']
    congr 1
    simp only [hy]
    field_simp
    ring
  refine ((hE.add (hratio.const_mul (w.re - 1 / 2))).sub_const (π / 2 * w.im)
    |>.add_const (Real.log (2 * π) / 2)).congr' ?_ |>.mono_right (by rw [zero_add])
  filter_upwards [hyt.eventually (eventually_gt_atTop 0)] with τ hyτ
  have harg : (w.re : ℂ) + (y τ : ℂ) * I = w + t * τ * I := by
    apply Complex.ext <;> simp [hy]
  rw [harg, abs_of_pos hyτ]
  simp only [hy]
  ring

/-- **The Gamma function on a vertical line, with its constant**, for a non-zero slope `t` of
either sign: as `τ → +∞`,
`log ‖Γ(w + t τ i)‖ - ((Re w - 1/2) log τ - π |t| τ / 2) → (Re w - 1/2) log |t| -
π sgn(t) Im w / 2 + log (2π) / 2`. -/
theorem tendsto_log_norm_Gamma_add_mul_I_sub (w : ℂ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun τ : ℝ => Real.log ‖Gamma (w + t * τ * I)‖ -
        ((w.re - 1 / 2) * Real.log τ - π / 2 * |t| * τ)) atTop
      (𝓝 ((w.re - 1 / 2) * Real.log |t| - π / 2 * Real.sign t * w.im +
        Real.log (2 * π) / 2)) := by
  rcases ht.lt_or_gt with ht | ht
  · -- A negative slope reduces to a positive one by `Γ(conj z) = conj (Γ z)`.
    have h := tendsto_log_norm_Gamma_add_mul_I_sub_of_pos (conj w) (neg_pos.2 ht)
    rw [abs_of_neg ht, Real.sign_of_neg ht]
    convert h using 2 with τ
    · congr 2
      rw [← Complex.norm_conj, ← Complex.Gamma_conj]
      congr 1
      apply Complex.ext <;> simp
    · simp
  · simpa [abs_of_pos ht, Real.sign_of_pos ht] using
      tendsto_log_norm_Gamma_add_mul_I_sub_of_pos w ht

/-- On a vertical line `τ ↦ w + t τ i` with `t ≠ 0`, the value `Γ(w + t τ i)` is non-zero for
all large `τ`: the argument leaves the real axis, where the poles lie. -/
theorem eventually_Gamma_add_mul_I_ne_zero (w : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ τ : ℝ in atTop, Gamma (w + t * τ * I) ≠ 0 := by
  filter_upwards [eventually_ne_atTop (-w.im / t)] with τ hτ
  refine Complex.Gamma_ne_zero_of_im_ne_zero fun him => hτ ?_
  have hτt : w.im + t * τ = 0 := by simpa using him
  field_simp
  linarith

end TauCeti
