/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.Complex.VerticalStrip.Line.Basic
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Rectangle
import TauCeti.Analysis.Contour.Residue.VerticalLineShift
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mellin–Barnes integrals for the regularized `₁F₂(1; a, b; w)`

For `-1 < c < 0` the line `Re s = c` separates the poles `0, 1, 2, …` of `π / sin (π s)` from
`-1, -2, …`. The residues of

`π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * w ^ s`

at `0, 1, 2, …` are, for `w ≠ 0`, the terms of the series of
`𝐅₁₂(a, b; -w) = Complex.regularizedHGFun {1} {a, b} (-w)`. This file evaluates the integral of
this function along the line `Re s = c`, for `w > 0` and `2 < Re a + Re b + 2 c`, and along a loop
around the poles `0, 1, 2, …`, for every `w ≠ 0`.

## Main results

* `Complex.integrable_mellinBarnes_one_pair`: for `w ≥ 0`, `c ∉ ℤ` and
  `2 < Re a + Re b + 2 c` the integrand is absolutely integrable along the line `Re s = c`.
* `Complex.integral_mellinBarnes_one_pair`: for `w > 0`, `-1 < c < 0` and
  `2 < Re a + Re b + 2 c` its integral is `-2π 𝐅₁₂(a, b; -w)`.
* `Complex.tendsto_mellinBarnes_loop_one_pair`: for `w ≠ 0` and `h > 0`, the integral along the
  path from `R + ih` to `c + ih` to `c - ih` to `R - ih` tends to `2πi 𝐅₁₂(a, b; -w)` as `R → ∞`.
* `Complex.exists_norm_mellinBarnes_one_pair_le`: for `w ≥ 0` the integrand is
  `O((1 + |Im s|) ^ (1 - Re a - Re b - 2 Re s))` on every vertical strip away from the real
  axis.
* `Complex.norm_mellinBarnes_one_pair_add_natCast_le`: on the right of `Re (a + s) ≥ 1` and
  `Re (b + s) ≥ 1`, shifting `s` by `k ∈ ℕ` multiplies the bound by `‖w‖ ^ k / k!`.
* `Complex.exists_norm_mellinBarnes_one_pair_right_le`: uniform decay on right lines with
  both real Gamma factors in the denominator.

## References

* R. B. Dingle, *Asymptotic Expansions: Their Derivation and Interpretation*, Academic Press
  (1973), Chapter XVIII, §2.
* NIST *Digital Library of Mathematical Functions*, §11.5(ii), <https://dlmf.nist.gov/11.5.ii>,
  for the Struve functions `a = 3/2`, `b = ν + 3/2`.

The evaluation by rectangles follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/Struve/Representations/PoissonAndBarnesLoop.lean`
(`struveL_barnes_loop`) and `DLMF/Struve/Representations/BarnesAndSonine.lean` (`struveH_barnes`).
-/

public section

open Asymptotics Complex Filter MeasureTheory Set
open TauCeti (ne_intCast_of_mem_Ioo_neg_one_zero tendsto_nat_floor_sub_atTop)
open scoped Nat Real Topology

namespace Complex

private lemma norm_sin_pi_mul_add_natCast (s : ℂ) (k : ℕ) :
    ‖sin (π * (s + k))‖ = ‖sin (π * s)‖ := by
  rw [mul_add, mul_comm (π : ℂ) k, sin_antiperiodic.add_nat_mul_eq]
  simp

private lemma ofReal_add_mul_I_add_natCast (c y : ℝ) (n : ℕ) :
    (c : ℂ) + y * I + n = ((c + n : ℝ) : ℂ) + y * I := by
  push_cast
  exact add_right_comm _ _ _

private lemma ofReal_sub_mul_I_eq_add_neg (x h : ℝ) :
    (x : ℂ) - h * I = x + ((-h : ℝ) : ℂ) * I := by
  rw [ofReal_neg, neg_mul, sub_eq_add_neg]

variable {a b w : ℂ}

/-- The Mellin–Barnes integrand `π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * w ^ s`. -/
private noncomputable def barnesIntegrand (a b w s : ℂ) : ℂ :=
  π / sin (π * s) * (Gamma (a + s) * Gamma (b + s))⁻¹ * w ^ s

private theorem barnesIntegrand_def (a b w s : ℂ) : barnesIntegrand a b w s =
    π / sin (π * s) * (Gamma (a + s) * Gamma (b + s))⁻¹ * w ^ s := rfl

/-- At `w = 0` the integrand vanishes identically, also at `s = 0`, where `π / sin (π s)` is
`0` by the convention `x / 0 = 0`. -/
private theorem barnesIntegrand_zero (a b s : ℂ) : barnesIntegrand a b 0 s = 0 := by
  rw [barnesIntegrand_def]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · simp [zero_cpow hs]

private theorem differentiable_numerator (hw : w ≠ 0) :
    Differentiable ℂ fun s ↦ π * (Gamma (a + s) * Gamma (b + s))⁻¹ * w ^ s := by
  have h (a : ℂ) : Differentiable ℂ fun s ↦ (Gamma (a + s))⁻¹ :=
    differentiable_one_div_Gamma.comp (by fun_prop)
  simp only [mul_inv]
  exact (((h a).mul (h b)).const_mul _).mul fun s ↦
    (differentiableAt_id.const_cpow (.inl hw))

private theorem barnesIntegrand_eq (a b w s : ℂ) : barnesIntegrand a b w s =
    π * (Gamma (a + s) * Gamma (b + s))⁻¹ * w ^ s / sin (π * s) := by
  rw [barnesIntegrand_def]
  ring

private theorem differentiableAt_barnesIntegrand (a b w : ℂ) {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    DifferentiableAt ℂ (barnesIntegrand a b w) s := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [funext (barnesIntegrand_zero a b)]
    fun_prop
  · simp only [funext (barnesIntegrand_eq a b w)]
    exact (differentiable_numerator hw s).fun_div (by fun_prop)
      (sin_pi_mul_ne_zero (mem_integerComplement_of_forall_ne_intCast hs))

/-- The residue of the integrand at `k ∈ ℕ` is the `k`-th term of the series. -/
private theorem residue_barnesIntegrand (hw : w ≠ 0) (k : ℕ) :
    TauCeti.Contour.residue (barnesIntegrand a b w) k =
      (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * (-w) ^ k := by
  have hd := deriv_sin_pi_mul_intCast k
  have h0 : sin (π * (k : ℂ)) = 0 := by rw [mul_comm]; exact sin_nat_mul_pi k
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [Int.cast_natCast, zpow_natCast] at hd
  rw [funext (barnesIntegrand_eq a b w), TauCeti.Contour.residue_div_of_zero_deriv_ne_zero
    (h := fun s ↦ sin (π * s)) ((differentiable_numerator hw).analyticAt _) (by fun_prop) h0
    (by rw [hd]; exact mul_ne_zero hπ (pow_ne_zero _ (by norm_num))), hd, cpow_natCast, mul_inv,
    div_eq_iff (mul_ne_zero hπ (pow_ne_zero _ (by norm_num))), neg_pow]
  linear_combination (-(π * (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * w ^ k)) * h1

/-- **Bound on the right lines.** For `1 ≤ Re (a + s)` and `1 ≤ Re (b + s)`, shifting the argument
of `π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * w ^ s` by `k ∈ ℕ` multiplies its norm by at most
`‖w‖ ^ k / k!`. -/
theorem norm_mellinBarnes_one_pair_add_natCast_le {s : ℂ} (ha : 1 ≤ (a + s).re)
    (hb : 1 ≤ (b + s).re) (k : ℕ) :
    ‖π / sin (π * (s + k)) * (Gamma (a + (s + k)) * Gamma (b + (s + k)))⁻¹ * w ^ (s + k)‖ ≤
      ‖π / sin (π * s) * (Gamma (a + s) * Gamma (b + s))⁻¹ * w ^ s‖ * (‖w‖ ^ k / k !) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [← barnesIntegrand_def, barnesIntegrand_zero, norm_zero, zero_mul, le_refl]
  have hk : ‖(Gamma (b + s))⁻¹‖ / k ! ≤ ‖(Gamma (b + s))⁻¹‖ :=
    div_le_self (norm_nonneg _) (mod_cast k.factorial_pos)
  simp only [cpow_add _ _ hw, cpow_natCast, ← add_assoc, norm_mul, norm_div, norm_pow,
    norm_sin_pi_mul_add_natCast, mul_inv]
  calc _ ≤ ‖(π : ℂ)‖ / ‖sin (π * s)‖ * (‖(Gamma (a + s))⁻¹‖ / k ! * ‖(Gamma (b + s))⁻¹‖) *
        (‖w ^ s‖ * ‖w‖ ^ k) := by
        gcongr
        · exact norm_inv_Gamma_add_natCast_le ha k
        · exact (norm_inv_Gamma_add_natCast_le hb k).trans hk
    _ = _ := by ring

/-- Away from the integers, the integrand tends to `0` uniformly on compact sets under right
shifts by natural numbers. -/
private theorem exists_norm_barnesIntegrand_add_natCast_le (a b w : ℂ) {K : Set ℂ}
    (hK : IsCompact K) (hKZ : ∀ s ∈ K, ∀ k : ℤ, s ≠ k) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ s ∈ K, ‖barnesIntegrand a b w (s + k)‖ ≤ B k := by
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨m, hm⟩ := exists_nat_ge (1 + r + ‖a‖ + ‖b‖)
  have hre (d s : ℂ) (hd : ‖d‖ ≤ ‖a‖ + ‖b‖) (hs : s ∈ K) : 1 ≤ (d + (s + m)).re := by
    have h1 := neg_le_of_abs_le (abs_re_le_norm d)
    have h2 := neg_le_of_abs_le ((abs_re_le_norm s).trans (hr s hs))
    simp only [add_re, natCast_re]
    linarith
  have hcont : ContinuousOn (fun s ↦ barnesIntegrand a b w (s + m)) K := fun s hs ↦ by
    have hd := differentiableAt_barnesIntegrand a b w (s := s + m) (by
      simpa only [one_mul, Int.cast_natCast] using
        TauCeti.add_mul_intCast_ne (p := 1) (c := s) (by simpa using hKZ s hs) m)
    exact (hd.continuousAt.comp (f := fun s : ℂ ↦ s + m) (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨fun k ↦ M * (‖w‖ ^ (k - m) / (k - m)!), ?_, ?_⟩
  · simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop ‖w‖).comp
      (tendsto_sub_atTop_nat m)).const_mul M
  · filter_upwards [eventually_ge_atTop m] with k hmk s hs
    have hkm : s + (k : ℂ) = s + m + (k - m : ℕ) := by rw [Nat.cast_sub hmk]; ring
    rw [hkm]
    refine (norm_mellinBarnes_one_pair_add_natCast_le (hre a s (by linarith [norm_nonneg b]) hs)
      (hre b s (by linarith [norm_nonneg a]) hs) _).trans ?_
    gcongr
    exact hM s hs

private theorem hasSum_terms (a b w : ℂ) :
    HasSum (fun k : ℕ ↦ (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * (-w) ^ k)
      (regularizedHGFun {1} {a, b} (-w)) := by
  simpa using hasSum_regularizedHGFun (a := {1}) (b := {a, b}) (by simp) (-w)

/-- The poles `0, …, n - 1` as a finite set of complex numbers. -/
private noncomputable def poles (n : ℕ) : Finset ℂ := (Finset.range n).image fun k : ℕ ↦ (k : ℂ)

private theorem sum_poles (hw : w ≠ 0) (n : ℕ) :
    ∑ p ∈ poles n, TauCeti.Contour.residue (barnesIntegrand a b w) p =
      ∑ k ∈ Finset.range n, (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * (-w) ^ k := by
  rw [poles, Finset.sum_image Nat.cast_injective.injOn]
  exact Finset.sum_congr rfl fun k _ ↦ residue_barnesIntegrand hw k

private theorem re_mem_of_mem_poles {c : ℝ} (hc : -1 < c) (hc0 : c < 0) {n : ℕ} {p : ℂ}
    (hp : p ∈ poles n) : p.im = 0 ∧ c < p.re ∧ p.re < c + n := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  have hkn : (k : ℝ) + 1 ≤ n := mod_cast Finset.mem_range.1 hk
  simp only [natCast_im, natCast_re, true_and]
  constructor <;> linarith [k.cast_nonneg (α := ℝ)]

/-- In the strip `c ≤ Re s ≤ c + n` the integers are the points of `poles n`. -/
private theorem ne_intCast_of_notMem_poles {c : ℝ} (hc : -1 < c) (hc0 : c < 0) {n : ℕ} {s : ℂ}
    (h1 : c ≤ s.re) (h2 : s.re ≤ c + n) (hs : s ∉ poles n) (k : ℤ) : s ≠ k := by
  rintro rfl
  rw [intCast_re] at h1 h2
  have hk0 : -1 < k := by exact_mod_cast hc.trans_le h1
  have hkn : k < n := by
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  lift k to ℕ using by omega
  exact hs (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by exact_mod_cast hkn), by simp⟩)

private theorem differentiableOn_barnesIntegrand_strip (a b w : ℂ) {c : ℝ} (hc : -1 < c)
    (hc0 : c < 0) (n : ℕ) :
    DifferentiableOn ℂ (barnesIntegrand a b w)
      ({s : ℂ | c ≤ s.re ∧ s.re ≤ c + n} \ (poles n : Set ℂ)) := fun _ hs ↦
  (differentiableAt_barnesIntegrand a b w
    (ne_intCast_of_notMem_poles hc hc0 hs.1.1 hs.1.2 hs.2)).differentiableWithinAt

/-! ### The loop -/

/-- The loop integral up to `R`, along the three sides of a rectangle. -/
private noncomputable def loop (a b w : ℂ) (c h R : ℝ) : ℂ :=
  (∫ x in c..R, barnesIntegrand a b w (x - h * I)) -
    (∫ x in c..R, barnesIntegrand a b w (x + h * I)) -
      I * ∫ y in -h..h, barnesIntegrand a b w (c + y * I)

private theorem loop_def (a b w : ℂ) (c h R : ℝ) : loop a b w c h R =
    (∫ x in c..R, barnesIntegrand a b w (x - h * I)) -
      (∫ x in c..R, barnesIntegrand a b w (x + h * I)) -
        I * ∫ y in -h..h, barnesIntegrand a b w (c + y * I) := rfl

/-- The residue theorem on the rectangle `[c, c + n] × [-h, h]`. -/
private theorem loop_add_natCast (hw : w ≠ 0) {c h : ℝ} (hc : -1 < c) (hc0 : c < 0) (hh : 0 < h)
    (n : ℕ) :
    loop a b w c h (c + n) =
      2 * π * I * (∑ k ∈ Finset.range n, (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * (-w) ^ k) -
        I * ∫ y in -h..h, barnesIntegrand a b w (c + y * I + n) := by
  have hd := differentiableOn_barnesIntegrand_strip a b w hc hc0 n
  have hrect := TauCeti.Contour.rectangle_boundary_integral_eq_residues
    (σ₁ := c) (σ₂ := c + n) (t₁ := -h) (t₂ := h) (P := poles n) (by simp) (by linarith)
    (fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := re_mem_of_mem_poles hc hc0 hp
      exact ⟨⟨h2, h3⟩, by simp [h1, hh]⟩)
    (hd.continuousOn.mono fun s hs ↦ ⟨hs.1.1, hs.2⟩)
    (hd.mono fun s hs ↦ ⟨⟨hs.1.1.1.le, hs.1.1.2.le⟩, hs.2⟩)
  rw [sum_poles hw] at hrect
  simp only [loop_def, ofReal_add_mul_I_add_natCast, ofReal_sub_mul_I_eq_add_neg]
  linear_combination hrect

private theorem continuous_horizontal (a b w : ℂ) {t : ℝ} (ht : t ≠ 0) :
    Continuous fun x : ℝ ↦ barnesIntegrand a b w (x + t * I) :=
  continuous_iff_continuousAt.2 fun x ↦
    (differentiableAt_barnesIntegrand a b w (ne_intCast_of_im_ne_zero (by simpa))).continuousAt.comp
      (f := fun x : ℝ ↦ (x : ℂ) + t * I) (by fun_prop)

/-- The part of a horizontal side between `c + ⌊R - c⌋` and `R` is negligible. -/
private theorem tendsto_horizontal_tail (a b w : ℂ) (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun R : ℝ ↦ ∫ x in c + ⌊R - c⌋₊..R, barnesIntegrand a b w (x + t * I))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hle⟩ := exists_norm_barnesIntegrand_add_natCast_le a b w
    (isCompact_Icc.image (f := fun x : ℝ ↦ (x : ℂ) + t * I) (by fun_prop) (s := Icc c (c + 1)))
    (by
      rintro _ ⟨x, -, rfl⟩
      exact ne_intCast_of_im_ne_zero (by simpa))
  refine squeeze_zero_norm' ?_ (hB.comp (tendsto_nat_floor_sub_atTop c))
  filter_upwards [eventually_ge_atTop c, (tendsto_nat_floor_sub_atTop c).eventually hle] with
    R hR hn
  have h1 : c + ⌊R - c⌋₊ ≤ R := by linarith [Nat.floor_le (sub_nonneg.2 hR)]
  have h2 : R ≤ c + ⌊R - c⌋₊ + 1 := by linarith [Nat.lt_floor_add_one (R - c)]
  have hbound : ∀ x ∈ uIoc (c + ⌊R - c⌋₊) R, ‖barnesIntegrand a b w (x + t * I)‖ ≤ B ⌊R - c⌋₊ := by
    intro x hx
    rw [uIoc_of_le h1] at hx
    have h := hn _ ⟨x - ⌊R - c⌋₊, ⟨by linarith [hx.1], by linarith [hx.2]⟩, rfl⟩
    have hx' : ((x - ⌊R - c⌋₊ : ℝ) : ℂ) + t * I + ⌊R - c⌋₊ = x + t * I := by push_cast; ring
    rwa [hx'] at h
  have hB0 : 0 ≤ B ⌊R - c⌋₊ := (norm_nonneg _).trans (hn _ ⟨c, ⟨le_rfl, by linarith⟩, rfl⟩)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans ?_
  rw [abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right hB0 (by linarith)

/-- Vertical segments of fixed height tend to `0` under right shifts. -/
private theorem tendsto_vertical_segment (a b w : ℂ) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k) (h : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ y in -h..h, barnesIntegrand a b w (c + y * I + n)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hle⟩ := exists_norm_barnesIntegrand_add_natCast_le a b w
    (isCompact_uIcc.image (f := fun y : ℝ ↦ (c : ℂ) + y * I) (by fun_prop) (s := uIcc (-h) h))
    (by
      rintro _ ⟨y, -, rfl⟩ k hk
      exact hc k (by simpa using congrArg re hk))
  refine TauCeti.intervalIntegral.tendsto_integral_nhds_zero_of_ae_norm_le hB ?_
  filter_upwards [hle] with n hn
  exact .of_forall fun y hy ↦ hn _ ⟨y, uIoc_subset_uIcc hy, rfl⟩

/-- **Loop integral for the regularized `₁F₂(1; a, b; ·)`.** Let `w ≠ 0`, `-1 < c < 0` and `h > 0`.
The integral of `π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * w ^ s` along the path from `R + ih` to
`c + ih` to `c - ih` to `R - ih` tends to `2πi 𝐅₁₂(a, b; -w)` as `R → ∞`. The power `w ^ s` is
principal. -/
theorem tendsto_mellinBarnes_loop_one_pair (a b : ℂ) (hw : w ≠ 0) {c h : ℝ} (hc : -1 < c)
    (hc0 : c < 0) (hh : 0 < h) :
    Tendsto (fun R : ℝ ↦
      (∫ x in c..R, π / sin (π * (x - h * I)) *
        (Gamma (a + (x - h * I)) * Gamma (b + (x - h * I)))⁻¹ * w ^ (x - h * I)) -
      (∫ x in c..R, π / sin (π * (x + h * I)) *
        (Gamma (a + (x + h * I)) * Gamma (b + (x + h * I)))⁻¹ * w ^ (x + h * I)) -
      I * ∫ y in -h..h, π / sin (π * (c + y * I)) *
        (Gamma (a + (c + y * I)) * Gamma (b + (c + y * I)))⁻¹ * w ^ (c + y * I))
      atTop (𝓝 (2 * π * I * regularizedHGFun {1} {a, b} (-w))) := by
  simp only [← barnesIntegrand_def, ← loop_def]
  have hnat : Tendsto (fun n : ℕ ↦ loop a b w c h (c + n)) atTop
      (𝓝 (2 * π * I * regularizedHGFun {1} {a, b} (-w))) := by
    simp only [loop_add_natCast hw hc hc0 hh]
    simpa using ((hasSum_terms a b w).tendsto_sum_nat.const_mul (2 * π * I)).sub
      ((tendsto_vertical_segment a b w (ne_intCast_of_mem_Ioo_neg_one_zero ⟨hc, hc0⟩) h).const_mul
        I)
  have htail := (tendsto_horizontal_tail a b w c (neg_ne_zero.2 hh.ne')).sub
    (tendsto_horizontal_tail a b w c hh.ne')
  have hadd := (hnat.comp (tendsto_nat_floor_sub_atTop c)).add htail
  rw [sub_zero, add_zero] at hadd
  refine hadd.congr fun R ↦ ?_
  have hi {t : ℝ} (ht : t ≠ 0) (u v : ℝ) :
      IntervalIntegrable (fun x : ℝ ↦ barnesIntegrand a b w (x + t * I)) volume u v :=
    (continuous_horizontal a b w ht).intervalIntegrable u v
  simp only [loop_def, Function.comp_apply, ofReal_sub_mul_I_eq_add_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi hh.ne' c (c + ⌊R - c⌋₊))
      (hi hh.ne' _ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (neg_ne_zero.2 hh.ne') c
      (c + ⌊R - c⌋₊)) (hi (neg_ne_zero.2 hh.ne') _ R)]
  ring

/-! ### The vertical line -/

/-- **Bound on the strips.** For `x ≥ 0`, on the vertical strip `c ≤ Re s ≤ d` and away from the
real axis (`δ ≤ |Im s|` for fixed `δ > 0`), `π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * x ^ s` is
`O((1 + |Im s|) ^ (1 - Re a - Re b - 2 Re s))`. -/
theorem exists_norm_mellinBarnes_one_pair_le (a b : ℂ) {x : ℝ} (hx : 0 ≤ x) (c d : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc c d → δ ≤ |s.im| →
      ‖π / sin (π * s) * (Gamma (a + s) * Gamma (b + s))⁻¹ * (x : ℂ) ^ s‖ ≤
        C * (1 + |s.im|) ^ (1 - a.re - b.re - 2 * s.re) := by
  rcases hx.eq_or_lt with rfl | hx
  · refine ⟨1, one_pos, fun s _ _ ↦ ?_⟩
    rw [← barnesIntegrand_def, ofReal_zero, barnesIntegrand_zero, norm_zero]
    positivity
  obtain ⟨C₁, hC₁, h₁⟩ := TauCeti.exists_norm_Gamma_vertical_strip_le c d hδ
  obtain ⟨C₂, hC₂, h₂⟩ := TauCeti.exists_norm_Gamma_vertical_strip_le (1 - d) (1 - c) hδ
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_inv_Gamma_add_vertical_strip_rpow_le a c d
  obtain ⟨C₄, hC₄, h₄⟩ := exists_norm_inv_Gamma_add_vertical_strip_rpow_le b c d
  refine ⟨C₁ * C₂ * (C₃ * C₄) * (‖(x : ℂ) ^ (c : ℂ)‖ + ‖(x : ℂ) ^ (d : ℂ)‖ + 1), by positivity,
    fun s hs hy ↦ ?_⟩
  have g₂ := h₂ (1 - s) (by
    rw [sub_re, one_re]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simpa using hy)
  simp only [sub_re, sub_im, one_re, one_im, zero_sub, abs_neg] at g₂
  -- the powers of `1 + |Im s|` add up, and the exponentials cancel
  have g := TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp (by positivity) (by positivity)
    (TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _) (h₁ s hs hy) g₂)
    (TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _) (h₃ s hs)
      (h₄ s hs))
  rw [show s.re - 1 / 2 + (1 - s.re - 1 / 2) + (1 / 2 - a.re - s.re + (1 / 2 - b.re - s.re)) =
      1 - a.re - b.re - 2 * s.re by ring,
    show -(π / 2) + -(π / 2) + (π / 2 + π / 2) = 0 by ring, zero_mul, Real.exp_zero,
    mul_one] at g
  rw [← Gamma_mul_Gamma_one_sub, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul]
  calc _ ≤ C₁ * C₂ * (C₃ * C₄) * (1 + |s.im|) ^ (1 - a.re - b.re - 2 * s.re) *
        (‖(x : ℂ) ^ (c : ℂ)‖ + ‖(x : ℂ) ^ (d : ℂ)‖ + 1) :=
        mul_le_mul g ((norm_ofReal_cpow_le_add_of_re_mem_Icc hx hs).trans
          (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem continuous_barnesIntegrand_vertical (a b w : ℂ) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k) :
    Continuous fun y : ℝ ↦ barnesIntegrand a b w (c + y * I) :=
  continuous_comp_ofReal_add_mul_I fun y ↦
    (differentiableAt_barnesIntegrand a b w fun k hk ↦
      hc k (by simpa using congrArg re hk)).continuousAt

private theorem isBigO_barnesIntegrand_vertical (a b : ℂ) {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    (fun y : ℝ ↦ barnesIntegrand a b x (c + y * I)) =O[cocompact ℝ]
      fun y : ℝ ↦ (1 + ‖y‖) ^ (1 - a.re - b.re - 2 * c) := by
  obtain ⟨C, -, hC⟩ := exists_norm_mellinBarnes_one_pair_le a b hx c c one_pos
  refine .of_bound C ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with y hy
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have h := hC (c + y * I) (by simp) (by simpa using hy)
  rw [← barnesIntegrand_def] at h
  simpa using h

/-- Extend the strip bound at base one across the compact middle of a pole-free line. -/
private theorem exists_norm_barnesIntegrand_vertical_le (a b : ℂ) {c : ℝ}
    (hc : ∀ k : ℤ, c ≠ k) :
    ∃ C > 0, ∀ y : ℝ, ‖barnesIntegrand a b 1 (c + y * I)‖ ≤
      C * (1 + |y|) ^ (1 - a.re - b.re - 2 * c) := by
  have hO := isBigO_barnesIntegrand_vertical a b zero_le_one c
  simp only [Real.norm_eq_abs, ofReal_one] at hO
  have hdom (p : ℝ) : (fun y : ℝ ↦ (1 + |y|) ^ p) =O[cocompact ℝ] fun y : ℝ ↦ |y| ^ p := by
    simpa [Function.comp_def] using
      (TauCeti.isTheta_one_add_rpow_rpow_atTop one_pos p).isBigO.comp_tendsto
        (tendsto_norm_cocompact_atTop (E := ℝ))
  obtain ⟨C, hC⟩ := TauCeti.PhragmenLindelof.exists_norm_le_mul_rpow_of_isBigO_cocompact
    one_pos (continuous_barnesIntegrand_vertical a b 1 hc) (hO.trans (hdom _))
  refine ⟨max 1 C, one_pos.trans_le (le_max_left _ _), fun y ↦ ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  simpa using hC (c + y * I) (by simp)

/-- After weighting by the real Gamma factors, integer shifts decrease the norm at base one. -/
private theorem norm_barnesIntegrand_mul_Gamma_le {s : ℂ} (ha : 0 < (a + s).re)
    (hb : 0 < (b + s).re) (k : ℕ) :
    ‖barnesIntegrand a b 1 (s + k)‖ *
        (Real.Gamma ((a + s).re + k) * Real.Gamma ((b + s).re + k)) ≤
      ‖barnesIntegrand a b 1 s‖ * (Real.Gamma (a + s).re * Real.Gamma (b + s).re) := by
  have h (z : ℂ) (hz : 0 < z.re) :
      ‖(Gamma (z + k))⁻¹‖ * Real.Gamma (z.re + k) ≤ ‖(Gamma z)⁻¹‖ * Real.Gamma z.re := by
    rw [norm_inv, norm_inv, mul_comm, ← div_eq_mul_inv, mul_comm ‖Gamma z‖⁻¹,
      ← div_eq_mul_inv, add_comm z.re, add_comm z]
    simpa using TauCeti.Gamma_add_re_div_norm_Gamma_add_le hz (Nat.cast_nonneg k)
  have H := mul_le_mul (h _ ha) (h _ hb)
    (mul_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le)
    (mul_nonneg (norm_nonneg _) (Real.Gamma_pos_of_pos ha).le)
  simp only [barnesIntegrand_def, one_cpow, mul_one, ← add_assoc, mul_inv, norm_mul, norm_div,
    norm_sin_pi_mul_add_natCast]
  convert mul_le_mul_of_nonneg_left H (div_nonneg (norm_nonneg (π : ℂ))
    (norm_nonneg (sin (π * s)))) using 1 <;> ring

/-- **Uniform right-line bound.** For any nonintegral offset `c` and real exponent `r`, on all
sufficiently far right lines `Re s = c + n` the integrand is bounded by a constant times
`(1 + |Im s|) ^ r * x ^ (Re s) / (Γ(Re (a + s)) Γ(Re (b + s)))`, uniformly in `n` and `x > 0`. -/
theorem exists_norm_mellinBarnes_one_pair_right_le (a b : ℂ) {c : ℝ} (hc : ∀ k : ℤ, c ≠ k)
    (r : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (x : ℝ), 0 < x → ∀ s : ℂ, s.re = c + n →
      ‖π / sin (π * s) * (Gamma (a + s) * Gamma (b + s))⁻¹ * (x : ℂ) ^ s‖ ≤
        C * (1 + |s.im|) ^ r * x ^ s.re /
          (Real.Gamma (a.re + s.re) * Real.Gamma (b.re + s.re)) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 + |a.re| + |b.re| + |c| + |r|)
  have ha : 0 < a.re + (c + m) := by
    linarith [neg_abs_le a.re, neg_abs_le c,
      abs_nonneg b.re, abs_nonneg r]
  have hb : 0 < b.re + (c + m) := by
    linarith [neg_abs_le b.re, neg_abs_le c,
      abs_nonneg a.re, abs_nonneg r]
  have hr : 1 - a.re - b.re - 2 * (c + m) ≤ r := by
    linarith [neg_abs_le a.re, neg_abs_le b.re, neg_abs_le c, neg_abs_le r,
      abs_nonneg a.re, abs_nonneg b.re, abs_nonneg r]
  have hcm : ∀ k : ℤ, c + (m : ℝ) ≠ k := by
    simpa only [one_mul, Int.cast_natCast] using
      TauCeti.add_mul_intCast_ne (p := 1) (c := c) (by simpa using hc) m
  obtain ⟨C, hC, h⟩ := exists_norm_barnesIntegrand_vertical_le a b hcm
  have hG := mul_pos (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)
  refine ⟨C * _, mul_pos hC hG, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn x hx s hs
  let t : ℂ := ↑(c + m : ℝ) + s.im * I
  have ht : t.re = c + m := by simp [t]
  have he : t + (↑(n - m) : ℂ) = s := by
    apply Complex.ext <;> simp [t, hs, Nat.cast_sub hn]
  have H := norm_barnesIntegrand_mul_Gamma_le (a := a) (b := b) (s := t)
    (by simpa [ht] using ha) (by simpa [ht] using hb) (n - m)
  rw [he, add_re a t, add_re b t, ht, Nat.cast_sub hn,
    show a.re + (c + m) + (n - m : ℝ) = a.re + s.re by rw [hs]; ring,
    show b.re + (c + m) + (n - m : ℝ) = b.re + s.re by rw [hs]; ring] at H
  have H' := H.trans (mul_le_mul_of_nonneg_right ((h s.im).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [abs_nonneg s.im]) hr) hC.le)) hG.le)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
  apply (le_div_iff₀ (mul_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)))).mpr
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  rw [barnesIntegrand_def, one_cpow, mul_one] at H'
  convert mul_le_mul_of_nonneg_right H' (Real.rpow_nonneg hx.le s.re) using 1 <;> ring

/-- **Absolute convergence of the Mellin–Barnes integral for the regularized `₁F₂(1; a, b; ·)`.**
Let `x ≥ 0`, let `c` be real and not an integer, and let `2 < Re a + Re b + 2 c`. Then
`π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * x ^ s` is absolutely integrable along the line
`Re s = c`. -/
theorem integrable_mellinBarnes_one_pair {x c : ℝ} (hx : 0 ≤ x) (hc : ∀ k : ℤ, c ≠ k)
    (habc : 2 < a.re + b.re + 2 * c) :
    Integrable fun y : ℝ ↦ π / sin (π * (c + y * I)) *
      (Gamma (a + (c + y * I)) * Gamma (b + (c + y * I)))⁻¹ * (x : ℂ) ^ (c + y * I) := by
  simp only [← barnesIntegrand_def]
  have hcont := continuous_barnesIntegrand_vertical a b x hc
  refine hcont.locallyIntegrable.integrable_of_isBigO_one_add_norm_rpow_neg
    (r := a.re + b.re + 2 * c - 1) (by simp; linarith) ?_
  rw [show -(a.re + b.re + 2 * c - 1) = 1 - a.re - b.re - 2 * c by ring]
  exact isBigO_barnesIntegrand_vertical a b hx c

/-- The integrand is integrable on the lines `Re s = c + n`, `n ∈ ℕ`. -/
private theorem integrable_barnesIntegrand_add_natCast {x c : ℝ} (hx : 0 ≤ x)
    (hc : ∀ k : ℤ, c ≠ k) (n : ℕ) (habc : 2 < a.re + b.re + 2 * (c + n)) :
    Integrable fun y : ℝ ↦ barnesIntegrand a b x (c + y * I + n) := by
  simp only [ofReal_add_mul_I_add_natCast]
  refine integrable_mellinBarnes_one_pair hx ?_ habc
  simpa only [one_mul, Int.cast_natCast] using
    TauCeti.add_mul_intCast_ne (p := 1) (c := c) (by simpa using hc) n

/-- The integrals along the lines `Re s = c + n` tend to `0`. -/
private theorem tendsto_integral_line (a b : ℂ) {x c : ℝ} (hx : 0 ≤ x) (hc : ∀ k : ℤ, c ≠ k) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, barnesIntegrand a b x (c + y * I + n)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 + |a.re| + |b.re| + |c|)
  have hlim : Tendsto (fun n : ℕ ↦ (∫ y : ℝ, ‖barnesIntegrand a b x (c + y * I + m)‖) *
      (‖(x : ℂ)‖ ^ (n - m) / (n - m)!)) atTop (𝓝 0) := by
    simpa using ((FloorSemiring.tendsto_pow_div_factorial_atTop ‖(x : ℂ)‖).comp
      (tendsto_sub_atTop_nat m)).const_mul _
  have habc : 2 < a.re + b.re + 2 * (c + m) := by
    linarith [neg_abs_le a.re, neg_abs_le b.re, neg_abs_le c, abs_nonneg a.re, abs_nonneg b.re,
      abs_nonneg c]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((integrable_barnesIntegrand_add_natCast hx hc m habc).norm.mul_const _)
    (.of_forall fun y ↦ ?_)
  have hnm : (c : ℂ) + y * I + n = c + y * I + m + (n - m : ℕ) := by rw [Nat.cast_sub hn]; ring
  rw [hnm]
  refine norm_mellinBarnes_one_pair_add_natCast_le ?_ ?_ _ <;>
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, natCast_re] <;>
    linarith [neg_abs_le a.re, neg_abs_le b.re, neg_abs_le c, abs_nonneg a.re, abs_nonneg b.re]

/-- The line shifted by `n` to the right crosses the poles `0, …, n - 1`. -/
private theorem integral_line_sub {x c : ℝ} (hx : 0 < x) (hc : -1 < c) (hc0 : c < 0)
    (habc : 2 < a.re + b.re + 2 * c) (n : ℕ) :
    (∫ y : ℝ, barnesIntegrand a b x (c + y * I + n)) - ∫ y : ℝ, barnesIntegrand a b x (c + y * I) =
      2 * π * ∑ k ∈ Finset.range n, (Gamma (a + k))⁻¹ * (Gamma (b + k))⁻¹ * (-(x : ℂ)) ^ k := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hd := differentiableOn_barnesIntegrand_strip a b x hc hc0 n
  obtain ⟨C, hC0, hC'⟩ := exists_norm_mellinBarnes_one_pair_le a b hx.le c (c + n) one_pos
  have hC (s : ℂ) (hs : s.re ∈ Icc c (c + n)) (hy : 1 ≤ |s.im|) :
      ‖barnesIntegrand a b x s‖ ≤ C * (1 + |s.im|) ^ (-(a.re + b.re + 2 * c - 1)) :=
    (hC' s hs hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [abs_nonneg s.im]) (by linarith [hs.1])) hC0.le)
  have hB : Tendsto (fun T : ℝ ↦ C * (1 + |T|) ^ (-(a.re + b.re + 2 * c - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := a.re + b.re + 2 * c - 1) (by linarith)).comp
      (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_abs_atTop_atTop)).const_mul C
  have hi (m : ℕ) := integrable_barnesIntegrand_add_natCast (a := a) (b := b) hx.le
    (ne_intCast_of_mem_Ioo_neg_one_zero ⟨hc, hc0⟩) m
    (by linarith [m.cast_nonneg (α := ℝ)])
  have h := TauCeti.Contour.integral_vertical_sub_eq_two_pi_mul_sum_residue_of_norm_le
    (barnesIntegrand a b x) (d := c) (c := c + n) (by simp) (poles n)
    (fun p hp ↦ (re_mem_of_mem_poles hc hc0 hp).2) hd.continuousOn
    (hd.mono fun s hs ↦ ⟨⟨hs.1.1.le, hs.1.2.le⟩, hs.2⟩)
    (by simpa only [ofReal_add_mul_I_add_natCast] using hi n) (by simpa using hi 0) hB (by
      filter_upwards [eventually_ge_atTop 1] with T hT t ht
      have hT' : 1 ≤ |T| := hT.trans (le_abs_self T)
      exact ⟨by simpa using hC (t + T * I) (by simpa using ht) (by simpa using hT'),
        by simpa using hC (t - T * I) (by simpa using ht) (by simpa using hT')⟩)
  rw [sum_poles hx0] at h
  simpa only [ofReal_add_mul_I_add_natCast] using h

/-- **Mellin–Barnes integral for the regularized `₁F₂(1; a, b; ·)`.** Let `x > 0`, `-1 < c < 0` and
`2 < Re a + Re b + 2 c`. Then
`∫ y, π / sin (π s) * (Γ(a + s) Γ(b + s))⁻¹ * x ^ s = -2π 𝐅₁₂(a, b; -x)` with `s = c + iy`. -/
theorem integral_mellinBarnes_one_pair {x c : ℝ} (hx : 0 < x) (hc : -1 < c) (hc0 : c < 0)
    (habc : 2 < a.re + b.re + 2 * c) :
    ∫ y : ℝ, π / sin (π * (c + y * I)) *
      (Gamma (a + (c + y * I)) * Gamma (b + (c + y * I)))⁻¹ * (x : ℂ) ^ (c + y * I) =
        -2 * π * regularizedHGFun {1} {a, b} (-x) := by
  simp only [← barnesIntegrand_def]
  have h := tendsto_nhds_unique
    (((tendsto_integral_line a b hx.le (ne_intCast_of_mem_Ioo_neg_one_zero ⟨hc, hc0⟩)).sub_const
      _).congr (integral_line_sub (a := a) (b := b) hx hc hc0 habc))
    ((hasSum_terms a b x).tendsto_sum_nat.const_mul (2 * π : ℂ))
  linear_combination -h

end Complex
