/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Pow.Exp.Weight
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Window

/-!
# Edge estimates for the Riemann zeta Perron contour

Reflect the logarithmic derivative into the right half-plane. The digamma term then has
logarithmic growth, while cotangent is bounded high on the horizontal sides and uniformly
on the half-integer vertical sides, which avoid the trivial zeros. These estimates bound the
two horizontal errors at a common safe height and make the far-left vertical integral vanish.

See H. Davenport, *Multiplicative Number Theory*, 3rd ed., §17, for the Perron rectangle.
-/

public section

open Complex Filter Set
open scoped Topology

namespace TauCeti

private theorem norm_logDeriv_riemannZeta_reflected_le {s : ℂ} (hs : s.re ≤ -1 / 2)
    (hint : ∀ n : ℤ, s ≠ n) :
    ‖logDeriv riemannZeta s‖ ≤ -(logDeriv riemannZeta ((3 / 2 : ℝ) : ℂ)).re +
      ‖Complex.log (2 * Real.pi)‖ + (5 + Real.pi + Real.log (‖s‖ + 2)) +
      ‖(Real.pi : ℂ) / 2 * cot (Real.pi * s / 2)‖ := by
  have hr : (3 / 2 : ℝ) ≤ (1 - s).re := by simp; linarith
  have hne : ∀ n : ℤ, 1 - s ≠ n := by
    intro n hn
    apply hint (1 - n)
    push_cast
    linear_combination -hn
  have hζ := riemannZeta_ne_zero_of_one_lt_re (show 1 < (1 - s).re by linarith)
  have h := logDeriv_riemannZeta_one_sub hne hζ
  have ht : (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 := by ring
  rw [ht, tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, ← cot_eq_cos_div_sin,
    sub_sub_cancel] at h
  have hright := (1 : DirichletCharacter ℂ 1).norm_logDeriv_LFunction_le_of_le_re
    (by norm_num : (1 : ℝ) < 3 / 2) hr
  rw [DirichletCharacter.LFunction_modOne_eq] at hright
  have harg : |arg (1 - s)| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hψ := norm_digamma_sub_log_le_of_abs_arg_le (s := 1 - s) (δ := Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) (by linarith only [harg])
  norm_num [Real.cos_pi_div_two] at hψ
  have h1 : 1 ≤ ‖1 - s‖ := by linarith [re_le_norm (1 - s)]
  have hlog : ‖Complex.log (1 - s)‖ ≤ Real.log (‖s‖ + 2) + Real.pi := by
    calc
      _ ≤ _ := norm_le_abs_re_add_abs_im _
      _ ≤ _ := by
        rw [log_re, log_im, abs_of_nonneg (Real.log_nonneg h1)]
        exact add_le_add (Real.log_le_log (by positivity) (by
          linarith [norm_sub_le (1 : ℂ) s, norm_one (α := ℂ)])) (abs_arg_le_pi _)
  have hψ' : ‖digamma (1 - s)‖ ≤ 5 + Real.pi + Real.log (‖s‖ + 2) := by
    have hd := norm_add_le (digamma (1 - s) - Complex.log (1 - s)) (Complex.log (1 - s))
    rw [sub_add_cancel] at hd
    linarith [hψ.trans (div_le_self (by norm_num : (0 : ℝ) ≤ 5) h1)]
  have he : logDeriv riemannZeta s = -logDeriv riemannZeta (1 - s) +
      Complex.log (2 * Real.pi) - digamma (1 - s) + Real.pi / 2 * cot (Real.pi * s / 2) := by
    linear_combination h
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _)
  exact add_le_add ((norm_add_le _ _).trans (by rw [norm_neg]; gcongr)) hψ'

private theorem norm_cot_riemannZeta_left_abscissa_le (M : ℕ) (t : ℝ) :
    ‖cot ((Real.pi : ℂ) * (-(2 * (M : ℝ) + 1 / 2 : ℝ) + t * I) / 2)‖ ≤ 4 := by
  let z : ℂ := (Real.pi : ℂ) * (-(2 * (M : ℝ) + 1 / 2 : ℝ) + t * I) / 2
  have hz : z.re = -Real.pi / 4 + Int.cast (R := ℝ) (-(M : ℤ)) * Real.pi := by
    dsimp [z]
    simp [Complex.div_ofNat_re, Complex.mul_re]
    ring
  have hs : |Real.sin z.re| = Real.sqrt 2 / 2 := by
    rw [hz, Real.sin_add_int_mul_pi _ (-(M : ℤ)), abs_mul, abs_neg_one_zpow, one_mul,
      neg_div, Real.sin_neg, abs_neg, Real.sin_pi_div_four, abs_of_nonneg (by positivity)]
  have hc : ‖cos z‖ ≤ Real.exp |z.im| := by
    simpa [sin_pi_div_two_sub] using norm_sin_le_exp_abs_im ((Real.pi : ℂ) / 2 - z)
  have hs' : (1 / 2 : ℝ) ≤ |Real.sin z.re| := by
    rw [hs]
    linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have hsin : Real.sin z.re ≠ 0 := by intro h; norm_num [h] at hs'
  calc
    ‖cot z‖ = ‖cos z‖ * ‖(sin z)⁻¹‖ := by rw [cot_eq_cos_div_sin, div_eq_mul_inv, norm_mul]
    _ ≤ Real.exp |z.im| * (2 / |Real.sin z.re| * Real.exp (-|z.im|)) :=
      mul_le_mul hc (norm_inv_sin_le hsin) (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 / |Real.sin z.re| := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
    _ ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)

/-- On the negative half-integer lines used to shift the Perron contour, and on the far-left
part of horizontal lines of height at least two, the logarithmic derivative has uniform
logarithmic growth in `‖s‖`. -/
theorem exists_norm_logDeriv_riemannZeta_le_on_left_perron_edges :
    ∃ C > 0, ∀ s : ℂ, s.re ≤ -1 / 2 →
      (2 ≤ |s.im| ∨ ∃ M : ℕ, s.re = -(2 * (M : ℝ) + 1 / 2)) →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.log (‖s‖ + 2) := by
  let A := 2 * Real.pi / (1 - Real.exp (-2 * Real.pi)) + Real.pi
  let B := |(logDeriv riemannZeta ((3 / 2 : ℝ) : ℂ)).re| +
    ‖Complex.log (2 * Real.pi)‖ + 5 + Real.pi + (A + 4 * Real.pi)
  have hA : 0 ≤ A := by
    dsimp [A]
    have := Real.exp_lt_one_iff.mpr (show -2 * Real.pi < 0 by linarith [Real.pi_pos])
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + B / Real.log 2, by positivity, fun s hs hedge ↦ ?_⟩
  have hi : ∀ n : ℤ, s ≠ n := by
    intro n hn
    rcases hedge with hh | ⟨M, hM⟩
    · norm_num [hn] at hh
    · have hn' : s.re = n := by simp [hn]
      have he : ((2 * n + 4 * (M : ℤ)) : ℝ) = -1 := by push_cast; linarith
      have he' : 2 * n + 4 * (M : ℤ) = -1 := by exact_mod_cast he
      omega
  have hcot : ‖(Real.pi : ℂ) / 2 * cot (Real.pi * s / 2)‖ ≤ A + 4 * Real.pi := by
    rcases hedge with hh | ⟨M, hM⟩
    · have hAbs : 1 ≤ |(s / 2).im| := by
        rw [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hcot : ‖(Real.pi : ℂ) * cot (Real.pi * (s / 2))‖ ≤ A := by
        rcases le_abs.mp hAbs with h | h
        · simpa [A] using norm_pi_mul_cot_pi_mul_le (by norm_num) h
        · simpa [A, cot_neg, mul_neg] using
            (norm_pi_mul_cot_pi_mul_le (u := -(s / 2)) (t := 1) (by norm_num)
              (by rwa [neg_im]))
      have he : (Real.pi : ℂ) / 2 * cot (Real.pi * s / 2) =
          (Real.pi * cot (Real.pi * (s / 2))) / 2 := by rw [mul_div_assoc]; ring
      rw [he, norm_div, Complex.norm_two]
      linarith [div_le_self (norm_nonneg ((Real.pi : ℂ) * cot (Real.pi * (s / 2))))
        (by norm_num : (1 : ℝ) ≤ 2), Real.pi_pos]
    · have he : s = -(↑(2 * (M : ℝ) + 1 / 2) : ℂ) + s.im * I := by
        apply Complex.ext <;> simp [hM]
      have hb := norm_cot_riemannZeta_left_abscissa_le M s.im
      rw [← he] at hb
      rw [norm_mul, norm_div, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ Real.pi / 2 by positivity), Real.pi_pos]
  refine (norm_logDeriv_riemannZeta_reflected_le hs hi).trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (le_add_of_nonneg_left (norm_nonneg s)))
    (div_nonneg hB hlog.le)
  rw [div_mul_cancel₀ _ hlog.ne'] at hh
  rw [add_mul, one_mul]
  dsimp only [B] at hh
  linarith [neg_le_abs (logDeriv riemannZeta ((3 / 2 : ℝ) : ℂ)).re]

/-- The integral on the far-left vertical edge of a Riemann zeta Perron rectangle tends to
zero at each fixed height. The abscissa runs through `−(2M + 1/2)`, away from the trivial zeros. -/
theorem tendsto_integral_riemannZeta_perron_left {x : ℝ} (hx : 1 < x) (T : ℝ) :
    Tendsto (fun M : ℕ ↦ ∫ t in -T..T,
      let s : ℂ := -(↑(2 * (M : ℝ) + 1 / 2) : ℂ) + t * I;
      -logDeriv riemannZeta s * ((x : ℂ) ^ s / s)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_logDeriv_riemannZeta_le_on_left_perron_edges
  have hp : Tendsto (fun M : ℕ ↦ x ^ (-(2 * (M : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    apply (tendsto_rpow_atBot_of_base_gt_one x hx).comp
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (1 / 2) h)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (g := fun M : ℕ ↦ (3 * C * |T - -T|) * x ^ (-(2 * (M : ℝ) + 1 / 2)))
    (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ?_
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
      (C := 3 * C * x ^ (-(2 * (M : ℝ) + 1 / 2))) (f := fun t ↦
        let s : ℂ := -(↑(2 * (M : ℝ) + 1 / 2) : ℂ) + t * I;
        -logDeriv riemannZeta s * ((x : ℂ) ^ s / s))
    refine h (fun t _ ↦ ?_) |>.trans_eq (by ring)
    let s : ℂ := -(↑(2 * (M : ℝ) + 1 / 2) : ℂ) + t * I
    have hr : s.re = -(2 * (M : ℝ) + 1 / 2) := by simp [s]
    have hre : s.re ≤ -1 / 2 := by rw [hr]; linarith [M.cast_nonneg (α := ℝ)]
    have hn : (1 / 2 : ℝ) ≤ ‖s‖ := by
      linarith [(neg_le_abs s.re).trans (abs_re_le_norm s)]
    have hl : Real.log (‖s‖ + 2) ≤ 3 * ‖s‖ := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ‖s‖ + 2)]
    have hb : ‖logDeriv riemannZeta s‖ ≤ 3 * C * ‖s‖ := by
      exact (hbound s hre (Or.inr ⟨M, hr⟩)).trans
        ((mul_le_mul_of_nonneg_left hl hC.le).trans_eq (by ring))
    dsimp only
    rw [norm_mul, norm_neg, norm_div, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
    calc
      _ ≤ (3 * C * ‖s‖) * (x ^ s.re / ‖s‖) := by gcongr
      _ = _ := by rw [hr]; field_simp [show ‖s‖ ≠ 0 by linarith]
  · simpa only [mul_zero] using hp.const_mul (3 * C * |T - -T|)

-- Divide by the Perron denominator before extending the safe-height estimate to the left.
private theorem norm_logDeriv_riemannZeta_div_le_left_horizontal {s : ℂ} {T B : ℝ}
    (hT : 2 ≤ T) (hn : T ≤ |s.im|) (hs : s.re ≤ 0)
    (hb : ‖logDeriv riemannZeta s‖ ≤ B * Real.log (‖s‖ + 2)) :
    riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s / s‖ ≤ 2 * B * Real.log (T + 2) ^ 2 / T := by
  refine ⟨?_, ?_⟩
  · intro hz
    obtain ⟨n, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hs).mp hz
    simp at hn
    linarith
  have hn' := hn.trans (abs_im_le_norm s)
  have hT₀ : 0 < T := by linarith
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb)
    (Real.log_pos (by linarith))
  have hlog : 1 ≤ Real.log (T + 2) :=
    (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three])
  have hd := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ T + 2 by
    linarith [Real.exp_one_lt_three])
    (show Real.exp 1 ≤ ‖s‖ + 2 by linarith [Real.exp_one_lt_three]) (add_le_add_left hn' 2)
  have hfactor : (‖s‖ + 2) / ‖s‖ ≤ 2 :=
    (div_le_iff₀ (hT₀.trans_le hn')).2 (by linarith)
  rw [norm_div]
  calc
    _ ≤ (B * Real.log (‖s‖ + 2)) / ‖s‖ := by gcongr
    _ = B * (Real.log (‖s‖ + 2) / (‖s‖ + 2)) * ((‖s‖ + 2) / ‖s‖) := by field_simp
    _ ≤ B * (Real.log (T + 2) / (T + 2)) * 2 := by gcongr
    _ ≤ 2 * B * Real.log (T + 2) ^ 2 / T := by
      rw [show B * (Real.log (T + 2) / (T + 2)) * 2 =
        (2 * B * Real.log (T + 2)) / (T + 2) by ring]
      gcongr
      · nlinarith
      · linarith

private theorem exists_riemannZeta_perron_safe_height :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T → ∃ H ∈ Icc T (T + 1),
      ∀ t : ℝ, |t| = H → ∀ σ : ℝ,
      let s : ℂ := σ + t * I
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s / s‖ ≤ C * Real.log (T + 2) ^ 2 / T := by
  obtain ⟨A, hA⟩ := riemannZeta_safe_height
  obtain ⟨B, hB, hleft⟩ := exists_norm_logDeriv_riemannZeta_le_on_left_perron_edges
  let D := |(logDeriv riemannZeta (2 : ℂ)).re|
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨|A| + 2 * B + D, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨H, hH, hnear⟩ := hA T hT
  refine ⟨H, hH, fun t ht σ ↦ ?_⟩
  let s : ℂ := σ + t * I
  have him : |s.im| = H := by simpa [s]
  have hr : s.re = σ := by simp [s]
  have hn : T ≤ ‖s‖ := hH.1.trans (him ▸ abs_im_le_norm s)
  have hT₀ : 0 < T := by linarith
  by_cases hσ : σ ≤ 2
  swap
  · have hre : 2 ≤ s.re := by rw [hr]; exact le_of_not_ge hσ
    have hb := (1 : DirichletCharacter ℂ 1).norm_logDeriv_LFunction_le_of_le_re
      (by norm_num : (1 : ℝ) < 2) hre
    rw [DirichletCharacter.LFunction_modOne_eq] at hb
    have hb' : ‖logDeriv riemannZeta s‖ ≤ D := hb.trans (neg_le_abs _)
    have hl : 1 ≤ Real.log (T + 2) :=
      (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_three])
    refine ⟨riemannZeta_ne_zero_of_one_lt_re (by linarith), ?_⟩
    rw [norm_div]
    refine (div_le_div₀ (by positivity) hb' hT₀ hn).trans ?_
    refine div_le_div_of_nonneg_right ?_ hT₀.le
    exact (le_add_of_nonneg_left (by positivity : 0 ≤ |A| + 2 * B)).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  by_cases hσ' : -1 ≤ σ
  · have hm : s ∈ ({(σ : ℂ) + (H : ℂ) * I, (σ : ℂ) - (H : ℂ) * I} : Set ℂ) := by
      rcases abs_choice t with he | he
      · simp [s, ← ht, he]
      · simp [s, ← ht, he, sub_eq_add_neg]
    have hb : ‖logDeriv riemannZeta s‖ ≤ A * Real.log (T + 2) ^ 2 := by
      simpa only [logDeriv_apply] using (hnear σ hσ' hσ s hm).2
    refine ⟨(hnear σ hσ' hσ s hm).1, ?_⟩
    rw [norm_div]
    exact (div_le_div₀ ((norm_nonneg _).trans hb) hb hT₀ hn).trans (by
      gcongr
      linarith [le_abs_self A])
  have hs : s.re ≤ -1 / 2 := by rw [hr]; linarith
  have hTs : T ≤ |s.im| := him ▸ hH.1
  have hz := norm_logDeriv_riemannZeta_div_le_left_horizontal hT hTs (by linarith : s.re ≤ 0)
    (hleft s hs (Or.inl (hT.trans hTs)))
  refine ⟨hz.1, hz.2.trans ?_⟩
  gcongr
  linarith [abs_nonneg A]

/-- At a common safe height, the top and bottom Perron integrals for `ζ` are bounded
uniformly in the left abscissa. Both horizontal lines avoid the zeros of `ζ`. -/
theorem exists_norm_integral_riemannZeta_perron_horizontal_le :
    ∃ C > 0, ∀ T : ℝ, 2 ≤ T → ∃ H ∈ Icc T (T + 1),
      ∀ t : ℝ, |t| = H →
        (∀ σ : ℝ, riemannZeta (σ + t * I) ≠ 0) ∧
        ∀ {x a c : ℝ}, 1 < x → a ≤ c →
          ‖∫ σ in a..c, let s : ℂ := σ + t * I;
              -logDeriv riemannZeta s * ((x : ℂ) ^ s / s)‖ ≤
            C * Real.log (T + 2) ^ 2 / T *
              (x ^ c * ((Real.log x)⁻¹ + (Real.log x)⁻¹ ^ 2)) := by
  obtain ⟨C, hC, hheight⟩ := exists_riemannZeta_perron_safe_height
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  obtain ⟨H, hH, hbound⟩ := hheight T hT
  refine ⟨H, hH, fun t ht ↦ ⟨fun σ ↦ (hbound t ht σ).1, ?_⟩⟩
  intro x a c hx hac
  let D := C * Real.log (T + 2) ^ 2 / T
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcont : Continuous (fun σ : ℝ ↦ D * (x ^ σ * (1 + c - σ))) := by
    exact continuous_const.mul ((Real.continuous_const_rpow (by linarith)).mul (by fun_prop))
  calc
    _ ≤ ∫ σ in a..c, D * (x ^ σ * (1 + c - σ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hac
        (Eventually.of_forall fun σ hσ ↦ ?_) (hcont.intervalIntegrable _ _)
      let s : ℂ := σ + t * I
      have he : -logDeriv riemannZeta s * ((x : ℂ) ^ s / s) =
          -(logDeriv riemannZeta s / s) * (x : ℂ) ^ s := by ring
      dsimp only
      rw [he, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx),
        show s.re = σ by simp [s]]
      exact (mul_le_mul_of_nonneg_right (hbound t ht σ).2 (by positivity)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith [hσ.2])) hD)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Real.intervalIntegral_rpow_mul_one_add_sub_le hx hac) hD

end TauCeti
