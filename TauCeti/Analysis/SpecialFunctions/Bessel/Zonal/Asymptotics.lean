/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.PolarAngle
import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.JY

/-!
# Asymptotics and decay of zonal Bessel functions

For `n ≥ 2`, Hankel's expansion of the Bessel function `J_{n/2-1}` gives the leading
oscillatory term of the zonal Bessel function `Ω_n(z, 1)` as `z → +∞`, and a decay bound
`(1 + z) ^ (-(n - 1) / 2)` on the whole nonnegative axis. These estimates give the asymptotics
and decay of the Fourier transform of the unit sphere.

## Main results

* `TauCeti.isBigO_besselZonal_sub_cos`: the leading asymptotic term.
* `TauCeti.exists_norm_besselZonal_le`: the decay bound.

## References

* DLMF, §10.7(i), formula 10.7.8.
-/

public section

noncomputable section

open Asymptotics Complex Filter
open scoped Real Topology

namespace TauCeti

private theorem besselZonal_radial_eq {n : ℕ} {z : ℝ} (hz : 0 < z) :
    besselZonal n (z : ℂ) 1 =
      ((Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) *
        besselJ ((n : ℂ) / 2 - 1) (z : ℂ) := by
  have hs : (z : ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff, hz]
  rw [besselZonal_eq_gamma_mul_cpow_mul_besselJ_of_mem_slitPlane_of_pos hs zero_lt_one]
  simp only [Complex.ofReal_one, mul_one]
  push_cast
  rw [Complex.ofReal_cpow (by positivity : 0 ≤ 2 / z), ← Complex.Gamma_ofReal]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one]

private theorem coefficient_eq {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ ((n : ℝ) / 2 - 1) *
        (2 / (π * z)) ^ (1 / 2 : ℝ) =
      Probability.polarConstant n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2) * z ^ (-(((n : ℝ) - 1) / 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hπ : 0 < π := Real.pi_pos
  have h2 : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hz' : z ^ (-(((n : ℝ) - 1) / 2)) =
      (z ^ ((n : ℝ) / 2 - 1))⁻¹ * (z ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hz.le, ← Real.rpow_neg hz.le, ← Real.rpow_add hz]
    congr 1
    ring
  rw [Probability.polarConstant_def, h2, hz',
    Real.div_rpow (by norm_num) hz.le, Real.div_rpow (by norm_num) (by positivity),
    Real.mul_rpow hπ.le hz.le, ← Real.sqrt_eq_rpow π]
  field_simp

private theorem besselZonal_sub_cos_eq {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    besselZonal n (z : ℂ) 1 -
        ((Probability.polarConstant n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
          Real.Gamma (((n : ℝ) - 1) / 2) * z ^ (-(((n : ℝ) - 1) / 2)) *
            Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℝ) : ℂ) =
      ((Real.Gamma ((n : ℝ) / 2) *
      (2 / z) ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) * (besselJ ((n : ℂ) / 2 - 1) (z : ℂ) -
        (((2 / (π * z)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℂ)) := by
  rw [besselZonal_radial_eq hz, ← coefficient_eq hn hz]
  push_cast
  ring

/-- **Leading asymptotics of the zonal Bessel function.** For `n ≥ 2`, as `z → +∞`,
`Ω_n(z, 1)` equals
`c_n 2^((n-1)/2) Γ((n-1)/2) z^(-(n-1)/2) cos (z - (n-1)π/4)`
up to an error `O(z^(-(n+1)/2))`. -/
theorem isBigO_besselZonal_sub_cos {n : ℕ} (hn : 2 ≤ n) :
    (fun z : ℝ ↦ besselZonal n (z : ℂ) 1 -
      ((Probability.polarConstant n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2) * z ^ (-(((n : ℝ) - 1) / 2)) *
          Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℝ) : ℂ))
      =O[atTop] fun z : ℝ ↦ z ^ (-(((n : ℝ) + 1) / 2)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.1
    (Complex.isBigO_besselJ_ofReal_sub_cos ((n : ℂ) / 2 - 1))
  refine isBigO_iff.2 ⟨|C| * |Real.Gamma ((n : ℝ) / 2)| *
      (2 : ℝ) ^ ((n : ℝ) / 2 - 1), ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with z hCz hz
  let W : ℝ := Real.Gamma ((n : ℝ) / 2) * (2 / z) ^ ((n : ℝ) / 2 - 1)
  have hphase :
      (z : ℂ) - ((n : ℂ) / 2 - 1) * π / 2 - π / 4 =
        ((z - ((n : ℝ) - 1) * π / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  have hB : (2 / ((π : ℂ) * z)) ^ (1 / 2 : ℂ) =
      (((2 / (π * z)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [hphase, hB, ← Complex.ofReal_cos] at hCz
  have hdiff := besselZonal_sub_cos_eq hn hz
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)] at hCz
  have hW : |W| = |Real.Gamma ((n : ℝ) / 2)| * (2 / z) ^ ((n : ℝ) / 2 - 1) := by
    dsimp [W]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hpow :
      (2 / z) ^ ((n : ℝ) / 2 - 1) * z ^ (-(3 / 2) : ℝ) =
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * z ^ (-(((n : ℝ) + 1) / 2)) := by
    rw [Real.div_rpow (by norm_num) hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le,
      mul_assoc, ← Real.rpow_add hz]
    congr 2
    ring
  calc
    |W| * ‖besselJ ((n : ℂ) / 2 - 1) (z : ℂ) -
        (((2 / (π * z)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          (Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℂ)‖
      ≤ |W| * (|C| * z ^ (-(3 / 2) : ℝ)) := by
        gcongr
        exact hCz.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (Real.rpow_nonneg hz.le _))
    _ = |C| * |Real.Gamma ((n : ℝ) / 2)| * (2 : ℝ) ^ ((n : ℝ) / 2 - 1) *
          z ^ (-(((n : ℝ) + 1) / 2)) := by
        rw [hW]
        linear_combination
          (|C| * |Real.Gamma ((n : ℝ) / 2)|) * hpow

private theorem norm_besselZonal_le_of_one_le {n : ℕ} (hn : 2 ≤ n) {z C : ℝ}
    (hz1 : 1 ≤ z)
    (hcz : ‖besselZonal n (z : ℂ) 1 -
      ((Probability.polarConstant n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2) * z ^ (-(((n : ℝ) - 1) / 2)) *
          Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℝ) : ℂ)‖ ≤
        C * ‖z ^ (-(((n : ℝ) + 1) / 2))‖) :
    ‖besselZonal n (z : ℂ) 1‖ ≤
      (|C| + |Probability.polarConstant n * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2)|) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2) *
          (1 + z) ^ (-(((n : ℝ) - 1) / 2)) := by
  -- Compare the remainder and the leading term on z ≥ 1, then replace z by 1 + z.
  set α : ℝ := ((n : ℝ) - 1) / 2
  set K : ℝ := Probability.polarConstant n * (2 : ℝ) ^ α *
    Real.Gamma (((n : ℝ) - 1) / 2)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < α := by dsimp [α]; linarith
  have h1z : 0 < 1 + z := by linarith
  have hz0 : 0 < z := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz0.le (-(((n : ℝ) + 1) / 2)))] at hcz
  have hsmallpow :
      z ^ (-(((n : ℝ) + 1) / 2)) ≤ z ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hz1 (by dsimp [α]; linarith)
  have hmain :
      ‖((K * z ^ (-α) * Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℝ) : ℂ)‖ ≤
        |K| * z ^ (-α) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have htriangle := norm_sub_norm_le (besselZonal n (z : ℂ) 1)
    ((K * z ^ (-α) * Real.cos (z - ((n : ℝ) - 1) * π / 4) : ℝ) : ℂ)
  have hbound : ‖besselZonal n (z : ℂ) 1‖ ≤ (|C| + |K|) * z ^ (-α) := by
    have h1 : C * z ^ (-(((n : ℝ) + 1) / 2)) ≤ |C| * z ^ (-α) := by
      calc C * z ^ (-(((n : ℝ) + 1) / 2))
          ≤ |C| * z ^ (-(((n : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hz0.le _)
        _ ≤ |C| * z ^ (-α) :=
            mul_le_mul_of_nonneg_left hsmallpow (abs_nonneg C)
    linarith [htriangle, hcz, hmain, h1]
  have hcompare : z ^ (-α) ≤ (2 : ℝ) ^ α * (1 + z) ^ (-α) := by
    have hle : (1 + z) / 2 ≤ z := by linarith
    have := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + z) / 2 by positivity) hle
      (show -α ≤ 0 by linarith)
    refine this.trans_eq ?_
    rw [Real.div_rpow h1z.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  calc ‖besselZonal n (z : ℂ) 1‖ ≤ (|C| + |K|) * z ^ (-α) := hbound
    _ ≤ (|C| + |K|) * ((2 : ℝ) ^ α * (1 + z) ^ (-α)) :=
      mul_le_mul_of_nonneg_left hcompare (by positivity)
    _ = (|C| + |K|) * (2 : ℝ) ^ α * (1 + z) ^ (-α) := by ring

/-- **Decay of the zonal Bessel function.** `|Ω_n(z, 1)| ≤ C (1 + z) ^ (-(n - 1) / 2)` for all
`z ≥ 0`. For `n ≤ 1` the exponent is nonnegative and the bound is `|Ω_n| ≤ 1`. -/
theorem exists_norm_besselZonal_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z →
      ‖besselZonal n (z : ℂ) 1‖ ≤ C * (1 + z) ^ (-(((n : ℝ) - 1) / 2)) := by
  rcases lt_or_ge n 2 with hn | hn
  · refine ⟨1, zero_le_one, fun z hz ↦ ?_⟩
    have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    rw [one_mul]
    exact (norm_besselZonal_le_one n (lam := (z : ℂ)) (by simp) 1).trans
      (Real.one_le_rpow (by linarith) (by linarith))
  set α : ℝ := ((n : ℝ) - 1) / 2
  set K : ℝ := Probability.polarConstant n * (2 : ℝ) ^ α *
    Real.Gamma (((n : ℝ) - 1) / 2)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 0 < α := by dsimp [α]; linarith
  obtain ⟨C, hC⟩ := isBigO_iff.1 (isBigO_besselZonal_sub_cos hn)
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 hC
  set R : ℝ := max Z 1
  have hR : 1 ≤ R := le_max_right _ _
  let D : ℝ := (|C| + |K|) * (2 : ℝ) ^ α
  let F : ℝ := (1 + R) ^ α
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max D F, le_max_of_le_left hD, fun z hz ↦ ?_⟩
  have h1z : 0 < 1 + z := by linarith
  rcases le_or_gt R z with hlarge | hsmall
  · have hz1 : 1 ≤ z := hR.trans hlarge
    exact (norm_besselZonal_le_of_one_le hn hz1
      (hZ z ((le_max_left _ _).trans hlarge))).trans
        (mul_le_mul_of_nonneg_right (le_max_left D F) (by positivity))
  · have hnorm : ‖besselZonal n (z : ℂ) 1‖ ≤ 1 :=
      norm_besselZonal_le_one n (lam := (z : ℂ)) (by simp) 1
    have hle : (1 + z) ^ α ≤ (1 + R) ^ α :=
      Real.rpow_le_rpow h1z.le (by linarith) hα.le
    have hone : 1 ≤ F * (1 + z) ^ (-α) := by
      rw [Real.rpow_neg h1z.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1z _)]
      simpa [F] using hle
    exact hnorm.trans (hone.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end TauCeti
