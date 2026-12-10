/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.Growth
public import TauCeti.Analysis.MellinInversion
import Mathlib.Analysis.Meromorphic.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# Shifting Gamma-weighted Mellin inverses

Multiplication by Gamma makes polynomially growing functions integrable on regular vertical lines,
and gives uniform decay on the horizontal sides of a contour. Thus a Mellin inversion line can
be shifted across the poles of both factors, with a residue at each crossed singularity.
-/

public section

open Complex Filter Set

namespace TauCeti.HasVerticalStripGrowth

-- Put the strip-growth bound in the natural-power form used by the Gamma estimates.
private theorem norm_le_mul_pow_ceil {f : ℂ → ℂ} {z : ℂ} {C A u : ℝ}
    (hf : ‖f z‖ ≤ C * (1 + |z.im|) ^ A) (hu : 1 + |z.im| ≤ 2 * u) :
    ‖f z‖ ≤ (C * 2 ^ ⌈A⌉₊) * u ^ ⌈A⌉₊ := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hf)
    (Real.rpow_pos_of_pos (by positivity) _)
  calc
    ‖f z‖ ≤ C * (1 + |z.im|) ^ A := hf
    _ ≤ C * (1 + |z.im|) ^ ⌈A⌉₊ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le
          (le_add_of_nonneg_right (abs_nonneg z.im)) (Nat.le_ceil A)) hC
    _ ≤ C * (2 * u) ^ ⌈A⌉₊ := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Multiplication by `Γ` makes a polynomially growing function vertically integrable on any
line on which the function is continuous and `Γ` has no poles. -/
theorem verticalIntegrable_Gamma_mul {f : ℂ → ℂ} (hf : HasVerticalStripGrowth f) {σ : ℝ}
    (hσ : ∀ n : ℕ, σ ≠ -n) (hc : ContinuousOn f {s : ℂ | s.re = σ}) :
    VerticalIntegrable (fun z ↦ Gamma z * f z) σ := by
  obtain ⟨C, -, A, -, hb⟩ := hf.exists_bound_of_continuousOn (a := σ) (b := σ) (by simpa)
  have hline : Continuous fun t : ℝ ↦ f (σ + t * I) :=
    hc.comp_continuous (by fun_prop) (by simp)
  refine verticalIntegrable_Gamma_smul_of_norm_le (m := ⌈A⌉₊) (C := C * 2 ^ ⌈A⌉₊) hσ
    hline.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have ht : 1 + |t| ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  exact norm_le_mul_pow_ceil (hb (σ + t * I) (by simp)) (by simpa using ht)

/-- On a closed vertical strip, the product of `Γ` with a polynomially growing function is
bounded by `D / |Im z|` at all sufficiently large absolute heights. -/
theorem exists_norm_Gamma_mul_le_div_abs_im {f : ℂ → ℂ} (hf : HasVerticalStripGrowth f)
    (a b : ℝ) :
    ∃ D T : ℝ, 1 ≤ T ∧ ∀ z : ℂ, z.re ∈ Icc a b → T ≤ |z.im| →
      ‖Gamma z * f z‖ ≤ D / |z.im| := by
  obtain ⟨C, -, A, -, T, -, hb⟩ := hf.exists_bound (le_max_left a b)
  let m := ⌈A⌉₊
  obtain ⟨K, hK, hΓ⟩ := exists_norm_Gamma_le_div_pow_of_re_mem_Icc a b (m + 1)
  refine ⟨K * (C * 2 ^ m), max 1 T, le_max_left _ _, fun z hz ht ↦ ?_⟩
  have ht₁ := (le_max_left 1 T).trans ht
  have ht₀ : 0 < |z.im| := zero_lt_one.trans_le ht₁
  have hfn : ‖f z‖ ≤ (C * 2 ^ m) * |z.im| ^ m :=
    norm_le_mul_pow_ceil
      (hb z ⟨hz.1, hz.2.trans (le_max_right a b)⟩ ((le_max_right 1 T).trans ht)) (by linarith)
  rw [norm_mul]
  calc
    ‖Gamma z‖ * ‖f z‖ ≤ K / |z.im| ^ (m + 1) * ((C * 2 ^ m) * |z.im| ^ m) :=
      mul_le_mul (hΓ z hz ht₁) hfn (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [ht₀.ne']

/-- Shift the Mellin inversion line for `Γ · f` to the left when `f` has polynomial growth.
The finite set `S` contains all exceptional points of `f` and all Gamma poles in the closed strip;
it must be strictly between the two lines. Residues include the Mellin factor `x ^ (-z)`. -/
theorem mellinInv_Gamma_mul_eq_mellinInv_add_sum_residue {f : ℂ → ℂ}
    (hf : HasVerticalStripGrowth f) {S : Finset ℂ} {a b x : ℝ} (hab : a ≤ b) (hx : 0 ≤ x)
    (hS : ∀ z ∈ S, z.re ∈ Ioo a b)
    (hΓ : ∀ n : ℕ, -(n : ℝ) ∈ Icc a b → -(n : ℂ) ∈ S)
    (ha : ∀ z : ℂ, z.re ∈ Icc a b → z ∉ S → AnalyticAt ℂ f z)
    (hm : ∀ z ∈ S, MeromorphicAt f z) :
    mellinInv b (fun z ↦ Gamma z * f z) x = mellinInv a (fun z ↦ Gamma z * f z) x +
      ∑ z ∈ S, Contour.residue (fun w ↦ (x : ℂ) ^ (-w) * (Gamma w * f w)) z := by
  have hγ {z : ℂ} (hz : z.re ∈ Icc a b) (h : z ∉ S) : ∀ n : ℕ, z ≠ -n := by
    rintro n rfl
    exact h (hΓ n (by simpa using hz))
  have hv {σ : ℝ} (hs : σ ∈ Icc a b) (he : σ ∉ Ioo a b) :
      VerticalIntegrable (fun z ↦ Gamma z * f z) σ := by
    have hnot {z : ℂ} (hz : z.re = σ) : z ∉ S := fun h ↦ he (hz ▸ hS z h)
    refine hf.verticalIntegrable_Gamma_mul (fun n hn ↦ ?_) fun z hz ↦ ?_
    · exact hγ (z := σ) (by simpa using hs) (hnot (ofReal_re σ)) n (by exact_mod_cast hn)
    · exact (ha z (hz ▸ hs) (hnot hz)).continuousAt.continuousWithinAt
  obtain ⟨D, T, hT, hbound⟩ := hf.exists_norm_Gamma_mul_le_div_abs_im a b
  refine mellinInv_eq_mellinInv_add_sum_residue_of_norm_le (B := fun t ↦ D / t) hab hx
    (fun z hz h ↦ (analyticAt_Gamma (hγ hz h)).mul (ha z hz h))
    (fun z h ↦ (Meromorphic.Gamma z).mul (hm z h)) hS
    (hv ⟨le_rfl, hab⟩ (by simp)) (hv ⟨hab, le_rfl⟩ (by simp))
    (tendsto_const_nhds.div_atTop tendsto_id) ?_
  filter_upwards [eventually_ge_atTop T] with t ht u hu
  have ht₀ : 0 ≤ t := by linarith
  constructor
  · simpa [abs_of_nonneg ht₀] using hbound (u + t * I) (by simpa using hu)
      (by simpa [abs_of_nonneg ht₀] using ht)
  · simpa [abs_of_nonneg ht₀] using hbound (u - t * I) (by simpa using hu)
      (by simpa [abs_of_nonneg ht₀] using ht)

end TauCeti.HasVerticalStripGrowth
