/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Resonance.Basic
public import TauCeti.Analysis.ODE.DiracSystem.Resonance.Factor
import TauCeti.Analysis.ODE.DiracSystem.Constant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Checks for resonance sets and resonance-free points

* **Free case.** For the zero potential, `E(t, z) = e^{-itz}` and `E~(t, z) = -i e^{-itz}` have no
  zeros, so `T₀(s, C) = ∅`, `T₁(s, C) = (0, ∞)`, and every real point is resonance-free.
* **Heights.** A zero at `s - i / (2t)` puts `t` in `T₀(s, 1)` and outside `T₁(s, 1)`
  (`mem_resonanceTimes_diff_of_zero`); for the family `z - (s - 2i / t)`, whose only zero is
  `s - 2i / t`, every `t > 0` is in `T₀(s, 3) ∩ T₁(s, 3)`
  (`resonanceTimes_inter_lowResonanceTimes_eq_Ioi`).
* **The factor `γ`.** `γ(1) = √2 / √(sinh 2) ≈ 0.7426` (`abs_resonanceFactor_one_sub_lt`).
* **Compactly supported potentials.** For `q = c 1_{[0, T]}` every real point is resonance-free
  (`isDiracResonanceFree_indicator_const`).
* **Constant potentials.** For `q = c > 0`, which is not square-integrable, the points `s` with
  `0 < |s| < c` are resonance-free (`isDiracResonanceFree_const`). At `s = 0` the sets `T₀(0, C)`
  of `E` are bounded (`bddAbove_resonanceTimes_diracHermiteBiehler_const`), but `E~(t, ·)` has a
  zero in `Q(0, 1 / t)` for all `t ≥ 2 / c`
  (`mem_resonanceTimes_diracHermiteBiehlerDirichlet_const`), so `0` is not resonance-free
  (`not_isDiracResonanceFree_const_zero`): a definition through `E` alone would admit `0`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open MeasureTheory Set Filter Complex Topology

namespace TauCeti.Examples.DiracSystem

variable {s t : ℝ}

/-! ### The free case -/

/-- For the zero potential, `T₀(s, C) = ∅`. -/
theorem resonanceTimes_diracHermiteBiehler_zero (s : ℝ) (c : ℝ → ℝ) :
    resonanceTimes (diracHermiteBiehler 0) s c = ∅ :=
  resonanceTimes_eq_empty fun t _ z ↦ by simp [diracHermiteBiehler_zero_potential]

/-- For the zero potential, `T₁(s, C) = (0, ∞)`. -/
theorem lowResonanceTimes_diracHermiteBiehler_zero (s : ℝ) (c : ℝ → ℝ) :
    lowResonanceTimes (diracHermiteBiehler 0) s c = Ioi 0 :=
  lowResonanceTimes_eq_Ioi fun t _ z ↦ by simp [diracHermiteBiehler_zero_potential]

/-- For the zero potential, every real point is resonance-free. -/
theorem isDiracResonanceFree_zero (s : ℝ) : IsDiracResonanceFree 0 s :=
  isDiracResonanceFree_of_ae_eq_zero (T₀ := 0) (by simp) (by simp) s

/-! ### Heights of zeros -/

private theorem re_ofReal_sub_ofReal_mul_I (x y : ℝ) : ((x : ℂ) - (y : ℂ) * I).re = x := by simp

private theorem im_ofReal_sub_ofReal_mul_I (x y : ℝ) : ((x : ℂ) - (y : ℂ) * I).im = -y := by simp

/-- A zero of `F(t, ·)` at `s - i / (2t)` puts `t` in `T₀(s, 1)` and outside `T₁(s, 1)`. -/
theorem mem_resonanceTimes_diff_of_zero {F : ℝ → ℂ → ℂ} (ht : 0 < t)
    (h : F t (s - (1 / (2 * t) : ℝ) * I) = 0) :
    t ∈ resonanceTimes F s (fun _ ↦ 1) \ lowResonanceTimes F s (fun _ ↦ 1) := by
  have hle : 1 / (2 * t) ≤ 1 / t := one_div_le_one_div_of_le ht (by linarith)
  have hpos : 0 < 1 / (2 * t) := by positivity
  refine mem_resonanceTimes_diff_lowResonanceTimes ht (mem_resonanceBox.2 ⟨?_, ?_⟩) h ?_
  · rw [re_ofReal_sub_ofReal_mul_I, sub_self, abs_zero]
    positivity
  · rw [im_ofReal_sub_ofReal_mul_I, abs_neg, abs_of_pos hpos]
    exact hle
  · rw [im_ofReal_sub_ofReal_mul_I, neg_div]
    exact neg_le_neg hle

/-- For the family `F(t, z) = z - (s - 2i / t)`, every time `t > 0` belongs to both `T₀(s, 3)` and
`T₁(s, 3)`: the zero `s - 2i / t` lies in `Q(s, 3 / t)`, below the height `-1 / t`. -/
theorem resonanceTimes_inter_lowResonanceTimes_eq_Ioi (s : ℝ) :
    resonanceTimes (fun t z ↦ z - (s - (2 / t : ℝ) * I)) s (fun _ ↦ 3) ∩
      lowResonanceTimes (fun t z ↦ z - (s - (2 / t : ℝ) * I)) s (fun _ ↦ 3) = Ioi 0 := by
  refine Subset.antisymm (fun t ht ↦ resonanceTimes_subset_Ioi _ _ _ ht.1)
    fun t (ht : 0 < t) ↦ ?_
  have hpos : 0 < 2 / t := by positivity
  refine ⟨mem_resonanceTimes.2 ⟨ht, s - (2 / t : ℝ) * I, mem_resonanceBox.2 ⟨?_, ?_⟩, sub_self _⟩,
    mem_lowResonanceTimes.2 ⟨ht, fun z _ hz ↦ ?_⟩⟩
  · rw [re_ofReal_sub_ofReal_mul_I, sub_self, abs_zero]
    positivity
  · rw [im_ofReal_sub_ofReal_mul_I, abs_neg, abs_of_pos hpos]
    gcongr
    norm_num
  · rw [sub_eq_zero.1 hz, im_ofReal_sub_ofReal_mul_I, neg_div]
    exact neg_lt_neg (by gcongr; norm_num)

/-! ### The normalising factor -/

/-- `γ(1) = √2 / √(sinh 2) ≈ 0.7426`. -/
theorem abs_resonanceFactor_one_sub_lt : |resonanceFactor 1 - 0.7426| < 0.0001 := by
  have h := resonanceFactor_sq_mul_sinh one_pos
  have hγ := resonanceFactor_pos one_pos
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hl : 7.3890560 < Real.exp 2 := by rw [he]; nlinarith
  have hu : Real.exp 2 < 7.3890562 := by rw [he]; nlinarith
  have hi : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  have hil : 0.1353 < Real.exp (-2) := by nlinarith [Real.exp_pos (-2)]
  have hiu : Real.exp (-2) < 0.1354 := by nlinarith [Real.exp_pos (-2)]
  rw [mul_one, Real.sinh_eq] at h
  rw [abs_lt]
  constructor <;> by_contra! hc
  · have : resonanceFactor 1 ^ 2 ≤ 0.7425 ^ 2 := by
      gcongr
      linarith
    nlinarith
  · have : 0.7427 ^ 2 ≤ resonanceFactor 1 ^ 2 := by
      gcongr
      linarith
    nlinarith

/-! ### Compactly supported potentials -/

/-- For the potential `c 1_{[0, T]}` every real point is resonance-free. -/
theorem isDiracResonanceFree_indicator_const (c : ℂ) (T s : ℝ) :
    IsDiracResonanceFree ((Icc 0 T).indicator fun _ ↦ c) s := by
  refine isDiracResonanceFree_of_ae_eq_zero (T₀ := T)
    ((integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Icc) ?_ s
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton T)] with r hr h
  exact indicator_of_notMem (fun hrT : r ∈ Icc 0 T ↦ hr (le_antisymm hrT.2 h)) _

/-! ### Constant potentials -/

variable {c : ℝ}

/-- For a real constant potential `c` and `κ ≠ 0` with `κ² = c² - z²`,
`E(t, z) = cosh κt + (c - iz) sinh κt / κ`. -/
theorem diracHermiteBiehler_const {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracHermiteBiehler (fun _ ↦ (c : ℂ)) t z =
      cosh (t * κ) + (c - I * z) * (sinh (t * κ) / κ) := by
  rw [diracHermiteBiehler_def,
    diracFundamentalMatrix_const _ _ hκ (by simpa [← ofReal_pow] using hκ2)]
  simp only [diracCoeff_def, ofReal_re, ofReal_im, ofReal_zero, sub_zero, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, one_ne_zero,
    not_false_eq_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  ring

/-- For a real constant potential `c` and `κ ≠ 0` with `κ² = c² - z²`,
`E~(t, z) = -i (cosh κt - (c + iz) sinh κt / κ)`. -/
theorem diracHermiteBiehlerDirichlet_const {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracHermiteBiehlerDirichlet (fun _ ↦ (c : ℂ)) t z =
      -I * (cosh (t * κ) - (c + I * z) * (sinh (t * κ) / κ)) := by
  rw [diracHermiteBiehlerDirichlet_def,
    diracFundamentalMatrix_const _ _ hκ (by simpa [← ofReal_pow] using hκ2)]
  simp only [diracCoeff_def, ofReal_re, ofReal_im, ofReal_zero, sub_zero, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination -(z * (sinh (t * κ) / κ)) * I_sq

/-- Let `κ` and `w` be continuous at `s` with `Re κ(s) > 0` and `κ(s) + w(s) ≠ 0`. Then
`cosh (tκ(z)) + w(z) sinh (tκ(z)) / κ(z)` has no zeros in `Q(s, C / t)` for large `t`: at a zero,
`(κ + w) e^{2tκ} = w - κ`, where the left side grows exponentially in `t` and the right side is
bounded. -/
private theorem eventually_cosh_add_ne_zero {κ w : ℂ → ℂ} (hκ : ContinuousAt κ s)
    (hw : ContinuousAt w s) (hre : 0 < (κ s).re) (hne : κ s + w s ≠ 0) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ resonanceBox s (C / t),
      cosh (t * κ z) + w z * (sinh (t * κ z) / κ z) ≠ 0 := by
  set r := (κ s).re / 2
  set m := ‖κ s + w s‖ / 2
  set M := ‖w s - κ s‖ + 1
  have hr0 : 0 < r := by positivity
  have hm0 : 0 < m := by positivity
  have h1 : ∀ᶠ z in 𝓝 (s : ℂ), r < (κ z).re :=
    (continuous_re.continuousAt.comp hκ).eventually_const_lt (half_lt_self hre)
  have h2 : ∀ᶠ z in 𝓝 (s : ℂ), m < ‖κ z + w z‖ :=
    (hκ.add hw).norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hne))
  have h3 : ∀ᶠ z in 𝓝 (s : ℂ), ‖w z - κ z‖ < M :=
    (hw.sub hκ).norm.eventually_lt_const (lt_add_one _)
  have h4 : ∀ᶠ t : ℝ in atTop, M < m * Real.exp (t * (2 * r)) :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (by positivity))).const_mul_atTop
      hm0).eventually_gt_atTop M
  filter_upwards [eventually_resonanceBox_div_subset (h1.and (h2.and h3)) C, h4,
    eventually_ge_atTop 0] with t ht hexp ht0 z hz h0
  obtain ⟨hz1, hz2, hz3⟩ := ht hz
  have hκz : κ z ≠ 0 := fun h ↦ by simp [h] at hz1; linarith
  -- Multiply the equation by `2 κ e^{tκ}`.
  have key : (κ z + w z) * exp (t * κ z + t * κ z) = w z - κ z := by
    have hexp0 : exp (t * κ z) * exp (-(t * κ z)) = 1 := by rw [← exp_add]; simp
    have h0' : κ z * cosh (t * κ z) + w z * sinh (t * κ z) = 0 := by
      have hcancel : κ z * (sinh (t * κ z) / κ z) = sinh (t * κ z) := mul_div_cancel₀ _ hκz
      linear_combination κ z * h0 - w z * hcancel
    rw [cosh, sinh] at h0'
    rw [exp_add]
    linear_combination 2 * exp (t * κ z) * h0' + (w z - κ z) * hexp0
  have hnorm := congrArg norm key
  rw [norm_mul, norm_exp] at hnorm
  have hle : Real.exp (t * (2 * r)) ≤ Real.exp (t * κ z + t * κ z).re := by
    refine Real.exp_le_exp.2 ?_
    rw [add_re, re_ofReal_mul]
    nlinarith
  have : m * Real.exp (t * (2 * r)) ≤ ‖w z - κ z‖ := by
    rw [← hnorm]
    gcongr
  linarith

/-- The principal square root `κ(z) = √(c² - z²)` near a real `s` with `|s| < c`. -/
private theorem kappa_facts (hs : |s| < c) :
    ContinuousAt (fun z : ℂ ↦ ((c : ℂ) ^ 2 - z ^ 2) ^ (1 / 2 : ℂ)) s ∧
      ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (√(c ^ 2 - s ^ 2) : ℝ) ∧
      0 < √(c ^ 2 - s ^ 2) := by
  have hpos : 0 < c ^ 2 - s ^ 2 := by
    rw [sub_pos, sq_lt_sq, abs_of_pos ((abs_nonneg s).trans_lt hs)]
    exact hs
  refine ⟨?_, ?_, Real.sqrt_pos.2 hpos⟩
  · refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub]
    exact ofReal_mem_slitPlane.2 hpos
  · rw [Real.sqrt_eq_rpow, ofReal_cpow hpos.le]
    simp

/-- Let `|s| < c`, and let `F` be a nonzero multiple of `cosh κt + w sinh κt / κ`, for every square
root `κ` of `c² - z²`, with `w` continuous at `s` and `√(c² - s²) + w(s) ≠ 0`. Then the sets
`T₀(s, C)` of `F` are bounded. -/
private theorem bddAbove_resonanceTimes_of_eq_cosh_add {F : ℝ → ℂ → ℂ} {w : ℂ → ℂ} {a : ℂ}
    (hs : |s| < c) (ha : a ≠ 0) (hw : ContinuousAt w s)
    (hsum : ((√(c ^ 2 - s ^ 2) : ℝ) : ℂ) + w s ≠ 0)
    (hF : ∀ (t : ℝ) (z κ : ℂ), κ ≠ 0 → κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2 →
      F t z = a * (cosh (t * κ) + w z * (sinh (t * κ) / κ))) (C : ℝ) :
    BddAbove (resonanceTimes F s fun _ ↦ C) := by
  obtain ⟨hκ, hκs, hκ0⟩ := kappa_facts hs
  rw [bddAbove_resonanceTimes_iff]
  have hne0 := hκ.eventually_ne (y := 0) (by rw [hκs]; exact ofReal_ne_zero.2 hκ0.ne')
  filter_upwards [eventually_cosh_add_ne_zero hκ hw (by rw [hκs]; exact hκ0) (by rwa [hκs]) C,
    eventually_resonanceBox_div_subset hne0 C] with t ht hsub z hz
  rw [hF t z _ (hsub hz) (by rw [← cpow_nat_mul]; simp)]
  exact mul_ne_zero ha (ht z hz)

/-- For the constant potential `c > 0` and `|s| < c`, the set `T₀(s, C)` of `E` is bounded for
every `C`. This includes `s = 0`. -/
theorem bddAbove_resonanceTimes_diracHermiteBiehler_const (hs : |s| < c) (C : ℝ) :
    BddAbove (resonanceTimes (diracHermiteBiehler fun _ ↦ (c : ℂ)) s fun _ ↦ C) := by
  refine bddAbove_resonanceTimes_of_eq_cosh_add (w := fun z ↦ c - I * z) hs one_ne_zero
    (by fun_prop) (fun h ↦ ?_)
    (fun t z κ hκ hκ2 ↦ by rw [diracHermiteBiehler_const hκ hκ2, one_mul]) C
  have hre : √(c ^ 2 - s ^ 2) + c = 0 := by simpa using congrArg re h
  linarith [Real.sqrt_nonneg (c ^ 2 - s ^ 2), abs_nonneg s]

/-- For the constant potential `c > 0` and `0 < |s| < c`, the set `T~₀(s, C)` of `E~` is bounded
for every `C`. -/
theorem bddAbove_resonanceTimes_diracHermiteBiehlerDirichlet_const (hs0 : s ≠ 0) (hs : |s| < c)
    (C : ℝ) :
    BddAbove (resonanceTimes (diracHermiteBiehlerDirichlet fun _ ↦ (c : ℂ)) s fun _ ↦ C) := by
  refine bddAbove_resonanceTimes_of_eq_cosh_add (w := fun z ↦ -(c + I * z)) hs
    (neg_ne_zero.2 I_ne_zero) (by fun_prop) (fun h ↦ hs0 ?_)
    (fun t z κ hκ hκ2 ↦ by
      rw [diracHermiteBiehlerDirichlet_const hκ hκ2, neg_mul (c + I * z), ← sub_eq_add_neg]) C
  simpa using congrArg im h

/-- For the constant potential `c > 0`, the points `s` with `0 < |s| < c` are resonance-free. -/
theorem isDiracResonanceFree_const (hs0 : s ≠ 0) (hs : |s| < c) :
    IsDiracResonanceFree (fun _ ↦ (c : ℂ)) s :=
  isDiracResonanceFree_def.2 fun C _ ↦ ⟨bddAbove_resonanceTimes_diracHermiteBiehler_const hs C,
    bddAbove_resonanceTimes_diracHermiteBiehlerDirichlet_const hs0 hs C⟩

/-- If `k = √(c² + y²)` with `c, y > 0`, `t y = 1` and `t c ≥ 2`, then
`cosh (tk) ≤ (c + y) sinh (tk) / k`. -/
private theorem cosh_sub_mul_sinh_div_nonpos {k y : ℝ} (hc : 0 < c) (hy0 : 0 < y) (ht0 : 0 < t)
    (hty : t * y = 1) (htc : 2 ≤ t * c) (hk0 : 0 < k) (hk2 : k ^ 2 = c ^ 2 + y ^ 2) :
    Real.cosh (t * k) - (c + y) * (Real.sinh (t * k) / k) ≤ 0 := by
  have hck : c ≤ k := by nlinarith
  have hyc : y ≤ c := by nlinarith
  have hkcy : k ≤ c + y := by nlinarith
  -- `k e^{-tk} ≤ (c + y - k) sinh (tk)`, from `sinh x ≥ x`, `e^x ≥ 4` and
  -- `(c + y - k) (c + y + k) = 2 c y`.
  have hx : 2 ≤ t * k := by nlinarith
  have hsinh : t * k ≤ Real.sinh (t * k) := Real.self_le_sinh_iff.2 (by positivity)
  have hexp : Real.exp (-(t * k)) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ Real.exp (t * k) := by
      have h22 : (4 : ℝ) ≤ Real.exp 2 := by
        have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he]
        nlinarith [Real.exp_one_gt_d9]
      exact h22.trans (Real.exp_le_exp.2 hx)
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hgap : 1 / 4 ≤ (c + y - k) * t := by
    have h1 : (c + y - k) * (c + y + k) = 2 * c * y := by linear_combination -hk2
    have h2 : (c + y - k) * t * (c + y + k) = 2 * c := by
      linear_combination t * h1 + 2 * c * hty
    by_contra! hlt
    nlinarith
  have hmain : k * Real.exp (-(t * k)) ≤ (c + y - k) * Real.sinh (t * k) :=
    calc k * Real.exp (-(t * k)) ≤ k * (1 / 4) := by gcongr
      _ ≤ k * ((c + y - k) * t) := by gcongr
      _ = (c + y - k) * (t * k) := by ring
      _ ≤ (c + y - k) * Real.sinh (t * k) := by
          gcongr
  have hcosh : Real.cosh (t * k) = Real.sinh (t * k) + Real.exp (-(t * k)) := by
    rw [← Real.cosh_sub_sinh]
    ring
  rw [sub_nonpos, ← mul_div_assoc, le_div_iff₀ hk0, hcosh]
  linarith

/-- For the constant potential `c > 0` and `t ≥ 2 / c`, the function `E~(t, ·)` has a zero in
`Q(0, 1 / t)`, so `t` belongs to the set `T~₀(0, 1)` of `E~`. -/
theorem mem_resonanceTimes_diracHermiteBiehlerDirichlet_const (hc : 0 < c) (ht : 2 / c ≤ t) :
    t ∈ resonanceTimes (diracHermiteBiehlerDirichlet fun _ ↦ (c : ℂ)) 0 fun _ ↦ 1 := by
  have ht0 : 0 < t := (by positivity : 0 < 2 / c).trans_le ht
  have htc : 2 ≤ t * c := (div_le_iff₀ hc).1 ht
  let κ (y : ℝ) : ℝ := √(c ^ 2 + y ^ 2)
  have hκ0 (y : ℝ) : 0 < κ y := Real.sqrt_pos.2 (by positivity)
  have hκ2 (y : ℝ) : κ y ^ 2 = c ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  -- `g y = i E~(t, -iy)` is `e^{-ct}` at `y = 0` and nonpositive at `y = 1 / t`, so it has a zero
  -- between them.
  let g (y : ℝ) : ℝ := Real.cosh (t * κ y) - (c + y) * (Real.sinh (t * κ y) / κ y)
  have hg : Continuous g := by
    have : Continuous κ := by fun_prop
    exact (Real.continuous_cosh.comp (by fun_prop)).sub ((continuous_const.add continuous_id).mul
      ((Real.continuous_sinh.comp (by fun_prop)).div this fun y ↦ (hκ0 y).ne'))
  have hy0 : 0 < 1 / t := by positivity
  have hg0 : 0 ≤ g 0 := by
    have hκc : κ 0 = c := by simp [κ, hc.le]
    simp only [g, hκc, add_zero, mul_div_cancel₀ _ hc.ne', Real.cosh_sub_sinh]
    positivity
  have hg1 : g (1 / t) ≤ 0 :=
    cosh_sub_mul_sinh_div_nonpos hc hy0 ht0 (mul_one_div_cancel ht0.ne') htc (hκ0 _) (hκ2 _)
  obtain ⟨y, ⟨hy1, hy2⟩, hgy⟩ :=
    intermediate_value_Icc' hy0.le hg.continuousOn ⟨hg1, hg0⟩
  refine mem_resonanceTimes.2 ⟨ht0, -(y * I), mem_resonanceBox.2 ⟨?_, ?_⟩, ?_⟩
  · simpa using ht0.le
  · simpa [abs_of_nonneg hy1] using hy2
  · rw [diracHermiteBiehlerDirichlet_const (κ := (κ y : ℂ)) (ofReal_ne_zero.2 (hκ0 y).ne')
      (by rw [← ofReal_pow, hκ2]; push_cast; linear_combination (y : ℂ) ^ 2 * I_sq)]
    have : (g y : ℂ) = 0 := by rw [hgy, ofReal_zero]
    simp only [g] at this
    push_cast at this
    have hI : (c : ℂ) + I * -(y * I) = c + y := by linear_combination -(y : ℂ) * I_sq
    rw [hI]
    linear_combination -I * this

/-- For the constant potential `c > 0`, the point `0` is not resonance-free. -/
theorem not_isDiracResonanceFree_const_zero (hc : 0 < c) :
    ¬ IsDiracResonanceFree (fun _ ↦ (c : ℂ)) 0 := by
  intro h
  obtain ⟨T, hT⟩ := (isDiracResonanceFree_def.1 h 1 one_pos).2
  have := hT (mem_resonanceTimes_diracHermiteBiehlerDirichlet_const hc
    (le_max_right (T + 1) (2 / c)))
  linarith [le_max_left (T + 1) (2 / c)]

end TauCeti.Examples.DiracSystem
