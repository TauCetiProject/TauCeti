/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# A Fourier coefficient formula for the Gauss hypergeometric function

`AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one` reads the Fourier coefficients
of a single power from the complex binomial series.
`AddCircle.fourierCoeff_cpow_mul_cpow_neg_zero_of_norm_lt_one` then uses Fourier convolution
to identify the constant coefficient of two powers with opposite frequencies as a
`₂F₁` series with lower parameter `1`.
-/

public section

open Complex MeasureTheory TauCeti

/-- For `‖z‖ < 1`, the Fourier coefficients of `(1 + z e^{iθ})^a` at natural frequency `n`
are `Ring.multichoose (-a) n * (-z)^n`, and are extended by zero to negative frequencies. -/
theorem AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one {T : ℝ} [Fact (0 < T)]
    (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ (1 + z * AddCircle.fourier 1 x) ^ a) =
      Function.extend ((↑) : ℕ → ℤ) (fun n ↦ Ring.multichoose (-a) n * (-z) ^ n) 0 := by
  let c (n : ℕ) := Ring.multichoose (-a) n * (-z) ^ n
  let j : ℕ → ℤ := (↑)
  have hj : Function.Injective j := Nat.cast_injective
  refine AddCircle.fourierCoeff_eq_of_hasSum (c := Function.extend j c 0) fun x ↦ ?_
  have hnorm : ‖z * AddCircle.fourier 1 x‖ < 1 := by
    simpa only [norm_mul, norm_fourier_apply, mul_one] using hz
  have h := hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := -a)
    (z := -(z * AddCircle.fourier 1 x)) (by simpa only [norm_neg] using hnorm)
  have hnat : HasSum (fun n : ℕ ↦ AddCircle.fourier (j n) x • c n)
      ((1 + z * AddCircle.fourier 1 x) ^ a) := by
    simp only [sub_neg_eq_add, one_div, cpow_neg, inv_inv] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [j, ← fourier_one_pow_apply, smul_eq_mul, c, ← neg_mul, mul_pow]
    ring
  refine ((hasSum_extend_zero hj).2 hnat).congr_fun fun m ↦ ?_
  by_cases hm : m ∈ Set.range j
  · obtain ⟨n, rfl⟩ := hm
    simp only [hj.extend_apply]
  · simp only [Function.extend_apply' _ _ _ hm, Pi.zero_apply, smul_zero]

/-- If `‖u‖ < 1`, then the principal power of `1 + u` times the first Fourier mode is continuous. -/
theorem AddCircle.continuous_one_add_mul_fourier_cpow_of_norm_lt_one {T : ℝ}
    (u r : ℂ) (hu : ‖u‖ < 1) :
    Continuous (fun x : AddCircle T ↦ (1 + u * AddCircle.fourier 1 x) ^ r) := by
  have hnorm (x : AddCircle T) : ‖u * AddCircle.fourier 1 x‖ < 1 := by
    simpa only [norm_mul, norm_fourier_apply, mul_one] using hu
  exact (continuous_const.add (continuous_const.mul (AddCircle.fourier 1).continuous)).cpow
    continuous_const fun x ↦ mem_slitPlane_of_norm_lt_one (hnorm x)

/-- For `‖z‖, ‖w‖ < 1`, the constant Fourier coefficient of
`(1 + z e^{iθ})^a (1 + w e^{-iθ})^b` is `₂F₁(-a, -b; 1; z * w)`.
The powers are principal complex powers. -/
theorem AddCircle.fourierCoeff_cpow_mul_cpow_neg_zero_of_norm_lt_one {T : ℝ} [Fact (0 < T)]
    (a b : ℂ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦
      (1 + z * AddCircle.fourier 1 x) ^ a * (1 + w * AddCircle.fourier 1 (-x)) ^ b) 0 =
      ₂F₁ (-a) (-b) (1 : ℂ) (z * w) := by
  let f (r u : ℂ) (x : AddCircle T) := (1 + u * AddCircle.fourier 1 x) ^ r
  let c (r u : ℂ) (n : ℕ) := Ring.multichoose (-r) n * (-u) ^ n
  let j : ℕ → ℤ := (↑)
  have hj : Function.Injective j := Nat.cast_injective
  let d (r u : ℂ) := Function.extend j (c r u) 0
  have hc (r u : ℂ) (hu : ‖u‖ < 1) : Continuous (f r u) := by
    simpa only [f] using AddCircle.continuous_one_add_mul_fourier_cpow_of_norm_lt_one u r hu
  have hcoeff (r u : ℂ) (hu : ‖u‖ < 1) : AddCircle.fourierCoeff (f r u) = d r u :=
    AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one r hu
  have hlp {g : AddCircle T → ℂ} (hg : Continuous g) : MemLp g 2 AddCircle.haarAddCircle :=
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  -- Fourier convolution at frequency zero pairs equal natural indices after reflection.
  have hprod : HasSum (d a z * d b w)
      (AddCircle.fourierCoeff (fun x ↦ f a z x * f b w (-x)) 0) := by
    simpa only [Pi.mul_def, Function.comp_def, zero_sub, fourierCoeff_comp_neg, neg_neg,
      hcoeff a z hz, hcoeff b w hw] using
      (hlp (hc a z hz)).hasSum_fourierCoeff_mul (hlp ((hc b w hw).comp continuous_neg)) 0
  -- On natural indices the product of the binomial coefficients is the Gauss series.
  have hzw : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hz
  have hnat : HasSum (c a z * c b w) (₂F₁ (-a) (-b) (1 : ℂ) (z * w)) := by
    refine (hasSum_multichoose_mul_multichoose_mul_pow (-a) (-b) hzw).congr_fun fun n ↦ ?_
    simp only [Pi.mul_apply, c, smul_eq_mul]
    rw [← neg_mul_neg z w, mul_pow]
    ring
  have hext : Function.extend j (c a z * c b w) 0 = d a z * d b w := by
    simpa only [mul_zero, d] using Function.extend_mul j (c a z) (c b w) (0 : ℤ → ℂ) 0
  exact hprod.unique (hext ▸ (hasSum_extend_zero hj).2 hnat)
