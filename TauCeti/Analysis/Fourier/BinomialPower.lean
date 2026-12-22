/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Fourier.Monomial

/-!
# Fourier coefficients of a complex binomial power

`AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one` reads the coefficients from the
complex binomial series, and `AddCircle.continuous_one_add_mul_fourier_cpow_of_norm_lt_one`
gives continuity by keeping the base in the slit plane.
-/

public section

open Complex MeasureTheory TauCeti

/-- For `‖z‖ < 1`, the Fourier coefficients of `(1 + z e^{iθ})^a` at natural frequency `n`
are `Ring.multichoose (-a) n * (-z)^n`, and are extended by zero to negative frequencies. -/
theorem AddCircle.fourierCoeff_one_add_mul_cpow_of_norm_lt_one {T : ℝ} [Fact (0 < T)]
    (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ (1 + z * AddCircle.fourier 1 x) ^ a) m =
      if 0 ≤ m then Ring.multichoose (-a) m.toNat * (-z) ^ m.toNat else 0 := by
  let c (n : ℕ) := Ring.multichoose (-a) n * (-z) ^ n
  let j : ℕ → ℤ := (↑)
  have hj : Function.Injective j := Nat.cast_injective
  suffices h : AddCircle.fourierCoeff (fun x : AddCircle T ↦ (1 + z * AddCircle.fourier 1 x) ^ a) =
      Function.extend j c 0 by
    rw [h]
    by_cases hm : m ∈ Set.range j
    · obtain ⟨n, rfl⟩ := hm
      simp [hj.extend_apply, j, c]
    · have hneg : ¬ 0 ≤ m := fun hle ↦ hm ⟨m.toNat, Int.toNat_of_nonneg hle⟩
      simp only [Function.extend_apply' _ _ _ hm, Pi.zero_apply, ite_eq_right hneg]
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

/-- If `‖u‖ < 1`, then the principal power `(1 + u * fourier 1 x)^r` is continuous in `x`. -/
theorem AddCircle.continuous_one_add_mul_fourier_cpow_of_norm_lt_one {T : ℝ}
    (r : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    Continuous (fun x : AddCircle T ↦ (1 + u * AddCircle.fourier 1 x) ^ r) := by
  have hnorm (x : AddCircle T) : ‖u * AddCircle.fourier 1 x‖ < 1 := by
    simpa only [norm_mul, norm_fourier_apply, mul_one] using hu
  exact (continuous_const.add (continuous_const.mul (AddCircle.fourier 1).continuous)).cpow
    continuous_const fun x ↦ mem_slitPlane_of_norm_lt_one (hnorm x)
