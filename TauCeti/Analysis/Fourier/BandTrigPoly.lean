/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Int.Interval
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Trigonometric polynomials on a frequency band

The band `band N` consists of the `2N` integers `-N ≤ k < N`. The trigonometric polynomial
`bandTrigPoly N d x` is `∑_{k ∈ band N} d k e^{ikx}`. These definitions are used by
the window method for nonequispaced Fourier sums and by trigonometric interpolation.

The Fourier coefficients on `[0, 2π]` of `bandTrigPoly N d` are `d` on the band and vanish off
it (`TauCeti.fourierCoeffOn_bandTrigPoly`). The truncated Fourier series
`TauCeti.fourierTrunc N u` is the trigonometric polynomial on the band with the Fourier
coefficients of `u`, so its coefficients are those of `u` on the band
(`TauCeti.fourierCoeffOn_fourierTrunc`), those of `u - fourierTrunc N u` are those of `u` off
the band (`TauCeti.fourierCoeffOn_sub_fourierTrunc`), and it fixes the trigonometric
polynomials on the band (`TauCeti.fourierTrunc_bandTrigPoly`); in particular it is idempotent
(`TauCeti.fourierTrunc_fourierTrunc`).
-/

public section

open Complex Finset

namespace TauCeti

/-! ### The band and its trigonometric polynomials -/

/-- The band `-N ≤ k < N` of `2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of `band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band `-N ≤ k < N`. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band of width zero is empty. -/
@[simp]
theorem band_zero : band 0 = ∅ := by
  simp [band_def]

/-- A frequency in the band has modulus at most `N`. -/
theorem abs_le_of_mem_band {N : ℕ} {k : ℤ} (hk : k ∈ band N) : |k| ≤ N := by
  rw [mem_band] at hk
  exact abs_le.2 ⟨hk.1, hk.2.le⟩

/-- A frequency outside the band has modulus at least `N`. -/
theorem le_abs_of_notMem_band {N : ℕ} {k : ℤ} (hk : k ∉ band N) : (N : ℤ) ≤ |k| := by
  rw [mem_band] at hk
  exact le_abs.2 (by omega)

/-- The band `-N ≤ k < N` has `2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- A trigonometric polynomial `∑_{k ∈ band N} d k e^{ikx}` with coefficients `d` on the
band. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band N, d k * cexp (k * x * I)

/-- The defining formula of `bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    bandTrigPoly N d x = ∑ k ∈ band N, d k * cexp (k * x * I) :=
  (rfl)

/-- The trigonometric polynomial on the empty band vanishes. -/
@[simp]
theorem bandTrigPoly_zero_left (d : ℤ → ℂ) (x : ℝ) : bandTrigPoly 0 d x = 0 := by
  simp [bandTrigPoly_def]

/-- A trigonometric polynomial on the band is continuous. -/
@[fun_prop]
theorem continuous_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) : Continuous (bandTrigPoly N d) := by
  unfold bandTrigPoly
  fun_prop

/-- The Fourier coefficients on `[0, 2π]` of a trigonometric polynomial on the band are its
coefficients on the band and vanish off the band. -/
@[simp]
theorem fourierCoeffOn_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (bandTrigPoly N d) k =
      if k ∈ band N then d k else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h := congrFun (fourierCoeff_sum_fourier_smul (T := 2 * Real.pi) (band N) d) k
  rw [fourierCoeff_eq_fourierCoeffOn 0] at h
  simp only [zero_add, Set.indicator_apply, Finset.mem_coe] at h
  rw [← h]
  -- The polynomial is the lift of `∑ dₙ eₙ` from the circle of length `2π`.
  congr 1
  funext t
  rw [bandTrigPoly_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]

/-- The truncated Fourier series `P_N u = ∑_{k ∈ band N} cₖ(u) e^{ikx}` of `u`, with the Fourier
coefficients `cₖ(u)` of `u` on `[0, 2π]`. -/
noncomputable def fourierTrunc (N : ℕ) (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (AddCircle.fourierCoeffOn Real.two_pi_pos u)

/-- The defining formula of `fourierTrunc`. -/
theorem fourierTrunc_def (N : ℕ) (u : ℝ → ℂ) :
    fourierTrunc N u = bandTrigPoly N (AddCircle.fourierCoeffOn Real.two_pi_pos u) :=
  (rfl)

/-- The truncated Fourier series is continuous. -/
@[fun_prop]
theorem continuous_fourierTrunc (N : ℕ) (u : ℝ → ℂ) : Continuous (fourierTrunc N u) :=
  continuous_bandTrigPoly N _

/-- The Fourier coefficients of `P_N u` are those of `u` on the band and vanish off it. -/
@[simp]
theorem fourierCoeffOn_fourierTrunc (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fourierTrunc N u) k =
      if k ∈ band N then AddCircle.fourierCoeffOn Real.two_pi_pos u k else 0 :=
  fourierCoeffOn_bandTrigPoly N _ k

/-- The Fourier coefficients of `u - P_N u` vanish on the band and are those of `u` off it. -/
@[simp]
theorem fourierCoeffOn_sub_fourierTrunc (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (u - fourierTrunc N u) k =
      if k ∈ band N then 0 else AddCircle.fourierCoeffOn Real.two_pi_pos u k := by
  have hP := (continuous_fourierTrunc N u).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  by_cases hu : IntervalIntegrable u MeasureTheory.volume 0 (2 * Real.pi)
  · rw [Pi.sub_def, fourierCoeffOn_sub Real.two_pi_pos hu hP, fourierCoeffOn_fourierTrunc]
    split_ifs <;> simp
  -- Without integrability both sides vanish.
  have huP : ¬IntervalIntegrable (u - fourierTrunc N u) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun h ↦ hu (by simpa using h.add hP)
  simp [fourierCoeffOn_eq_zero_of_not_intervalIntegrable Real.two_pi_pos hu,
    fourierCoeffOn_eq_zero_of_not_intervalIntegrable Real.two_pi_pos huP]

/-- The truncated Fourier series on the empty band is zero. -/
@[simp]
theorem fourierTrunc_zero_left (u : ℝ → ℂ) : fourierTrunc 0 u = 0 := by
  funext x
  rw [fourierTrunc_def, bandTrigPoly_zero_left, Pi.zero_apply]

/-- The truncated Fourier series of a trigonometric polynomial on the band is the polynomial
itself. -/
@[simp]
theorem fourierTrunc_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) :
    fourierTrunc N (bandTrigPoly N d) = bandTrigPoly N d := by
  funext x
  rw [fourierTrunc_def, bandTrigPoly_def, bandTrigPoly_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [fourierCoeffOn_bandTrigPoly, ite_eq_left hk]

/-- Truncating a Fourier series twice on the same band is truncating it once. -/
@[simp]
theorem fourierTrunc_fourierTrunc (N : ℕ) (u : ℝ → ℂ) :
    fourierTrunc N (fourierTrunc N u) = fourierTrunc N u := by
  rw [fourierTrunc_def N u, fourierTrunc_bandTrigPoly]

end TauCeti
