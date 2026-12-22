/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Integrals of trigonometric polynomials

Against normalized Haar measure on `AddCircle T`, the Fourier monomial `fourier n` has integral
`1` at frequency zero and `0` otherwise. Integrating products of trigonometric polynomials
`∑ n ∈ s, cₙ eₙ` therefore reduces to sums of coefficient products over frequency tuples with
zero sum. This file records the three such formulas that moment computations on the circle use:
the integral of a monomial, Parseval's identity for a trigonometric polynomial (from Mathlib's
`AddCircle.tsum_sq_fourierCoeff`), and the integral of a product of three trigonometric
polynomials.

## Main results

* `TauCeti.integral_fourier`: `∫ eₙ = 1` if `n = 0` and `0` otherwise.
* `TauCeti.integral_norm_sq_sum_fourier_smul`: `∫ ‖∑ n ∈ s, cₙ eₙ‖² = ∑ n ∈ s, ‖cₙ‖²`.
* `TauCeti.integral_sum_fourier_smul_mul_mul`: the integral of a product of three trigonometric
  polynomials is the sum of `αᵢ βⱼ γₖ` over frequency triples with `i + j + k = 0`.
-/

public section

open MeasureTheory Finset
open AddCircle (haarAddCircle)

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- The integral of the Fourier monomial `fourier n` against normalized Haar measure is `1` at
frequency zero and `0` otherwise. -/
theorem integral_fourier (n : ℤ) :
    ∫ x, AddCircle.fourier n x ∂(haarAddCircle (T := T)) = if n = 0 then 1 else 0 := by
  have h := congrFun (AddCircle.fourierCoeff_fourier (T := T) n) 0
  rw [fourierCoeff_zero_eq_integral, Pi.single_apply] at h
  rw [h]
  exact if_congr eq_comm rfl rfl

/-- The integral of a product of three trigonometric polynomials collects the products of their
coefficients over frequency triples with zero sum. -/
theorem integral_sum_fourier_smul_mul_mul (A B C : Finset ℤ) (α β γ : ℤ → ℂ) :
    ∫ x, (∑ i ∈ A, AddCircle.fourier i x • α i) * (∑ j ∈ B, AddCircle.fourier j x • β j) *
        (∑ k ∈ C, AddCircle.fourier k x • γ k) ∂(haarAddCircle (T := T)) =
      ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, if i + j + k = 0 then α i * β j * γ k else 0 := by
  have hint (n : ℤ) (z : ℂ) :
      Integrable (fun x ↦ AddCircle.fourier n x • z) (haarAddCircle (T := T)) :=
    ((AddCircle.fourier n).continuous.smul continuous_const).integrable_of_compactSpace
  have hexp (x : AddCircle T) :
      (∑ i ∈ A, AddCircle.fourier i x • α i) * (∑ j ∈ B, AddCircle.fourier j x • β j) *
          (∑ k ∈ C, AddCircle.fourier k x • γ k) =
        ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, AddCircle.fourier (i + j + k) x • (α i * β j * γ k) := by
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [AddCircle.fourier_add, AddCircle.fourier_add]
    simp only [smul_eq_mul]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint _ _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint _ _]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint _ _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_const, integral_fourier]
  split_ifs <;> simp

/-- **Parseval's identity** for a trigonometric polynomial: the mean square of
`∑ n ∈ s, cₙ eₙ` is `∑ n ∈ s, ‖cₙ‖²`. -/
theorem integral_norm_sq_sum_fourier_smul (s : Finset ℤ) (c : ℤ → ℂ) :
    ∫ x, ‖∑ n ∈ s, AddCircle.fourier n x • c n‖ ^ 2 ∂(haarAddCircle (T := T)) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  let F : C(AddCircle T, ℂ) := ⟨fun x ↦ ∑ n ∈ s, AddCircle.fourier n x • c n,
    continuous_sum_fourier_smul s c⟩
  have hF : AddCircle.fourierCoeff F = (s : Set ℤ).indicator c :=
    fourierCoeff_sum_fourier_smul s c
  have hP := AddCircle.tsum_sq_fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ F)
  simp_rw [AddCircle.fourierCoeff_toLp, hF] at hP
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hn],
    sum_congr rfl fun n hn ↦ by rw [Set.indicator_of_mem (mem_coe.2 hn)]] at hP
  rw [hP]
  refine integral_congr_ae
    ((ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) haarAddCircle F).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]
  rfl

end TauCeti
