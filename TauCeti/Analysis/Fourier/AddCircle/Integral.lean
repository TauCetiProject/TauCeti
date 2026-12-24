/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.Pairing
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Integrals of trigonometric polynomials

Against normalized Haar measure on `AddCircle T`, the Fourier monomial `fourier n` has integral
`1` at frequency zero and `0` otherwise. Integrating products of trigonometric polynomials
`∑ n ∈ s, cₙ eₙ` therefore reduces to sums of coefficient products over frequency tuples with
zero sum (`AddCircle.integral_fourier_haarAddCircle`). This file records the two such formulas
that moment computations on the circle use: Parseval's identity for a trigonometric polynomial
with coefficients in a complex inner product space, and the integral of a product of three
scalar trigonometric polynomials. For Parseval, the inner product `⟪eₘ cₘ, eₙ cₙ⟫` is
`e_{n - m} ⟪cₘ, cₙ⟫` (`ContinuousLinearMap.apply_sum_fourier_smul`), so only the diagonal
`m = n` survives integration; no completeness of the coefficient space is needed.

## Main results

* `TauCeti.integral_norm_sq_sum_fourier_smul`: `∫ ‖∑ n ∈ s, eₙ • cₙ‖² = ∑ n ∈ s, ‖cₙ‖²` for
  `cₙ` in a complex inner product space.
* `TauCeti.integral_sum_fourier_smul_mul_mul`: the integral of a product of three trigonometric
  polynomials is the sum of `αᵢ βⱼ γₖ` over frequency triples with `i + j + k = 0`.
-/

public section

open MeasureTheory Finset
open AddCircle (haarAddCircle)
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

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
  rw [integral_smul_const, AddCircle.integral_fourier_haarAddCircle]
  split_ifs <;> simp

/-- **Parseval's identity** for a trigonometric polynomial with coefficients in a complex inner
product space: the mean square of `∑ n ∈ s, eₙ • cₙ` is `∑ n ∈ s, ‖cₙ‖²`. -/
theorem integral_norm_sq_sum_fourier_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ℤ) (c : ℤ → H) :
    ∫ x, ‖∑ n ∈ s, AddCircle.fourier n x • c n‖ ^ 2 ∂(haarAddCircle (T := T)) =
      ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hint (n : ℤ) (z : ℂ) :
      Integrable (fun x ↦ AddCircle.fourier n x • z) (haarAddCircle (T := T)) :=
    ((AddCircle.fourier n).continuous.smul continuous_const).integrable_of_compactSpace
  -- The square norm is the real part of the double sum `∑ₘ ∑ₙ e_{n - m} ⟪cₘ, cₙ⟫`.
  have hexp (x : AddCircle T) : ‖∑ n ∈ s, AddCircle.fourier n x • c n‖ ^ 2 =
      RCLike.re (∑ m ∈ s, ∑ n ∈ s, AddCircle.fourier (-m + n) x • ⟪c m, c n⟫_ℂ) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    exact (innerSL ℂ).apply_sum_fourier_smul (fun m x ↦ AddCircle.fourier_neg.symm) s s c c x
  simp_rw [hexp]
  rw [integral_re (integrable_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint _ _),
    integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hint _ _, map_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum _ fun n _ ↦ hint _ _]
  simp only [integral_smul_const, AddCircle.integral_fourier_haarAddCircle, neg_add_eq_zero,
    ite_smul, one_smul, zero_smul, sum_ite_eq, hm, ite_true, inner_self_eq_norm_sq]

end TauCeti
