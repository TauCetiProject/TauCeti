/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Dirichlet kernel

The Dirichlet kernel of degree `n` is the real trigonometric polynomial
`D_n(t) = 1 + 2 (cos t + ⋯ + cos n t)` (`TauCeti.dirichletKernel`). It is the kernel of the
partial Fourier sums of degree `n` on the circle of length `2π`, and, through `x = cos θ`, of the
Chebyshev projections on `[-1, 1]`. It is continuous, even and `2π`-periodic, with
`D_n(0) = 2n + 1`, and it has the closed form `sin(t/2) D_n(t) = sin((n + 1/2) t)`
(`TauCeti.sin_half_mul_dirichletKernel`).

On `[0, π]` the closed form compares `|D_n(t)|` with the scaled sinc function
`(2n + 1) |sinc((n + 1/2) t)|`, which is `|sin((n + 1/2) t)| / (t/2)` away from `0`: it is a lower
bound, since `sin(t/2) ≤ t/2`, and an upper bound up to the constant `π²/24`, since
`1/sin x - 1/x ≤ π²/24` on `(0, π/2]`. Integrated, these comparisons give the logarithmic growth
of the `L¹` norm of `D_n`.

## Main results

* `TauCeti.sin_half_mul_dirichletKernel`: `sin(t/2) D_n(t) = sin((n + 1/2) t)`.
* `TauCeti.sum_Icc_neg_cexp_mul_I_eq_dirichletKernel`: `∑_{k=-n}^{n} e^{ikt} = D_n(t)`.
* `TauCeti.dirichletKernel_sub_add_dirichletKernel_add`:
  `D_n(θ - φ) + D_n(θ + φ) = 2 + 4 ∑_{k=1}^{n} cos kθ cos kφ`.
* `TauCeti.mul_abs_sinc_le_abs_dirichletKernel`,
  `TauCeti.abs_dirichletKernel_le_mul_abs_sinc_add`: for `t ∈ [0, π]`,
  `(2n + 1) |sinc((n + 1/2) t)| ≤ |D_n(t)| ≤ (2n + 1) |sinc((n + 1/2) t)| + π²/24`.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 2, §1.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 15.
-/

public section

open Real

namespace TauCeti

/-- The Dirichlet kernel of degree `n`, `D_n(t) = 1 + 2 ∑_{k=1}^{n} cos kt`. -/
noncomputable def dirichletKernel (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 n, cos (k * t)

/-- The defining formula of `TauCeti.dirichletKernel`. -/
theorem dirichletKernel_def (n : ℕ) (t : ℝ) :
    dirichletKernel n t = 1 + 2 * ∑ k ∈ Finset.Icc 1 n, cos (k * t) :=
  (rfl)

/-- The Dirichlet kernel of degree `0` is the constant `1`. -/
@[simp]
theorem dirichletKernel_zero (t : ℝ) : dirichletKernel 0 t = 1 := by
  simp [dirichletKernel_def]

/-- The Dirichlet kernel of degree `n + 1` adds the term `2 cos((n + 1) t)`. -/
theorem dirichletKernel_succ (n : ℕ) (t : ℝ) :
    dirichletKernel (n + 1) t = dirichletKernel n t + 2 * cos ((n + 1) * t) := by
  simp only [dirichletKernel_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Nat.cast_add,
    Nat.cast_one]
  ring

/-- The value of the Dirichlet kernel at `0` is `2n + 1`. -/
@[simp]
theorem dirichletKernel_apply_zero (n : ℕ) : dirichletKernel n 0 = 2 * n + 1 := by
  simp [dirichletKernel_def, add_comm]

/-- The Dirichlet kernel is continuous. -/
@[fun_prop]
theorem continuous_dirichletKernel (n : ℕ) : Continuous (dirichletKernel n) := by
  unfold dirichletKernel
  fun_prop

/-- The Dirichlet kernel is even. -/
@[simp]
theorem dirichletKernel_neg (n : ℕ) (t : ℝ) : dirichletKernel n (-t) = dirichletKernel n t := by
  simp [dirichletKernel_def]

/-- The Dirichlet kernel is `2π`-periodic. -/
theorem dirichletKernel_periodic (n : ℕ) : Function.Periodic (dirichletKernel n) (2 * π) := by
  intro t
  simp only [dirichletKernel_def, mul_add]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ cos_add_nat_mul_two_pi _ k

/-- **The closed form of the Dirichlet kernel**: `sin(t/2) D_n(t) = sin((n + 1/2) t)`. -/
theorem sin_half_mul_dirichletKernel (n : ℕ) (t : ℝ) :
    sin (t / 2) * dirichletKernel n t = sin ((n + 1 / 2) * t) := by
  induction n with
  | zero => simp [div_eq_inv_mul]
  | succ n ih =>
    have h := two_mul_sin_mul_cos (t / 2) ((n + 1) * t)
    have h₁ : t / 2 - (n + 1) * t = -((n + 1 / 2) * t) := by ring
    have h₂ : t / 2 + (n + 1) * t = (((n + 1 : ℕ) : ℝ) + 1 / 2) * t := by push_cast; ring
    rw [h₁, h₂, sin_neg] at h
    rw [dirichletKernel_succ, mul_add, ih]
    linarith

/-- The Dirichlet kernel is `sin((n + 1/2) t) / sin(t/2)` wherever `sin(t/2) ≠ 0`. -/
theorem dirichletKernel_eq_sin_div_sin {n : ℕ} {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    dirichletKernel n t = sin ((n + 1 / 2) * t) / sin (t / 2) := by
  rw [← sin_half_mul_dirichletKernel, mul_div_cancel_left₀ _ ht]

/-- **The exponential form of the Dirichlet kernel**: `∑_{k=-n}^{n} e^{ikt} = D_n(t)`. -/
theorem sum_Icc_neg_cexp_mul_I_eq_dirichletKernel (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, Complex.exp (k * t * Complex.I) = dirichletKernel n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Complex.two_cos (((n : ℂ) + 1) * t)
    push_cast
    rw [Finset.sum_Icc_neg_natCast_succ, ih, dirichletKernel_succ]
    push_cast
    rw [h]
    ring_nf

/-- The product-to-sum form of the symmetrized Dirichlet kernel:
`D_n(θ - φ) + D_n(θ + φ) = 2 + 4 ∑_{k=1}^{n} cos kθ cos kφ`. -/
theorem dirichletKernel_sub_add_dirichletKernel_add (n : ℕ) (θ φ : ℝ) :
    dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ) =
      2 + 4 * ∑ k ∈ Finset.Icc 1 n, cos (k * θ) * cos (k * φ) := by
  have h (k : ℕ) : cos (k * (θ - φ)) + cos (k * (θ + φ)) = 2 * (cos (k * θ) * cos (k * φ)) := by
    rw [mul_sub, mul_add, cos_sub, cos_add]
    ring
  calc dirichletKernel n (θ - φ) + dirichletKernel n (θ + φ)
      = 2 + 2 * ∑ k ∈ Finset.Icc 1 n, (cos (k * (θ - φ)) + cos (k * (θ + φ))) := by
        rw [dirichletKernel_def, dirichletKernel_def, Finset.sum_add_distrib]
        ring
    _ = _ := by
        rw [Finset.sum_congr rfl fun k _ ↦ h k, ← Finset.mul_sum]
        ring

/-- On `[0, π]` the Dirichlet kernel dominates the scaled sinc function:
`(2n + 1) |sinc((n + 1/2) t)| ≤ |D_n(t)|`. Away from `0` the left side is
`|sin((n + 1/2) t)| / (t/2)`, and `sin(t/2) ≤ t/2`. -/
theorem mul_abs_sinc_le_abs_dirichletKernel (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (htπ : t ≤ π) :
    (2 * n + 1) * |sinc ((n + 1 / 2) * t)| ≤ |dirichletKernel n t| := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · simp [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
  have hs : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [dirichletKernel_eq_sin_div_sin hs.ne', abs_div, abs_of_pos hs,
    sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (by positivity : 0 < (n + 1 / 2) * t),
    mul_div_assoc', div_le_div_iff₀ (by positivity) hs]
  calc (2 * n + 1) * |sin ((n + 1 / 2) * t)| * sin (t / 2)
      ≤ (2 * n + 1) * |sin ((n + 1 / 2) * t)| * (t / 2) :=
        mul_le_mul_of_nonneg_left (sin_le (by positivity)) (by positivity)
    _ = |sin ((n + 1 / 2) * t)| * ((n + 1 / 2) * t) := by ring

/-- On `[0, π]` the Dirichlet kernel exceeds the scaled sinc function by at most `π²/24`:
`|D_n(t)| ≤ (2n + 1) |sinc((n + 1/2) t)| + π²/24`. -/
theorem abs_dirichletKernel_le_mul_abs_sinc_add (n : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (htπ : t ≤ π) :
    |dirichletKernel n t| ≤ (2 * n + 1) * |sinc ((n + 1 / 2) * t)| + π ^ 2 / 24 := by
  rcases ht₀.eq_or_lt with rfl | ht₀
  · have : 0 < π ^ 2 / 24 := by positivity
    simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)] using this.le
  have hs : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hs₁ : |sin ((n + 1 / 2) * t)| ≤ 1 := abs_sin_le_one _
  have hsinc : (2 * n + 1) * |sinc ((n + 1 / 2) * t)| = |sin ((n + 1 / 2) * t)| * (t / 2)⁻¹ := by
    rw [sinc_of_ne_zero (by positivity), abs_div, abs_of_pos (by positivity : 0 < (n + 1 / 2) * t)]
    field_simp
  have hinv := inv_sin_le_inv_add (x := t / 2) (by positivity) (by linarith)
  rw [dirichletKernel_eq_sin_div_sin hs.ne', abs_div, abs_of_pos hs, hsinc, div_eq_mul_inv]
  calc |sin ((n + 1 / 2) * t)| * (sin (t / 2))⁻¹
      ≤ |sin ((n + 1 / 2) * t)| * ((t / 2)⁻¹ + π ^ 2 / 24) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    _ ≤ |sin ((n + 1 / 2) * t)| * (t / 2)⁻¹ + π ^ 2 / 24 := by
      rw [mul_add]
      gcongr
      exact mul_le_of_le_one_left (by positivity) hs₁

end TauCeti
