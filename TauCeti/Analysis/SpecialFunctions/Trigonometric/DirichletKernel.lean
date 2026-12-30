/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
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

The Dirichlet kernel also expresses the product of the cotangent kernel with a sine:
`cot(t/2) sin((n + 1) t) = D_n(t) + cos((n + 1) t)` wherever `sin(t/2) ≠ 0`. Since `D_n` has
integral `π` over `[0, π]`, this gives `∫₀^π cot(t/2) sin(m t) dt = π sign m` for every integer
`m`; the integrand is bounded, although `cot(t/2)` has a pole at `0`.

The odd frequencies alone have the analogous closed form
`2 (cos t + cos 3t + ⋯ + cos (2n - 1)t) = sin(2nt) / sin t` wherever `sin t ≠ 0`; it is the kernel
of the partial sums of the square wave.

## Main results

* `TauCeti.sin_half_mul_dirichletKernel`: `sin(t/2) D_n(t) = sin((n + 1/2) t)`.
* `TauCeti.sum_Icc_neg_cexp_mul_I_eq_dirichletKernel`: `∑_{k=-n}^{n} e^{ikt} = D_n(t)`.
* `TauCeti.dirichletKernel_sub_add_dirichletKernel_add`:
  `D_n(θ - φ) + D_n(θ + φ) = 2 + 4 ∑_{k=1}^{n} cos kθ cos kφ`.
* `TauCeti.integral_dirichletKernel`: `∫₀^π D_n(t) dt = π`.
* `TauCeti.cot_half_mul_sin_eq_dirichletKernel_add_cos`:
  `cot(t/2) sin((n + 1) t) = D_n(t) + cos((n + 1) t)` wherever `sin(t/2) ≠ 0`.
* `TauCeti.integral_cot_half_mul_sin_intCast_mul`: `∫₀^π cot(t/2) sin(m t) dt = π sign m`.
* `TauCeti.mul_abs_sinc_le_abs_dirichletKernel`,
  `TauCeti.abs_dirichletKernel_le_mul_abs_sinc_add`: for `t ∈ [0, π]`,
  `(2n + 1) |sinc((n + 1/2) t)| ≤ |D_n(t)| ≤ (2n + 1) |sinc((n + 1/2) t)| + π²/24`.
* `TauCeti.two_mul_sum_cos_odd`: `2 ∑_{k < n} cos((2k + 1)t) = sin(2nt) / sin t` wherever
  `sin t ≠ 0`.
* `Real.intervalIntegrable_sin_two_mul_div_sin`: `sin(2nt) / sin t` is integrable on every interval.

## References

* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer, 1993, Chapter 2, §1.
* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Chapter 15.

The integral of the kernel and the cotangent integrals are adapted from the closed Tau Ceti PR
#62527 by bjbraams (<https://github.com/TauCetiProject/TauCeti/pull/62527>).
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

/-- The Dirichlet kernel has integral `π` over `[0, π]`: the cosine terms integrate to `0`. -/
theorem integral_dirichletKernel (n : ℕ) : ∫ t in (0 : ℝ)..π, dirichletKernel n t = π := by
  simp_rw [dirichletKernel_def]
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _]
  have h (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : ∫ t in (0 : ℝ)..π, cos (k * t) = 0 := by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
    exact_mod_cast (integral_cos_int_mul k).trans (ite_eq_right (by omega))
  simp [Finset.sum_eq_zero h]

/-- **The cotangent kernel against a sine**: wherever `sin(t/2) ≠ 0`,
`cot(t/2) sin((n + 1) t) = D_n(t) + cos((n + 1) t)`. -/
theorem cot_half_mul_sin_eq_dirichletKernel_add_cos (n : ℕ) {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    cot (t / 2) * sin ((n + 1) * t) = dirichletKernel n t + cos ((n + 1) * t) := by
  have h := sin_half_mul_dirichletKernel n t
  have hu : (n + 1) * t = (n + 1 / 2) * t + t / 2 := by ring
  rw [cot_eq_cos_div_sin, hu, sin_add, cos_add, div_mul_eq_mul_div, div_eq_iff ht]
  linear_combination sin ((n + 1 / 2) * t) * sin_sq_add_cos_sq (t / 2) - h

/-- On `(0, π]`, where `sin(t/2) > 0`, the function `cot(t/2) sin((n + 1) t)` agrees with the
continuous function `D_n(t) + cos((n + 1) t)`. -/
private theorem eqOn_cot_half_mul_sin (n : ℕ) :
    Set.EqOn (fun t ↦ cot (t / 2) * sin ((n + 1) * t))
      (fun t ↦ dirichletKernel n t + cos ((n + 1) * t)) (Set.uIoc 0 π) := fun t ht ↦ by
  rw [Set.uIoc_of_le pi_pos.le] at ht
  exact cot_half_mul_sin_eq_dirichletKernel_add_cos n
    (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])).ne'

/-- The bounded function `cot(t/2) sin(m t)` is interval integrable on `[0, π]` for every integer
`m`. -/
theorem intervalIntegrable_cot_half_mul_sin_intCast_mul (m : ℤ) :
    IntervalIntegrable (fun t ↦ cot (t / 2) * sin (m * t)) MeasureTheory.volume 0 π := by
  have hnat (n : ℕ) :
      IntervalIntegrable (fun t ↦ cot (t / 2) * sin (((n : ℤ) : ℝ) * t))
        MeasureTheory.volume 0 π := by
    rcases n with _ | n
    · simp
    · push_cast
      exact ((by fun_prop : Continuous fun t ↦ dirichletKernel n t + cos ((n + 1) * t))
        |>.intervalIntegrable 0 π).congr (eqOn_cot_half_mul_sin n).symm
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n
  · simpa only [Int.cast_neg, neg_mul, sin_neg, mul_neg, Pi.neg_def] using (hnat n).neg

/-- `∫₀^π cot(t/2) sin(m t) dt = π sign m` for every integer `m`. -/
theorem integral_cot_half_mul_sin_intCast_mul (m : ℤ) :
    ∫ t in (0 : ℝ)..π, cot (t / 2) * sin (m * t) = π * m.sign := by
  have hnat (n : ℕ) :
      ∫ t in (0 : ℝ)..π, cot (t / 2) * sin (((n : ℤ) : ℝ) * t) = π * (n : ℤ).sign := by
    rcases n with _ | n
    · simp
    have hc : ∫ t in (0 : ℝ)..π, cos ((n + 1) * t) = 0 := by
      exact_mod_cast (integral_cos_int_mul (n + 1)).trans (ite_eq_right (by omega))
    push_cast
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht ↦
        eqOn_cot_half_mul_sin n ht), intervalIntegral.integral_add
        ((continuous_dirichletKernel n).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦ cos ((n + 1) * t)).intervalIntegrable _ _),
      integral_dirichletKernel, hc]
    norm_cast
    rw [Int.sign_natCast_of_ne_zero (by omega : n + 1 ≠ 0)]
    simp
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n
  · simp only [Int.cast_neg, neg_mul, sin_neg, mul_neg, intervalIntegral.integral_neg, hnat,
      Int.sign_neg, Int.cast_neg]

/-- **The kernel of odd frequencies**: `2 ∑_{k < n} cos((2k + 1)t) = sin(2nt) / sin t`, wherever
`sin t ≠ 0`. -/
theorem two_mul_sum_cos_odd {t : ℝ} (ht : sin t ≠ 0) (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, cos ((2 * k + 1) * t) = sin (2 * n * t) / sin t := by
  have h := sin_mul_sum_cos n (2 * t) t
  have h₁ : ∑ k ∈ Finset.range n, cos (2 * t * k + t) =
      ∑ k ∈ Finset.range n, cos ((2 * k + 1) * t) := Finset.sum_congr rfl fun k _ ↦ by ring_nf
  rw [mul_div_cancel_left₀ t two_ne_zero, h₁, show (n * (2 * t) / 2 : ℝ) = n * t by ring,
    show ((n - 1) * (2 * t) / 2 + t : ℝ) = n * t by ring] at h
  rw [eq_div_iff ht, mul_assoc 2 (n : ℝ) t, sin_two_mul]
  linear_combination 2 * h

/-- `sin(2nt) / sin t` is integrable on every interval: it is a trigonometric polynomial almost
everywhere. -/
theorem _root_.Real.intervalIntegrable_sin_two_mul_div_sin (a b : ℝ) (n : ℕ) :
    IntervalIntegrable (fun t ↦ sin (2 * n * t) / sin t) MeasureTheory.volume a b := by
  have h : Continuous fun t : ℝ ↦ 2 * ∑ k ∈ Finset.range n, cos ((2 * k + 1) * t) := by fun_prop
  refine (h.intervalIntegrable a b).congr_ae (MeasureTheory.ae_restrict_of_ae ?_)
  filter_upwards [ae_sin_ne 0] with t ht using two_mul_sum_cos_odd ht n

end TauCeti
