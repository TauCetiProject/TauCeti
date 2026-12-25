/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Normed.Module.ModulusOfContinuity
public import TauCeti.Analysis.Polynomial.BestApproximation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Matrix.TridiagonalToeplitz
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Jackson's theorem

For a continuous real function `f` on `[a, b]`, Jackson's theorem bounds the error `Eₙ(f)` of best
uniform approximation by polynomials of degree at most `n` by the modulus of continuity:
`Eₙ(f) ≤ 6 ω(f, (b - a) / (2n))` for `n ≥ 1`. It is deduced from a bound at every scale `δ > 0`,
valid for every `n`:

`Eₙ(f) ≤ (1 + (b - a) / δ * sin (π / (2n + 4))) ω(f, δ)`.

The approximating polynomial is a convolution. Put `x = (a + b) / 2 + (b - a) / 2 * cos θ`, so that
`f` becomes an even `2π`-periodic function `g` of `θ`, and convolve `g` with the nonnegative
trigonometric polynomial `|∑_{k ≤ n} c_k e^{ikθ}|²`, `c_k = sin ((k + 1) π / (n + 2))`, divided by
its integral over a period. The result is a polynomial of degree at most `n` in `cos θ`. The mean
of `cos` against the normalized kernel is `cos (π / (n + 2))`, so the kernel is concentrated near
`0` at scale `1 / n`.

## Main results

* `TauCeti.bestApproxError_le_one_add_mul_modulusOfContinuity`: the bound at every scale `δ > 0`.
* `TauCeti.bestApproxError_le_modulusOfContinuity`: **Jackson's theorem**.

## References

* Qiyu Sun, *Elementary Approximation Theory*, lecture notes, version of August 17, 2011:
  Theorem 3.4.1, p. 33 (Jackson's theorem on `[a, b]`), with the kernel of Lemma 2.4.4, p. 13.
  The source goes through the trigonometric case (Theorem 2.4.1, p. 13). It bounds
  `|g(θ - φ) - g(θ)|` in terms of `|φ|`, and the mean of `|φ|` by the Cauchy–Schwarz inequality
  and `φ² ≤ (π² / 2) (1 - cos φ)` (Theorem 2.3.1, p. 11). The trigonometric case is not stated
  here. Instead `|cos (θ - φ) - cos θ|` is bounded by `2 |sin (φ / 2)|`, whose square is
  `2 (1 - cos φ)`, and `4 η x ≤ 4 η² + x²` with `η = sin (π / (2n + 4))` replaces the
  Cauchy–Schwarz inequality. At `δ = (b - a) / (2n)` this gives the factor
  `1 + 2n sin (π / (2n + 4)) < 1 + π` in place of `1 + n π sin (π / (2n + 4)) < 1 + π² / 2`.
-/

public section

noncomputable section

open Finset Polynomial Real MeasureTheory

namespace TauCeti

variable {a b : ℝ} {n : ℕ}

/-! ## Squares of trigonometric sums as kernels -/

-- The squared modulus of `∑ k ∈ range (n + 1), c k * exp (k * φ * I)`, as a double sum.
private def sqKernel (c : ℕ → ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1), c k * c l * cos (((k - l : ℤ) : ℝ) * φ)

@[fun_prop]
private theorem continuous_sqKernel (c : ℕ → ℝ) (n : ℕ) : Continuous (sqKernel c n) := by
  unfold sqKernel
  fun_prop

private theorem sqKernel_nonneg (c : ℕ → ℝ) (n : ℕ) (φ : ℝ) : 0 ≤ sqKernel c n φ := by
  have h : sqKernel c n φ = (∑ k ∈ range (n + 1), c k * cos (k * φ)) ^ 2 +
      (∑ k ∈ range (n + 1), c k * sin (k * φ)) ^ 2 := by
    simp only [sqKernel, sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    push_cast
    rw [sub_mul, cos_sub]
    ring
  rw [h]
  positivity

-- Integrating a kernel against an integrable function is done mode by mode.
private theorem integral_sqKernel_mul (c : ℕ → ℝ) (n : ℕ) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-π) π) :
    ∫ φ in -π..π, sqKernel c n φ * g φ = ∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
      c k * c l * ∫ φ in -π..π, cos (((k - l : ℤ) : ℝ) * φ) * g φ := by
  have hint (k l : ℕ) : IntervalIntegrable
      (fun φ ↦ c k * (c l * (cos (((k - l : ℤ) : ℝ) * φ) * g φ))) volume (-π) π :=
    ((hg.continuousOn_mul (by fun_prop)).const_mul _).const_mul _
  simp only [sqKernel, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
    simpa only [sum_fn] using IntervalIntegrable.sum _ fun l _ ↦ hint k l]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ hint k l]
  simp only [intervalIntegral.integral_const_mul]

private theorem intervalIntegrable_comp_cos_sub {G : ℝ → ℝ}
    (hG : IntervalIntegrable (fun θ ↦ G (cos θ)) volume (-π) π) (t : ℝ) :
    IntervalIntegrable (fun φ ↦ G (cos (t - φ))) volume (-π) π := by
  have hper : Function.Periodic (fun θ ↦ G (cos θ)) (2 * π) := cos_periodic.comp G
  have h := hper.intervalIntegrable two_pi_pos.ne' (t := -π) (by convert hG using 1; ring)
    (t + π) (t - π)
  simpa using h.comp_sub_left t

-- The convolution is a polynomial of degree at most `n` in `cos t`.
private theorem exists_polynomial_integral_sqKernel (c : ℕ → ℝ) (n : ℕ) {G : ℝ → ℝ}
    (hG : IntervalIntegrable (fun θ ↦ G (cos θ)) volume (-π) π) : ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ t, p.eval (cos t) = ∫ φ in -π..π, sqKernel c n φ * G (cos (t - φ)) := by
  refine ⟨∑ k ∈ range (n + 1), ∑ l ∈ range (n + 1),
    C (c k * c l * ∫ u in -π..π, cos (((k - l : ℤ) : ℝ) * u) * G (cos u)) *
      Chebyshev.T ℝ (k - l), ?_, fun t ↦ ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      natDegree_sum_le_of_forall_le _ _ fun l hl ↦ (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    have := mem_range.mp hk
    have := mem_range.mp hl
    omega
  · have hconv (m : ℤ) := integral_cos_int_mul_mul_comp_sub_neg_pi_pi_of_even
      (g := fun θ ↦ G (cos θ)) (fun θ ↦ by simp only [cos_neg]) (cos_periodic.comp G) hG m t
    rw [integral_sqKernel_mul c n (intervalIntegrable_comp_cos_sub hG t)]
    simp only [eval_finsetSum, eval_mul, eval_C, Chebyshev.T_real_cos, hconv]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-! ## The kernel with sine weights -/

-- The weights vanish at the two neighbouring indices `-1` and `n + 1`.
private def sineWeight (n k : ℕ) : ℝ := sin ((k + 1) * (π / (n + 2)))

private theorem sineWeight_eq_sineVector (n : ℕ) (k : Fin (n + 1)) :
    sineWeight n k = sineVector (n + 1) 0 k := by
  rw [sineVector_apply, sineWeight, Fin.val_zero]
  congr 1
  push_cast
  ring

private theorem integral_sqKernel_sineWeight (n : ℕ) :
    ∫ φ in -π..π, sqKernel (sineWeight n) n φ =
      ∑ k ∈ range (n + 1), 2 * π * sineWeight n k ^ 2 := by
  have h := integral_sqKernel_mul (sineWeight n) n (g := fun _ ↦ 1) intervalIntegrable_const
  simp only [mul_one, integral_cos_int_mul_neg_pi_pi, sub_eq_zero, Nat.cast_inj] at h
  rw [h]
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, hk, ite_true]
  ring

private theorem integral_sqKernel_sineWeight_pos (n : ℕ) :
    0 < ∫ φ in -π..π, sqKernel (sineWeight n) n φ := by
  have h := sineVector_dotProduct_self (n + 1) 0
  simp only [dotProduct, ← sineWeight_eq_sineVector, ← sq] at h
  rw [integral_sqKernel_sineWeight, ← mul_sum, sum_range, h]
  positivity

-- The weights are an eigenvector of `tridiagonalToeplitz (n + 1) 0 π`; this is row `k`.
private theorem sum_sineWeight_mul_neighbors {k : ℕ} (hk : k ∈ range (n + 1)) :
    ∑ l ∈ range (n + 1), sineWeight n l *
      ((if (k - l : ℤ) = 1 then π else 0) + if (k - l : ℤ) = -1 then π else 0) =
      cos (π / (n + 2)) * (2 * π * sineWeight n k) := by
  have h := congrFun (tridiagonalToeplitz_mulVec_sineVector (n + 1) 0 π 0).2 ⟨k, mem_range.mp hk⟩
  simp only [Matrix.mulVec, dotProduct, tridiagonalToeplitz_apply, Pi.smul_apply, smul_eq_mul,
    ← sineWeight_eq_sineVector, Fin.ext_iff] at h
  rw [sum_range]
  refine (sum_congr rfl fun l _ ↦ ?_).trans (h.trans ?_)
  · grind
  · rw [Fin.val_zero]
    push_cast
    ring_nf

private theorem integral_sqKernel_sineWeight_mul_cos (n : ℕ) :
    ∫ φ in -π..π, sqKernel (sineWeight n) n φ * cos φ =
      cos (π / (n + 2)) * ∫ φ in -π..π, sqKernel (sineWeight n) n φ := by
  have h (m : ℤ) : ∫ φ in -π..π, cos (m * φ) * cos φ =
      (if m = 1 then π else 0) + if m = -1 then π else 0 := by
    simpa only [Int.cast_one, one_mul] using integral_cos_int_mul_mul_cos_int_mul_neg_pi_pi m 1
  rw [integral_sqKernel_mul _ _ (continuous_cos.intervalIntegrable _ _),
    integral_sqKernel_sineWeight, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  simp only [h, mul_assoc]
  rw [← mul_sum, sum_sineWeight_mul_neighbors hk]
  ring

/-! ## The error of the convolution -/

-- The left side is at most `2 * |sin (φ / 2)|`, and `4 * η * x ≤ 4 * η ^ 2 + x ^ 2`.
private theorem abs_cos_sub_sub_cos_le {η : ℝ} (hη : 0 < η) (t φ : ℝ) :
    |cos (t - φ) - cos t| ≤ η + (1 - cos φ) / (2 * η) := by
  have hsq : (cos (t - φ) - cos t) ^ 2 ≤ 2 * (1 - cos φ) := by
    have h := sin_sq_eq_half_sub (φ / 2)
    rw [mul_div_cancel₀ φ two_ne_zero] at h
    rw [cos_sub_cos, sub_sub_cancel_left, neg_div, sin_neg]
    nlinarith [sin_sq_le_one ((t - φ + t) / 2), sq_nonneg (sin (φ / 2))]
  have h4 : 4 * η * |cos (t - φ) - cos t| ≤ 4 * η * (η + (1 - cos φ) / (2 * η)) := by
    have : 4 * η * (η + (1 - cos φ) / (2 * η)) = 4 * η ^ 2 + 2 * (1 - cos φ) := by
      field_simp
      ring
    nlinarith [sq_nonneg (|cos (t - φ) - cos t| - 2 * η), sq_abs (cos (t - φ) - cos t)]
  exact le_of_mul_le_mul_left h4 (by positivity)

private theorem abs_integral_sqKernel_sineWeight_mul_sub_le {G : ℝ → ℝ} {W L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u v, |G (cos u) - G (cos v)| ≤ (1 + L * |cos u - cos v|) * W) (n : ℕ) (t : ℝ) :
    |∫ φ in -π..π, sqKernel (sineWeight n) n φ * (G (cos t) - G (cos (t - φ)))| ≤
      (∫ φ in -π..π, sqKernel (sineWeight n) n φ) *
        ((1 + 2 * L * sin (π / (2 * n + 4))) * W) := by
  have hMcos := integral_sqKernel_sineWeight_mul_cos n
  set η := sin (π / (2 * n + 4))
  have hη : 0 < η := sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self pi_pos (by linarith [n.cast_nonneg (α := ℝ)]))
  have hcos : cos (π / (n + 2)) = 1 - 2 * η ^ 2 := by
    have hhalf : 2 * (π / (2 * n + 4)) = π / (n + 2) := by field_simp; ring
    rw [sin_sq_eq_half_sub, hhalf]
    ring
  have hW : 0 ≤ W := by simpa using h 0 0
  -- The pointwise bound, written as a combination of the kernel and the kernel times `cos`.
  have hbound (φ : ℝ) : ‖sqKernel (sineWeight n) n φ * (G (cos t) - G (cos (t - φ)))‖ ≤
      (1 + L * (η + 1 / (2 * η))) * W * sqKernel (sineWeight n) n φ -
        L / (2 * η) * W * (sqKernel (sineWeight n) n φ * cos φ) := by
    have hK := sqKernel_nonneg (sineWeight n) n φ
    rw [norm_mul, Real.norm_of_nonneg hK, Real.norm_eq_abs, abs_sub_comm]
    calc sqKernel (sineWeight n) n φ * |G (cos (t - φ)) - G (cos t)|
        ≤ sqKernel (sineWeight n) n φ *
            ((1 + L * (η + (1 - cos φ) / (2 * η))) * W) := by
          grw [h, abs_cos_sub_sub_cos_le hη]
      _ = _ := by ring
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos])
    (.of_forall fun φ _ ↦ hbound φ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hMcos, hcos]
  field_simp
  ring

private theorem exists_polynomial_abs_sub_le {G : ℝ → ℝ}
    (hG : IntervalIntegrable (fun θ ↦ G (cos θ)) volume (-π) π) {W L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u v, |G (cos u) - G (cos v)| ≤ (1 + L * |cos u - cos v|) * W) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ t, |G (cos t) - p.eval (cos t)| ≤ (1 + 2 * L * sin (π / (2 * n + 4))) * W := by
  obtain ⟨p, hp, hpe⟩ := exists_polynomial_integral_sqKernel (sineWeight n) n hG
  have hM := integral_sqKernel_sineWeight_pos n
  refine ⟨C (∫ φ in -π..π, sqKernel (sineWeight n) n φ)⁻¹ * p,
    (natDegree_C_mul_le _ _).trans hp, fun t ↦ ?_⟩
  have herr := abs_integral_sqKernel_sineWeight_mul_sub_le hL h n t
  simp only [mul_sub] at herr
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegrable_comp_cos_sub hG t).continuousOn_mul (by fun_prop)),
    intervalIntegral.integral_mul_const, ← hpe] at herr
  rw [eval_mul, eval_C, ← inv_mul_cancel_left₀ hM.ne' (G (cos t)), ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.2 hM)]
  exact (inv_mul_le_iff₀ hM).2 herr

/-! ## Jackson's theorem -/

/-- **Jackson's theorem at a free scale.** For `f` continuous on `[a, b]`, every natural number `n`
and every `δ > 0`, the error of best uniform approximation of `f` by polynomials of degree at most
`n` satisfies `Eₙ(f) ≤ (1 + (b - a) / δ * sin (π / (2n + 4))) ω(f, δ)`. -/
theorem bestApproxError_le_one_add_mul_modulusOfContinuity (f : C(Set.Icc a b, ℝ)) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    bestApproxError a b n f ≤
      (1 + (b - a) / δ * sin (π / (2 * n + 4))) * modulusOfContinuity f δ := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hba : 0 < b - a := sub_pos.2 hab
    let G (y : ℝ) : ℝ := f (Set.projIcc a b hab.le ((a + b) / 2 + (b - a) / 2 * y))
    have hG : Continuous G := f.continuous.comp (continuous_projIcc.comp (by fun_prop))
    have hω (u v : ℝ) : |G (cos u) - G (cos v)| ≤
        (1 + (b - a) / (2 * δ) * |cos u - cos v|) * modulusOfContinuity f δ := by
      rw [← Real.dist_eq]
      refine (dist_le_modulusOfContinuity f ?_).trans
        (modulusOfContinuity_mul_le (convex_Icc a b) f (by positivity) δ)
      refine ((LipschitzWith.projIcc hab.le).dist_le_mul _ _).trans_eq ?_
      rw [NNReal.coe_one, one_mul, dist_add_left, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (half_pos hba)]
      field_simp
    obtain ⟨p, hp, hpe⟩ := exists_polynomial_abs_sub_le
      ((hG.comp continuous_cos).intervalIntegrable _ _) (by positivity) hω n
    have hconst : 1 + 2 * ((b - a) / (2 * δ)) * sin (π / (2 * n + 4)) =
        1 + (b - a) / δ * sin (π / (2 * n + 4)) := by field_simp
    rw [hconst] at hpe
    -- `y = (2 * x - a - b) / (b - a)` runs over `[-1, 1]` as `x` runs over `[a, b]`.
    refine (bestApproxError_le_norm_sub f
      (p := p.comp (C (2 / (b - a)) * X + C (-(a + b) / (b - a)))) ?_).trans
      ((ContinuousMap.norm_le _ ((abs_nonneg _).trans (hpe 0))).2 fun x ↦ ?_)
    · exact natDegree_comp_le.trans
        ((Nat.mul_le_mul hp natDegree_linear_le).trans_eq (mul_one n))
    · obtain ⟨hax, hxb⟩ := x.property
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 / (b - a) * x + -(a + b) / (b - a) := ⟨_, rfl⟩
      have hyx : (a + b) / 2 + (b - a) / 2 * y = x := by rw [hy]; field_simp; ring
      have hcos : cos (arccos y) = y := cos_arccos (by nlinarith) (by nlinarith)
      have hGy : G y = f x := by simp only [G, hyx, Set.projIcc_val]
      have heval : (p.comp (C (2 / (b - a)) * X + C (-(a + b) / (b - a)))).eval (x : ℝ) =
          p.eval y := by simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hy]
      rw [sub_apply, toContinuousMapOn_apply, toContinuousMap_apply, heval, ← hGy,
        Real.norm_eq_abs, ← hcos]
      exact hpe (arccos y)
  · rw [bestApproxError_eq_zero_of_le le_rfl]
    simpa using modulusOfContinuity_nonneg f δ
  · have := Set.isEmpty_coe_sort.2 (Set.Icc_eq_empty hba.not_ge)
    simp [bestApproxError_eq_zero_of_le hba.le, modulusOfContinuity_def]

/-- **Jackson's theorem.** For `f` continuous on `[a, b]` and `n ≥ 1`, the error of best uniform
approximation of `f` by polynomials of degree at most `n` satisfies
`Eₙ(f) ≤ 6 ω(f, (b - a) / (2n))`. -/
theorem bestApproxError_le_modulusOfContinuity (f : C(Set.Icc a b, ℝ)) (hn : 1 ≤ n) :
    bestApproxError a b n f ≤ 6 * modulusOfContinuity f ((b - a) / (2 * n)) := by
  have hω := modulusOfContinuity_nonneg f ((b - a) / (2 * n))
  rcases le_or_gt b a with hba | hab
  · rw [bestApproxError_eq_zero_of_le hba]
    positivity
  have : 0 < b - a := sub_pos.2 hab
  have : (0 : ℝ) < n := by exact_mod_cast hn
  refine (bestApproxError_le_one_add_mul_modulusOfContinuity f n (by positivity)).trans
    (mul_le_mul_of_nonneg_right ?_ hω)
  have hsin : sin (π / (2 * n + 4)) ≤ π / (2 * n) :=
    (sin_le (by positivity)).trans (by gcongr; linarith)
  calc 1 + (b - a) / ((b - a) / (2 * n)) * sin (π / (2 * n + 4))
      ≤ 1 + (b - a) / ((b - a) / (2 * n)) * (π / (2 * n)) := by gcongr
    _ = 1 + π := by field_simp
    _ ≤ 6 := by linarith [pi_le_four]

/-! ### Examples -/

/-- On `[-1, 1]`, `Eₙ(|x|) ≤ 6 / n` for `n ≥ 1`. -/
example (hn : 1 ≤ n) :
    bestApproxError (-1) 1 n ⟨fun x ↦ |(x : ℝ)|, by fun_prop⟩ ≤ 6 / n := by
  refine (bestApproxError_le_modulusOfContinuity _ hn).trans ?_
  have hδ : (1 - (-1) : ℝ) / (2 * n) = 1 / n := by field_simp; norm_num
  rw [hδ, ← mul_one_div (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left (modulusOfContinuity_le (by positivity) fun x y hxy ↦
    (abs_abs_sub_abs_le _ _).trans hxy) (by norm_num)

/-- The hypothesis `n ≥ 1` is needed: for `f = x` on `[0, 1]` and `n = 0`, the scale `(b - a) / 0`
is `0` by convention and `ω(f, 0) = 0`, but `f` is not constant. -/
example : ¬ bestApproxError 0 1 0 (X.toContinuousMapOn (Set.Icc (0 : ℝ) 1)) ≤
    6 * modulusOfContinuity (X.toContinuousMapOn (Set.Icc (0 : ℝ) 1))
      ((1 - 0) / (2 * (0 : ℕ))) := by
  rw [Nat.cast_zero, mul_zero, div_zero, modulusOfContinuity_zero, mul_zero]
  intro h
  obtain ⟨p, hp, hpE⟩ := exists_norm_sub_eq_bestApproxError (n := 0)
    (X.toContinuousMapOn (Set.Icc (0 : ℝ) 1))
  have heq := sub_eq_zero.1 (norm_le_zero_iff.1 (hpE.trans_le h))
  rw [eq_C_of_natDegree_le_zero hp] at heq
  have h0 := congrArg (· ⟨0, by simp⟩) heq
  have h1 := congrArg (· ⟨1, by simp⟩) heq
  simp only [toContinuousMapOn_apply, toContinuousMap_apply, eval_X, eval_C] at h0 h1
  linarith

end TauCeti
