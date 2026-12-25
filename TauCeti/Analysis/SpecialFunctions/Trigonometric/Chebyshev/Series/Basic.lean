/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Cosine.Transfer

/-!
# Chebyshev coefficients and projections

For a function `f : ℝ → E` with values in a real normed space, we define Chebyshev coefficients by

`a_k = (c_k/π) ∫₀^π cos(kθ) f(cos θ) dθ`, with `c₀ = 1` and `c_k = 2` for `k ≥ 1`.

When `E` is complete and the weighted integrands are interval integrable, these are the cosine
coefficients of `f ∘ cos`, so that formally `f = ∑ a_k T_k` on `[-1, 1]`.
For real `f` this is `(c_k/π) ∫ f T_k` against
Mathlib's Chebyshev measure `dx/√(1 - x²)` (`chebyshevCoeff_eq_integral_measureT`). The Chebyshev
projection of degree `n` is the truncation `f_n = ∑_{k ≤ n} a_k T_k`.

The coefficients use Mathlib's Bochner integral: a coefficient is defined to be zero when its
weighted integrand is not interval integrable. If `E` is incomplete, all coefficients and the
projection are defined to be zero, even for nonzero constant functions.

## Main definitions

* `TauCeti.chebyshevCoeff f k`: the Chebyshev coefficient `a_k` of `f`.
* `TauCeti.chebyshevProj f n`: the Chebyshev projection `∑_{k ≤ n} a_k T_k`.

## Main results

* `TauCeti.chebyshevCoeff_eq_integral_measureT`: the weighted form of the coefficients.
* `ContinuousLinearMap.map_chebyshevCoeff`: continuous linear maps commute with the coefficients.
* `TauCeti.chebyshevCoeff_congr_ae`: functions equal a.e. on `[-1, 1]` have equal coefficients.
* `TauCeti.chebyshevCoeff_T`: coefficients of a Chebyshev polynomial are Kronecker deltas.
* `TauCeti.norm_chebyshevCoeff_le`: a bound `M` on `[-1, 1]` gives `‖a_k‖ ≤ c_k M`.
* `TauCeti.norm_chebyshevCoeff_le_four_div_pi_mul`: the same bound gives `‖a_k‖ ≤ (4/π) M` for
  every `k`, which is sharper for `k ≠ 0`.
* `TauCeti.chebyshevProj_eval_of_degree_le`: the projection reproduces polynomials of degree
  at most `n`.
* `TauCeti.chebyshevCoeff_eval_eq_zero_of_degree_lt`: the coefficient `a_k` of a polynomial of
  degree less than `k` vanishes.

The integration-free interpolation and aliasing API lives in
`TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ExtremaInterpolation`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, (3.12).
-/

public section

noncomputable section

open Polynomial Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Chebyshev coefficient `a_k = (c_k/π) ∫₀^π cos(kθ) f(cos θ) dθ` of `f`, with `c₀ = 1` and
`c_k = 2` for `k ≥ 1`. This is a cosine coefficient when `E` is complete and the weighted
integrand `θ ↦ cos (k * θ) • f (cos θ)` is interval integrable on `[0, π]`. If `E` is
incomplete or that integrand is not interval integrable, Mathlib's Bochner integral, and so
the coefficient, is defined to be `0`, even for nonzero constant functions in an incomplete
space. -/
def chebyshevCoeff (f : ℝ → E) (k : ℕ) : E :=
  ((if k = 0 then 1 else 2) / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ)

/-- The defining formula of `TauCeti.chebyshevCoeff`. -/
theorem chebyshevCoeff_def (f : ℝ → E) (k : ℕ) :
    chebyshevCoeff f k =
      ((if k = 0 then 1 else 2) / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ) :=
  (rfl)

/-- Every Chebyshev coefficient of the zero function is zero. -/
@[simp]
theorem chebyshevCoeff_zero_fun (k : ℕ) : chebyshevCoeff (0 : ℝ → E) k = 0 := by
  simp [chebyshevCoeff_def]

/-- The coefficient `a₀ = π⁻¹ ∫₀^π f(cos θ) dθ`. When `E` is complete and `f ∘ cos` is
interval integrable, this is its mean over `[0, π]`; otherwise it is defined to be `0`. -/
theorem chebyshevCoeff_zero (f : ℝ → E) :
    chebyshevCoeff f 0 = π⁻¹ • ∫ θ in (0 : ℝ)..π, f (Real.cos θ) := by
  simp [chebyshevCoeff_def]

/-- For `k ≠ 0`, the coefficient is `a_k = (2/π) ∫₀^π cos(kθ) f(cos θ) dθ`. -/
theorem chebyshevCoeff_of_ne_zero (f : ℝ → E) {k : ℕ} (hk : k ≠ 0) :
    chebyshevCoeff f k = (2 / π) • ∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ) := by
  simp [chebyshevCoeff_def, hk]

/-- **The weighted form of the coefficients.** For real `f`, the Chebyshev coefficient is the
integral of `f T_k` against Mathlib's Chebyshev measure `dx/√(1 - x²)` on `(-1, 1]`, times
`c_k/π`. See also `Polynomial.Chebyshev.integral_measureT_eq_integral_cos` and
`Polynomial.Chebyshev.T_real_cos`. -/
theorem chebyshevCoeff_eq_integral_measureT (f : ℝ → ℝ) (k : ℕ) :
    chebyshevCoeff f k =
      (if k = 0 then 1 else 2) / π * ∫ x, f x * (Chebyshev.T ℝ k).eval x ∂Chebyshev.measureT := by
  rw [chebyshevCoeff_def, Chebyshev.integral_measureT_eq_integral_cos, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [Chebyshev.T_real_cos, mul_comm]

/-- If `‖f x‖ ≤ M` on `[-1, 1]`, then `‖a_k‖ ≤ c_k M`, with `c₀ = 1` and `c_k = 2` for
`k ≥ 1`. -/
theorem norm_chebyshevCoeff_le {f : ℝ → E} {M : ℝ} (hM : ∀ x ∈ Set.Icc (-1) 1, ‖f x‖ ≤ M)
    (k : ℕ) : ‖chebyshevCoeff f k‖ ≤ (if k = 0 then 1 else 2) * M := by
  have hc : 0 ≤ (if k = 0 then 1 else 2 : ℝ) := by split_ifs <;> norm_num
  have hI : ‖∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ)‖ ≤ M * |π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
        (hM _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  rw [sub_zero, abs_of_pos Real.pi_pos] at hI
  rw [chebyshevCoeff_def, norm_smul, Real.norm_of_nonneg (div_nonneg hc Real.pi_pos.le)]
  calc
    _ ≤ (if k = 0 then 1 else 2) / π * (M * π) := by gcongr
    _ = (if k = 0 then 1 else 2) * M := by field_simp

/-- If `‖f x‖ ≤ M` on `[-1, 1]`, then `‖a_k‖ ≤ (4/π) M` for every `k`. For `k ≠ 0` this sharpens
the factor `2` of `TauCeti.norm_chebyshevCoeff_le`, using `∫₀^π |cos(kθ)| dθ = 2`; for `k = 0` the
factor `1` there is better. -/
theorem norm_chebyshevCoeff_le_four_div_pi_mul {f : ℝ → E} {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1) 1, ‖f x‖ ≤ M) (k : ℕ) :
    ‖chebyshevCoeff f k‖ ≤ 4 / π * M := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
    refine (norm_chebyshevCoeff_le hM 0).trans ?_
    rw [ite_eq_left rfl]
    gcongr
    exact (one_le_div Real.pi_pos).2 Real.pi_le_four
  have hI : ‖∫ θ in (0 : ℝ)..π, Real.cos (k * θ) • f (Real.cos θ)‖ ≤
      ∫ θ in (0 : ℝ)..π, |Real.cos (k * θ)| * M :=
    intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le
      (ae_of_all _ fun θ _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hM _ (Real.cos_mem_Icc θ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_mul_const, integral_abs_cos_natCast_mul hk] at hI
  rw [chebyshevCoeff_of_ne_zero f hk, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 2 / π * (2 * M) := by gcongr
    _ = 4 / π * M := by ring

/-- Chebyshev coefficients depend only on the function on `[-1, 1]`. -/
theorem chebyshevCoeff_congr {f g : ℝ → E} (h : Set.EqOn f g (Set.Icc (-1) 1)) (k : ℕ) :
    chebyshevCoeff f k = chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦
    congrArg (Real.cos (k * θ) • ·) (h ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

/-- Functions that agree almost everywhere on `[-1, 1]` have the same Chebyshev coefficients. -/
theorem chebyshevCoeff_congr_ae {f g : ℝ → E}
    (h : ∀ᵐ x ∂volume.restrict (Set.Icc (-1) 1), f x = g x) (k : ℕ) :
    chebyshevCoeff f k = chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def, ← integral_chebyshevAngleMeasure]
  rw [integral_congr_ae ((quasiMeasurePreserving_cos_chebyshevAngleMeasure.ae h).mono
    fun θ hθ ↦ congrArg (Real.cos (k * θ) • ·) hθ)]

/-- The coefficient of `T_m` at mode `k` is the Kronecker delta. -/
@[simp]
theorem chebyshevCoeff_T (m k : ℕ) :
    chebyshevCoeff (fun x ↦ (Chebyshev.T ℝ m).eval x) k = if k = m then 1 else 0 := by
  rw [chebyshevCoeff_eq_integral_measureT]
  by_cases h : k = m
  · subst k
    rw [ite_eq_left rfl]
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.cast_zero, ite_true]
      rw [Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      exact div_mul_cancel₀ 1 Real.pi_ne_zero
    · rw [ite_eq_right hm, Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hm]
      field_simp
  · rw [ite_eq_right h,
      Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm h), mul_zero]

/-- Chebyshev coefficients preserve addition when both weighted integrands are integrable. -/
theorem chebyshevCoeff_add {f g : ℝ → E} (k : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevCoeff (f + g) k = chebyshevCoeff f k + chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def, Pi.add_apply, smul_add, intervalIntegral.integral_add hf hg]

/-- Chebyshev coefficients preserve finite sums when all weighted integrands are integrable. -/
theorem chebyshevCoeff_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} (k : ℕ)
    (hf : ∀ i ∈ s, IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f i (Real.cos θ)) volume 0 π) :
    chebyshevCoeff (∑ i ∈ s, f i) k = ∑ i ∈ s, chebyshevCoeff (f i) k := by
  simp only [chebyshevCoeff_def, Finset.sum_apply, Finset.smul_sum]
  rw [intervalIntegral.integral_finsetSum hf, Finset.smul_sum]

/-- Chebyshev coefficients preserve subtraction when both weighted integrands are integrable. -/
theorem chebyshevCoeff_sub {f g : ℝ → E} (k : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • g (Real.cos θ)) volume 0 π) :
    chebyshevCoeff (f - g) k = chebyshevCoeff f k - chebyshevCoeff g k := by
  simp only [chebyshevCoeff_def, Pi.sub_apply, smul_sub, intervalIntegral.integral_sub hf hg]

/-- Chebyshev coefficients commute with scalar multiplication by a compatible normed division
ring, without integrability assumptions. -/
@[simp]
theorem chebyshevCoeff_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (k : ℕ) :
    chebyshevCoeff (c • f) k = c • chebyshevCoeff f k := by
  simp only [chebyshevCoeff_def, Pi.smul_apply, smul_comm _ c, intervalIntegral.integral_smul]

/-- Chebyshev coefficients preserve negation without integrability assumptions. -/
@[simp]
theorem chebyshevCoeff_neg (f : ℝ → E) (k : ℕ) :
    chebyshevCoeff (-f) k = -chebyshevCoeff f k := by
  simp only [chebyshevCoeff_def, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg]

/-- A continuous linear map sends the Chebyshev coefficients of `f` to those of its composition
with `f`, if `f ∘ cos` is integrable on `[0, π]`. -/
theorem _root_.ContinuousLinearMap.map_chebyshevCoeff [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (φ : E →L[ℝ] F) {f : ℝ → E}
    (hf : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π) (k : ℕ) :
    φ (chebyshevCoeff f k) = chebyshevCoeff (fun x ↦ φ (f x)) k := by
  have hint : IntervalIntegrable (fun θ ↦ Real.cos (k * θ) • f (Real.cos θ)) volume 0 π :=
    hf.continuousOn_smul (by fun_prop)
  simp only [chebyshevCoeff_def, map_smul]
  rw [← φ.intervalIntegral_comp_comm hint]
  simp only [map_smul]

/-- The Chebyshev projection of degree `n`, the truncated Chebyshev series
`f_n = ∑_{k ≤ n} a_k T_k`, with coefficients as defined by `chebyshevCoeff`.
For incomplete `E` this is defined to be the zero function. -/
def chebyshevProj (f : ℝ → E) (n : ℕ) (x : ℝ) : E :=
  ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k

/-- The defining formula of `TauCeti.chebyshevProj`. -/
theorem chebyshevProj_def (f : ℝ → E) (n : ℕ) (x : ℝ) :
    chebyshevProj f n x =
      ∑ k ∈ Finset.range (n + 1), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k :=
  (rfl)

/-- Every Chebyshev projection of the zero function is the zero function. -/
@[simp]
theorem chebyshevProj_zero_fun (n : ℕ) : chebyshevProj (0 : ℝ → E) n = 0 := by
  funext x
  simp [chebyshevProj_def]

/-- The Chebyshev projection of degree `0` is the constant `a₀`. -/
@[simp]
theorem chebyshevProj_zero (f : ℝ → E) (x : ℝ) : chebyshevProj f 0 x = chebyshevCoeff f 0 := by
  simp [chebyshevProj_def]

/-- The Chebyshev projection of degree `n + 1` adds the term `a_{n+1} T_{n+1}`. -/
theorem chebyshevProj_succ (f : ℝ → E) (n : ℕ) (x : ℝ) :
    chebyshevProj f (n + 1) x =
      chebyshevProj f n x + (Chebyshev.T ℝ (n + 1 : ℕ)).eval x • chebyshevCoeff f (n + 1) := by
  rw [chebyshevProj_def, chebyshevProj_def, Finset.sum_range_succ]

open Finset in
/-- The first `n` projections sum to the Chebyshev series with triangular weights `n - j`. -/
theorem sum_chebyshevProj_eq_sum (f : ℝ → E) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, chebyshevProj f k x =
      ∑ j ∈ range n, ((n : ℝ) - j) • ((Chebyshev.T ℝ j).eval x • chebyshevCoeff f j) := by
  simp_rw [chebyshevProj_def, range_eq_Ico, ← sum_Ico_Ico_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub (mem_Ico.mp hj).2.le]

/-- Chebyshev projection preserves addition when both compositions with cosine are interval
integrable. -/
theorem chebyshevProj_add {f g : ℝ → E} (n : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) volume 0 π) :
    chebyshevProj (f + g) n = chebyshevProj f n + chebyshevProj g n := by
  funext x
  simp only [chebyshevProj_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [chebyshevCoeff_add k (hf.continuousOn_smul (by fun_prop))
      (hg.continuousOn_smul (by fun_prop)), smul_add]

/-- Chebyshev projection preserves subtraction when both compositions with cosine are interval
integrable. -/
theorem chebyshevProj_sub {f g : ℝ → E} (n : ℕ)
    (hf : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 π)
    (hg : IntervalIntegrable (fun θ ↦ g (Real.cos θ)) volume 0 π) :
    chebyshevProj (f - g) n = chebyshevProj f n - chebyshevProj g n := by
  funext x
  simp only [chebyshevProj_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [chebyshevCoeff_sub k (hf.continuousOn_smul (by fun_prop))
      (hg.continuousOn_smul (by fun_prop)), smul_sub]

/-- Chebyshev projection commutes with scalar multiplication by a compatible normed division ring.
-/
@[simp]
theorem chebyshevProj_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (n : ℕ) :
    chebyshevProj (c • f) n = c • chebyshevProj f n := by
  funext x
  simp [chebyshevProj_def, chebyshevCoeff_smul, Finset.smul_sum, smul_comm _ c]

/-- Chebyshev projection preserves negation without integrability assumptions. -/
@[simp]
theorem chebyshevProj_neg (f : ℝ → E) (n : ℕ) :
    chebyshevProj (-f) n = -chebyshevProj f n := by
  funext x
  simp [chebyshevProj_def, chebyshevCoeff_neg, Finset.sum_neg_distrib]

/-- Every Chebyshev projection is continuous, regardless of integrability of the input. -/
@[fun_prop]
theorem continuous_chebyshevProj (f : ℝ → E) (n : ℕ) : Continuous (chebyshevProj f n) := by
  unfold chebyshevProj
  fun_prop

/-- The Chebyshev projection of a function with values in a normed `ℝ`-algebra `A` is a polynomial
over `A` of degree at most `n`, evaluated at the image of the real argument in `A`. For `A = ℝ`
the argument is `x` itself, and for `A = ℂ` it is `(x : ℂ)`. -/
theorem exists_polynomial_chebyshevProj {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : ℝ → A) (n : ℕ) :
    ∃ p : A[X], p.degree ≤ n ∧ chebyshevProj f n = fun x ↦ p.eval (algebraMap ℝ A x) := by
  refine ⟨∑ k ∈ Finset.range (n + 1),
    C (chebyshevCoeff f k) * (Chebyshev.T ℝ k).map (algebraMap ℝ A), ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    refine (degree_mul_le _ _).trans ?_
    grw [degree_map_le, degree_C_le, zero_add, Chebyshev.degree_T, Int.natAbs_natCast]
    exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · funext x
    simp [chebyshevProj_def, eval_finsetSum, eval_map, eval₂_at_apply, Algebra.smul_def,
      Algebra.commutes]

/-- Chebyshev projection depends only on the function on `[-1, 1]`. -/
theorem chebyshevProj_congr {f g : ℝ → E} (h : Set.EqOn f g (Set.Icc (-1) 1)) (n : ℕ) :
    chebyshevProj f n = chebyshevProj g n := by
  funext x
  simp only [chebyshevProj_def, chebyshevCoeff_congr h]

/-- A Chebyshev polynomial of degree at most `n` is fixed by the projection. -/
@[simp]
theorem chebyshevProj_T {m n : ℕ} (hm : m ≤ n) :
    chebyshevProj (fun x ↦ (Chebyshev.T ℝ m).eval x) n =
      fun x ↦ (Chebyshev.T ℝ m).eval x := by
  funext x
  simp [chebyshevProj_def, chebyshevCoeff_T, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)]

/-- Chebyshev projection reproduces every real polynomial of degree at most `n`. -/
theorem chebyshevProj_eval_of_degree_le {p : ℝ[X]} (n : ℕ) (hp : p.degree ≤ n) :
    chebyshevProj (fun x ↦ p.eval x) n = fun x ↦ p.eval x := by
  have hmem : p ∈ Submodule.span ℝ (Chebyshev.chebyshevTSequence ℝ '' Set.Iic n) := by
    rw [Polynomial.Sequence.span_degreeLE _ (by simp)]
    exact Polynomial.mem_degreeLE.mpr hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro q ⟨m, hm, rfl⟩
    simp_rw [Chebyshev.chebyshevTSequence]
    exact chebyshevProj_T hm
  · funext x
    simp [chebyshevProj_def, chebyshevCoeff_def]
  · intro q r _ _ hq hr
    have h := chebyshevProj_add (f := fun x ↦ q.eval x) (g := fun x ↦ r.eval x) n
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have heval : (fun x ↦ (q + r).eval x) =
        (fun x ↦ q.eval x) + fun x ↦ r.eval x := by
      funext x
      simp
    rw [heval, h, hq, hr]
  · intro c q _ hq
    have heval : (fun x ↦ (c • q).eval x) = c • fun x ↦ q.eval x := by
      funext x
      simp
    rw [heval, chebyshevProj_smul, hq]

/-- The Chebyshev coefficient `a_k` of a polynomial of degree less than `k` vanishes. -/
theorem chebyshevCoeff_eval_eq_zero_of_degree_lt {p : ℝ[X]} {k : ℕ} (hp : p.degree < k) :
    chebyshevCoeff (fun x ↦ p.eval x) k = 0 := by
  obtain _ | n := k
  · -- only the zero polynomial has degree less than `0`
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hp
    simp [hp, chebyshevCoeff_def]
  -- the projections of degree `n` and `n + 1` both reproduce `p`; compare them at `1`
  have h := congrFun (chebyshevProj_eval_of_degree_le (n + 1) hp.le) 1
  rw [chebyshevProj_succ, chebyshevProj_eval_of_degree_le n (Order.le_of_lt_succ hp),
    Chebyshev.T_eval_one, one_smul, add_eq_left] at h
  exact h

end TauCeti
