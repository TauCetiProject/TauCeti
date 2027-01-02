/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.PowerSum
import TauCeti.Analysis.SpecialFunctions.Pow.Complex.OfReal

/-!
# Logarithms of Euler products of finite degree

Let `z i j` be complex numbers, for `i` in an index type `I` (the places) and `j` in a finite type
(the roots at a place). The logarithm of the Euler product `∏ᵢ ∏ⱼ (1 - z i j)⁻¹` is the double
series over `(i, k)` of

`(∑ j, z i j ^ (k + 1)) / (k + 1)`  (`TauCeti.EulerProduct.logCoeff`).

If it converges absolutely, then all `z i j` lie in the open unit disc and the Euler product
converges unconditionally to its exponential.

For `z i j = α i j * N i ^ (-s)` with positive integers `N i` the double series is a Dirichlet
series in `s`. Its coefficient at `n` is the sum of `logCoeff α (i, k)` over the pairs with
`N i ^ (k + 1) = n` (`TauCeti.EulerProduct.normFiberSum`). So results on Dirichlet series apply to
logarithms of Euler products.

## Main definitions

* `TauCeti.EulerProduct.logCoeff`: the terms of the logarithm of the Euler product.
* `TauCeti.EulerProduct.normFiberSum`: the coefficients of a double series over `(i, k)` as a
  Dirichlet series.

## Main results

* `TauCeti.EulerProduct.hasProd_exp_tsum_logCoeff`: the Euler product is the exponential of its
  logarithm wherever the latter converges absolutely.
* `TauCeti.EulerProduct.norm_lt_one_of_summable_logCoeff`: such convergence forces `‖z i j‖ < 1`.
* `TauCeti.EulerProduct.summable_logCoeff`: the logarithm converges absolutely if the largest roots
  at the places are summable and lie in the open unit disc.
* `TauCeti.EulerProduct.summable_logCoeff_of_norm_le_rpow`: absolute convergence for
  `z i j = α i j * N i ^ (-s)` if `N i ≥ 2`, `|α i j| ≤ N i ^ θ`, `Re s > θ` and
  `∑ᵢ N i ^ (-(Re s - θ))` converges.
* `TauCeti.EulerProduct.one_le_tprod_of_logCoeff_nonneg`: an Euler product whose logarithm converges
  and has nonnegative terms is at least `1`.
* `TauCeti.EulerProduct.hasProd_exp_LSeries_normFiberSum`: the Euler product as the exponential of
  a Dirichlet series, where its logarithm converges absolutely.
* `TauCeti.EulerProduct.summable_of_LSeriesSummable_normFiberSum`: for nonnegative terms whose
  double series converges absolutely at some point, the double series converges absolutely wherever
  the Dirichlet series of the fibre sums does.
* `TauCeti.EulerProduct.summable_logCoeff_of_re_le`: absolute convergence of the logarithm at a
  point implies absolute convergence at all points with at least the same real part.
* `TauCeti.EulerProduct.abscissaOfAbsConv_normFiberSum_logCoeff_le`: the resulting bound for the
  abscissa of absolute convergence of the Dirichlet series.
* `TauCeti.EulerProduct.differentiableOn_tprod`: the Euler product is holomorphic on an open right
  half-plane on which its logarithm converges absolutely.

## Implementation notes

The passage from the Euler product to the exponential of a Dirichlet series follows Mathlib's
`DirichletCharacter.eulerProduct_log_eq_LSeries`: the Taylor series of `-log (1 - z)` at each local
root, regrouped over the indices and exponentiated.
-/

public section

open Complex
open scoped ComplexConjugate ComplexOrder

namespace TauCeti.EulerProduct

variable {I ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The logarithm as a double series -/

/-- The term at `(i, k)` of the logarithm of the Euler product `∏ᵢ ∏ⱼ (1 - z i j)⁻¹`, namely
`(∑ j, z i j ^ (k + 1)) / (k + 1)`. -/
noncomputable def logCoeff (z : I → ι → ℂ) (p : I × ℕ) : ℂ :=
  (∑ j, z p.1 j ^ (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ)

/-- The defining formula of `logCoeff`. -/
theorem logCoeff_def (z : I → ι → ℂ) (p : I × ℕ) :
    logCoeff z p = (∑ j, z p.1 j ^ (p.2 + 1)) / ((p.2 + 1 : ℕ) : ℂ) := (rfl)

/-- Multiplying all roots at `i` by `x i` multiplies the term at `(i, k)` by `x i ^ (k + 1)`. -/
theorem logCoeff_mul_right (α : I → ι → ℂ) (x : I → ℂ) (p : I × ℕ) :
    logCoeff (fun i j ↦ α i j * x i) p = logCoeff α p * x p.1 ^ (p.2 + 1) := by
  simp_rw [logCoeff_def, mul_pow, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- The terms for the products `α i j * β i l` of two families of roots. -/
theorem logCoeff_mul (α : I → ι → ℂ) (β : I → κ → ℂ) (p : I × ℕ) :
    logCoeff (fun i (j : ι × κ) ↦ α i j.1 * β i j.2) p =
      ((p.2 + 1 : ℕ) : ℂ) * (logCoeff α p * logCoeff β p) := by
  have h : ((p.2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.succ_ne_zero
  simp_rw [logCoeff_def, mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  field_simp

/-- Conjugating the roots conjugates the terms. -/
theorem logCoeff_conj (α : I → ι → ℂ) (p : I × ℕ) :
    logCoeff (fun i j ↦ conj (α i j)) p = conj (logCoeff α p) := by
  simp [logCoeff_def]

/-- The terms for a family of roots paired with its conjugate are
`(k + 1) * ‖logCoeff α (i, k)‖ ^ 2`. -/
theorem logCoeff_mul_conj (α : I → ι → ℂ) (p : I × ℕ) :
    logCoeff (fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2)) p =
      (((p.2 + 1 : ℕ) * ‖logCoeff α p‖ ^ 2 : ℝ) : ℂ) := by
  rw [logCoeff_mul α fun i j ↦ conj (α i j), logCoeff_conj, mul_conj, normSq_eq_norm_sq, ofReal_mul,
    ofReal_natCast]

/-- The terms for a family of roots paired with its conjugate are nonnegative. -/
theorem logCoeff_mul_conj_nonneg (α : I → ι → ℂ) :
    0 ≤ logCoeff fun i (j : ι × ι) ↦ α i j.1 * conj (α i j.2) := fun p ↦ by
  rw [logCoeff_mul_conj]
  exact zero_le_real.2 (by positivity)

variable {z : I → ι → ℂ}

/-- If the logarithm of an Euler product converges absolutely, then all its roots lie in the open
unit disc. -/
theorem norm_lt_one_of_summable_logCoeff (h : Summable (logCoeff z)) (i : I) (j : ι) :
    ‖z i j‖ < 1 :=
  norm_lt_one_of_summable_sum_pow_div ((h.prod_factor i).congr fun k ↦ logCoeff_def z (i, k)) j

/-- Where its logarithm converges absolutely, the Euler product `∏ᵢ ∏ⱼ (1 - z i j)⁻¹` converges
unconditionally to the exponential of its logarithm. -/
theorem hasProd_exp_tsum_logCoeff (h : Summable (logCoeff z)) :
    HasProd (fun i ↦ (∏ j, (1 - z i j))⁻¹) (exp (∑' p, logCoeff z p)) := by
  have hz := norm_lt_one_of_summable_logCoeff h
  have hlog (i : I) : HasSum (fun k ↦ logCoeff z (i, k)) (∑ j, -log (1 - z i j)) :=
    (hasSum_sum_pow_div_neg_log (hz i)).congr_fun fun k ↦ logCoeff_def z (i, k)
  exact ((h.hasSum.prod_fiberwise hlog).cexp).congr_fun fun i ↦
    (exp_sum_neg_log_one_sub (hz i)).symm

/-- If the terms of the logarithm are nonnegative and the logarithm converges, then the Euler
product is real and at least `1`. -/
theorem one_le_tprod_of_logCoeff_nonneg (hz : 0 ≤ logCoeff z) (h : Summable (logCoeff z)) :
    1 ≤ ∏' i, (∏ j, (1 - z i j))⁻¹ := by
  rw [(hasProd_exp_tsum_logCoeff h).tprod_eq, eq_coe_norm_of_nonneg (tsum_nonneg hz), ← ofReal_exp,
    ← ofReal_one, real_le_real]
  exact Real.one_le_exp (norm_nonneg _)

/-- The logarithm of the Euler product converges absolutely if the largest absolute values `‖z i‖`
of the roots at `i` are less than `1` and summable. -/
theorem summable_logCoeff (hz : Summable fun i ↦ ‖z i‖) (h1 : ∀ i, ‖z i‖ < 1) :
    Summable (logCoeff z) := by
  refine (summable_sum (s := Finset.univ) fun j _ ↦ summable_taylorSeries_neg_log (r := (z · j))
    (hz.of_norm_bounded fun i ↦ norm_le_pi_norm (z i) j)
    fun i ↦ (norm_le_pi_norm (z i) j).trans_lt (h1 i)).congr fun p ↦ ?_
  rw [logCoeff_def, Finset.sum_div, Nat.cast_add_one]

/-! ### The logarithm as a Dirichlet series -/

variable {N : I → ℕ}

/-- The coefficient at `n` of the Dirichlet series `∑_{(i, k)} b (i, k) (N i ^ (k + 1)) ^ (-s)`:
the sum of `b` over the indices `(i, k)` with `N i ^ (k + 1) = n`. -/
noncomputable def normFiberSum {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (N : I → ℕ) (b : I × ℕ → R) (n : ℕ) : R :=
  ∑' p : (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n}, b p

/-- The defining formula of `normFiberSum`. -/
theorem normFiberSum_def {R : Type*} [AddCommMonoid R] [TopologicalSpace R]
    (N : I → ℕ) (b : I × ℕ → R) (n : ℕ) :
    normFiberSum N b n = ∑' p : (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n}, b p := (rfl)

/-- Nonnegative terms have nonnegative sums over the fibres. -/
theorem normFiberSum_nonneg {b : I × ℕ → ℂ} (hb : 0 ≤ b) : 0 ≤ normFiberSum N b :=
  fun _ ↦ tsum_nonneg fun p ↦ hb p

/-- On the fibre over `n`, the term `b p * (N i ^ (-s)) ^ (k + 1)` is `b p / n ^ s`. -/
private theorem mul_cpow_neg_pow_eq_div (b : I × ℕ → ℂ) (s : ℂ) {n : ℕ}
    (p : (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {n}) :
    b p * ((N p.val.1 : ℂ) ^ (-s)) ^ (p.val.2 + 1) = b p / (n : ℂ) ^ s := by
  have hp : N p.val.1 ^ (p.val.2 + 1) = n := p.property
  rw [natCast_cpow_neg_pow, hp, div_eq_mul_inv]

/-- A double series `∑_{(i, k)} b (i, k) (N i ^ (-s)) ^ (k + 1)` is the Dirichlet series of the
fibre sums `normFiberSum N b`. -/
theorem LSeriesHasSum_normFiberSum (hN : ∀ i, N i ≠ 0) {b : I × ℕ → ℂ} {s L : ℂ}
    (h : HasSum (fun p : I × ℕ ↦ b p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1)) L) :
    LSeriesHasSum (normFiberSum N b) s L := by
  refine (h.tsum_fiberwise (fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1))).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty ((fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)) ⁻¹' {0}) :=
      ⟨fun p ↦ pow_ne_zero _ (hN p.val.1) p.property⟩
    rw [LSeries.term_zero, tsum_empty]
  · rw [LSeries.term_of_ne_zero hn, normFiberSum_def, ← tsum_div_const]
    exact tsum_congr fun p ↦ (mul_cpow_neg_pow_eq_div b s p).symm

/-- Where a double series `∑_{(i, k)} b (i, k) (N i ^ (-s)) ^ (k + 1)` converges absolutely, so does
the Dirichlet series of the fibre sums. Here `N i = 0` is allowed. -/
theorem LSeriesSummable_normFiberSum {b : I × ℕ → ℂ} {s : ℂ}
    (h : Summable fun p : I × ℕ ↦ b p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1)) :
    LSeriesSummable (normFiberSum N b) s := by
  refine (h.hasSum.tsum_fiberwise fun p : I × ℕ ↦ N p.1 ^ (p.2 + 1)).summable.norm.of_norm_bounded
    fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, normFiberSum_def, ← tsum_div_const,
      tsum_congr fun p ↦ mul_cpow_neg_pow_eq_div b s p]

/-- For nonnegative terms `b` whose double series converges absolutely at some `s₀`, the double
series converges absolutely wherever the Dirichlet series of the fibre sums does. -/
theorem summable_of_LSeriesSummable_normFiberSum (hN : ∀ i, N i ≠ 0) {b : I × ℕ → ℂ} (hb : 0 ≤ b)
    {s₀ s : ℂ} (h₀ : Summable fun p : I × ℕ ↦ b p * ((N p.1 : ℂ) ^ (-s₀)) ^ (p.2 + 1))
    (h : LSeriesSummable (normFiberSum N b) s) :
    Summable fun p : I × ℕ ↦ b p * ((N p.1 : ℂ) ^ (-s)) ^ (p.2 + 1) := by
  set g : I × ℕ → ℕ := fun p ↦ N p.1 ^ (p.2 + 1)
  -- every fibre of `g` is summable, by convergence at `s₀`
  have hfib (n : ℕ) : Summable fun p : g ⁻¹' {n} ↦ b p := by
    rcases isEmpty_or_nonempty (g ⁻¹' {n}) with _ | ⟨⟨p, hp⟩⟩
    · exact summable_empty
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp ▸ pow_ne_zero _ (hN p.1))
    have h1 : Summable fun p : g ⁻¹' {n} ↦ b p / (n : ℂ) ^ s₀ :=
      (h₀.comp_injective Subtype.val_injective).congr fun p ↦ mul_cpow_neg_pow_eq_div b s₀ p
    exact (summable_div_const_iff (by simp [cpow_eq_zero_iff, hn])).1 h1
  have hnorm (n : ℕ) : ∑' p : g ⁻¹' {n}, ‖b p‖ = ‖normFiberSum N b n‖ := by
    have hbp (p : I × ℕ) : b p = (‖b p‖ : ℂ) := eq_coe_norm_of_nonneg (hb p)
    rw [normFiberSum_def, tsum_congr fun p : g ⁻¹' {n} ↦ hbp p, ← ofReal_tsum, norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
  refine Summable.of_norm ((Equiv.sigmaFiberEquiv g).summable_iff.1
    ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨fun n ↦ ?_, ?_⟩))
  · exact ((hfib n).div_const ((n : ℂ) ^ s)).norm.congr fun p ↦
      congrArg norm (mul_cpow_neg_pow_eq_div b s p).symm
  · refine h.norm.congr fun n ↦ ?_
    have hterm : ∑' p : g ⁻¹' {n}, ‖b p * ((N p.val.1 : ℂ) ^ (-s)) ^ (p.val.2 + 1)‖ =
        ‖normFiberSum N b n‖ / ‖(n : ℂ) ^ s‖ := by
      rw [← hnorm, ← tsum_div_const]
      exact tsum_congr fun p ↦ by rw [mul_cpow_neg_pow_eq_div b s p, norm_div]
    refine Eq.trans ?_ hterm.symm
    rcases eq_or_ne n 0 with rfl | hn
    · have : IsEmpty (g ⁻¹' {0}) := ⟨fun p ↦ pow_ne_zero _ (hN p.val.1) p.property⟩
      rw [LSeries.term_zero, ← hnorm, tsum_empty, norm_zero, zero_div]
    · rw [LSeries.term_of_ne_zero hn, norm_div]

variable {α : I → ι → ℂ} {s : ℂ}

/-- If `|α i j| ≤ N i ^ θ` and `∑ᵢ N i ^ (-(Re s - θ))` converges, with `Re s > θ`, then the
logarithm of `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` converges absolutely at `s`. -/
theorem summable_logCoeff_of_norm_le_rpow (hN : ∀ i, 2 ≤ N i) {θ : ℝ}
    (hα : ∀ i j, ‖α i j‖ ≤ (N i : ℝ) ^ θ) (hs : θ < s.re)
    (hsum : Summable fun i ↦ (N i : ℝ) ^ (-(s.re - θ))) :
    Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s)) := by
  have hN0 (i : I) : 0 < N i := two_pos.trans_le (hN i)
  have hle (i : I) : ‖fun j ↦ α i j * (N i : ℂ) ^ (-s)‖ ≤ (N i : ℝ) ^ (-(s.re - θ)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
    rw [norm_mul, norm_natCast_cpow_of_pos (hN0 i), neg_re, neg_sub, sub_eq_add_neg,
      Real.rpow_add (Nat.cast_pos.2 (hN0 i))]
    exact mul_le_mul_of_nonneg_right (hα i j) (by positivity)
  exact summable_logCoeff (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsum) fun i ↦
    (hle i).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg
      (one_lt_two.trans_le (by exact_mod_cast hN i)) (by linarith))

/-- Where the logarithm of `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` converges absolutely, so does the
Dirichlet series of the fibre sums of `logCoeff α`. -/
theorem LSeriesSummable_normFiberSum_logCoeff
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    LSeriesSummable (normFiberSum N (logCoeff α)) s :=
  LSeriesSummable_normFiberSum (h.congr fun p ↦
    logCoeff_mul_right α (fun i ↦ (N i : ℂ) ^ (-s)) p)

/-- The logarithm of `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` is the Dirichlet series of the fibre sums of
`logCoeff α`. -/
theorem LSeriesHasSum_normFiberSum_logCoeff (hN : ∀ i, N i ≠ 0)
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    LSeriesHasSum (normFiberSum N (logCoeff α)) s
      (∑' p, logCoeff (fun i j ↦ α i j * (N i : ℂ) ^ (-s)) p) :=
  LSeriesHasSum_normFiberSum hN (h.hasSum.congr_fun fun p ↦
    (logCoeff_mul_right α (fun i ↦ (N i : ℂ) ^ (-s)) p).symm)

/-- Where its logarithm converges absolutely, the Euler product `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` is
the exponential of the Dirichlet series of the fibre sums of `logCoeff α`. -/
theorem hasProd_exp_LSeries_normFiberSum (hN : ∀ i, N i ≠ 0)
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    HasProd (fun i ↦ (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹)
      (exp (LSeries (normFiberSum N (logCoeff α)) s)) := by
  rw [(LSeriesHasSum_normFiberSum_logCoeff hN h).LSeries_eq]
  exact hasProd_exp_tsum_logCoeff h

/-! ### Half-planes of convergence -/

/-- If the logarithm of `∏ᵢ ∏ⱼ (1 - α i j N i ^ (-s))⁻¹` converges absolutely at `s₀`, then it does
so at every `s` with `Re s₀ ≤ Re s`. -/
theorem summable_logCoeff_of_re_le (hN : ∀ i, N i ≠ 0) {s₀ : ℂ} (hs : s₀.re ≤ s.re)
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s₀))) :
    Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s)) := by
  refine h.norm.of_norm_bounded fun p ↦ ?_
  have hN0 : 0 < N p.1 := Nat.pos_of_ne_zero (hN p.1)
  rw [logCoeff_mul_right α fun i ↦ (N i : ℂ) ^ (-s),
    logCoeff_mul_right α fun i ↦ (N i : ℂ) ^ (-s₀), norm_mul, norm_mul, norm_pow, norm_pow,
    norm_natCast_cpow_of_pos hN0, norm_natCast_cpow_of_pos hN0]
  have h1 : (1 : ℝ) ≤ N p.1 := by exact_mod_cast hN0
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hs)) _) (norm_nonneg _)

/-- The abscissa of absolute convergence of the logarithm of an Euler product is at most the real
part of any point at which the logarithm converges absolutely. -/
theorem abscissaOfAbsConv_normFiberSum_logCoeff_le
    (h : Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) ≤ s.re :=
  (LSeriesSummable_normFiberSum_logCoeff h).abscissaOfAbsConv_le

/-- If the logarithm of an Euler product converges absolutely on `Re s > σ`, then the product is
holomorphic there. -/
theorem differentiableOn_tprod (hN : ∀ i, N i ≠ 0) {σ : ℝ}
    (h : ∀ s : ℂ, σ < s.re → Summable (logCoeff fun i j ↦ α i j * (N i : ℂ) ^ (-s))) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∏' i, (∏ j, (1 - α i j * (N i : ℂ) ^ (-s)))⁻¹)
      {s | σ < s.re} := by
  refine DifferentiableOn.congr (f := fun s ↦ exp (LSeries (normFiberSum N (logCoeff α)) s)) ?_
    fun s hs ↦ (hasProd_exp_LSeries_normFiberSum hN (h s hs)).tprod_eq
  have hsub : {s : ℂ | σ < s.re} ⊆
      {s | LSeries.abscissaOfAbsConv (normFiberSum N (logCoeff α)) < s.re} := by
    intro s hs
    obtain ⟨y, hσy, hys⟩ := exists_between (Set.mem_ofPred.1 hs)
    exact (abscissaOfAbsConv_normFiberSum_logCoeff_le (h y (by simpa using hσy))).trans_lt
      (by simpa using hys)
  exact ((LSeries_differentiableOn _).mono hsub).cexp

end TauCeti.EulerProduct
