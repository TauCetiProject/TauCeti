/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import TauCeti.Analysis.Matrix.DiscreteHilbert
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# Two Toeplitz coefficient examples

A Toeplitz matrix has entries `c_{j - i}` depending only on the difference of the indices. It
defines a bounded operator on `ℓ²(ℕ)` exactly when `c` is the Fourier coefficient sequence of an
essentially bounded function on the circle, so boundedness depends on cancellation in the
coefficients, not on their size alone. This file works out two square-summable sequences of the
same size `1 / (|k| + 1)`: the sections of the first are unbounded, while those of the second are
uniformly bounded.

The even sequence `c_k = 1 / (|k| + 1)` has positive coefficients. The entries of its `n × n`
section add up to `2 (n + 1) H_n - 3n`, where `H_n` is the `n`-th harmonic number, so testing the
section against the normalized all-ones vector bounds its norm from below by `2 log (n + 1) - 3`.
The sections are therefore unbounded, no bounded operator has this matrix against an orthonormal
sequence, and the `L²` function on the circle with these Fourier coefficients is not essentially
bounded.

The odd sequence `c₀ = 0`, `c_k = sgn k / (|k| + 1)` differs from the kernel `1 / k` of the discrete
Hilbert transform by a summable sequence of absolute sum `2 ∑_{n ≥ 1} 1 / (n (n + 1)) = 2`. The
Hilbert sections have norm at most `π` and the difference has absolute row and column sums at most
`2`, so by Schur's test (`Matrix.l2_opNorm_of_sub_le_of_hasSum`) the sections of the odd matrix have
norm at most `π + 2`. Only these finite-section bounds are proved here: the file constructs neither
a bounded operator on `ℓ²(ℕ)` with this matrix nor an essentially bounded symbol for it.

## Main results

* `TauCeti.sum_range_sum_range_inv_abs_sub_add_one`: the entries of the `n × n` section of
  `1 / (|i - j| + 1)` add up to `2 (n + 1) H_n - 3n`.
* `TauCeti.two_mul_log_add_one_sub_three_le_norm_of_inner_eq`: an operator with these matrix
  entries against an orthonormal family of size `n` has norm at least `2 log (n + 1) - 3`;
  `TauCeti.tendsto_norm_toEuclideanCLM_inv_abs_sub_add_one_atTop`: the norms of the sections tend
  to infinity.
* `TauCeti.not_forall_inner_eq_inv_abs_sub_add_one`: no bounded operator has the matrix
  `1 / (|i - j| + 1)`, `i, j ∈ ℕ`, against an orthonormal sequence.
* `TauCeti.not_memLp_top_of_fourierCoeff_eq_inv_abs_add_one` and
  `TauCeti.exists_fourierCoeff_eq_inv_abs_add_one`: a circle `L²` function with Fourier
  coefficients `1 / (|n| + 1)` exists and is not essentially bounded.
* `TauCeti.hasSum_abs_sign_div_abs_add_one_sub_inv`: `∑_k |sgn k / (|k| + 1) - 1 / k| = 2`.
* `TauCeti.norm_toEuclideanCLM_sign_sub_div_abs_sub_add_one_le`: the sections of the odd Toeplitz
  matrix have norm at most `π + 2`. This does not construct a bounded operator on `ℓ²(ℕ)`.

## References

* A. Böttcher and S. M. Grudsky, *Toeplitz Matrices, Asymptotic Linear Algebra, and Functional
  Analysis*, Birkhäuser, 2000, Chapter 1, for bounded Toeplitz matrices and their symbols.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  1934, Chapter IX, for Hilbert's inequality.
-/

public section

open Matrix Finset Filter MeasureTheory
open scoped Real InnerProductSpace ENNReal Matrix.Norms.L2Operator

namespace TauCeti

section Even

/-- The entries `1 / (n - i + 1)`, `i < n`, of the last column of the `n + 1` section of the
kernel `1 / (|k| + 1)` above the diagonal add up to `H_{n+1} - 1`. -/
private theorem sum_range_inv_sub_add_one {K : Type*} [DivisionRing K] [CharZero K] (n : ℕ) :
    ∑ i ∈ range n, ((|(i : ℤ) - n| + 1 : ℤ) : K)⁻¹ = harmonic (n + 1) - 1 := by
  rw [cast_harmonic_eq_sum_range, sum_range_succ', ← sum_range_reflect]
  simp only [zero_add, Nat.cast_one, inv_one, add_sub_cancel_right]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  congr 1
  have h : |((n - 1 - i : ℕ) : ℤ) - n| + 1 = ((i + 1 + 1 : ℕ) : ℤ) := by
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  rw [h, Int.cast_natCast]

/-- The identity `TauCeti.sum_range_sum_range_inv_abs_sub_add_one` over `ℚ`. -/
private theorem sum_range_sum_range_inv_abs_sub_add_one_rat (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ((|(i : ℤ) - j| + 1 : ℤ) : ℚ)⁻¹ =
      2 * (n + 1) * harmonic n - 3 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcol := sum_range_inv_sub_add_one (K := ℚ) n
    rw [Rat.cast_id] at hcol
    have hrow : ∑ j ∈ range n, ((|(n : ℤ) - j| + 1 : ℤ) : ℚ)⁻¹ = harmonic (n + 1) - 1 := by
      simpa only [abs_sub_comm] using hcol
    simp only [sum_range_succ, sum_add_distrib, ih, hcol, hrow, sub_self, abs_zero, zero_add,
      Int.cast_one, inv_one]
    rw [harmonic_succ]
    push_cast
    have : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    field_simp
    ring

/-- **The Rayleigh sums of the kernel `1 / (|k| + 1)`.** The entries `1 / (|i - j| + 1)` of the
`n × n` section add up to `2 (n + 1) H_n - 3n`, where `H_n` is the `n`-th harmonic number. These
are the values `⟪u, A u⟫` at the all-ones vector `u`; for `n = 1, 2, 3` they are
`1, 3, 17 / 3`. -/
theorem sum_range_sum_range_inv_abs_sub_add_one {K : Type*} [DivisionRing K] [CharZero K]
    (n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, ((|(i : ℤ) - j| + 1 : ℤ) : K)⁻¹ =
      2 * (n + 1) * harmonic n - 3 * n := by
  have h := congrArg (Rat.cast : ℚ → K) (sum_range_sum_range_inv_abs_sub_add_one_rat n)
  simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_intCast, Rat.cast_sub, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using h

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Compressions of the kernel `1 / (|k| + 1)` grow logarithmically.** If an operator `T` has
the matrix entries `⟪vᵢ, T vⱼ⟫ = 1 / (|i - j| + 1)` against an orthonormal family
`v₀, …, v_{n-1}`, then `‖T‖ ≥ 2 log (n + 1) - 3`. -/
theorem two_mul_log_add_one_sub_three_le_norm_of_inner_eq {n : ℕ} {v : Fin n → E}
    (hv : Orthonormal 𝕜 v) (T : E →L[𝕜] E)
    (hT : ∀ i j, ⟪v i, T (v j)⟫_𝕜 = ((|((i : ℕ) : ℤ) - (j : ℕ)| + 1 : ℤ) : 𝕜)⁻¹) :
    2 * Real.log (n + 1) - 3 ≤ ‖T‖ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_add, Real.log_one, mul_zero, zero_sub]
    linarith [norm_nonneg T]
  -- Test `T` against the sum `u` of the family, of squared norm `n`.
  set u := ∑ i, v i
  have hu : ‖u‖ ^ 2 = n := by
    have h := hv.inner_sum (fun _ ↦ (1 : 𝕜)) (fun _ ↦ 1) univ
    simp only [one_smul, map_one, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, h,
      RCLike.ofReal_natCast]
  have hinner : ⟪u, T u⟫_𝕜 = ((2 * (n + 1) * harmonic n - 3 * n : ℝ) : 𝕜) := by
    simp only [u, map_sum, sum_inner, inner_sum, hT]
    rw [sum_comm, Fin.sum_univ_eq_sum_range
      (fun i ↦ ∑ j : Fin n, ((|(i : ℤ) - (j : ℕ)| + 1 : ℤ) : 𝕜)⁻¹)]
    rw [sum_congr rfl fun (i : ℕ) _ ↦
      Fin.sum_univ_eq_sum_range (fun j ↦ ((|(i : ℤ) - j| + 1 : ℤ) : 𝕜)⁻¹) n,
      sum_range_sum_range_inv_abs_sub_add_one]
    norm_cast
  have hle : 2 * (n + 1) * (harmonic n : ℝ) - 3 * n ≤ n * ‖T‖ := by
    have h := le_of_abs_le (T.abs_re_inner_map_self_le_opNorm u)
    rwa [inner_re_symm, hinner, RCLike.ofReal_re, hu, mul_comm ‖T‖] at h
  have hlog : Real.log (n + 1) ≤ harmonic n := by exact_mod_cast log_add_one_le_harmonic n
  have hH : (0 : ℝ) ≤ harmonic n := by exact_mod_cast harmonic_nonneg n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- `2 log (n + 1) - 3` tends to infinity. -/
private theorem tendsto_two_mul_log_add_one_sub_three :
    Tendsto (fun n : ℕ ↦ 2 * Real.log (n + 1) - 3) atTop atTop := by
  have h : Tendsto (fun n : ℕ ↦ Real.log (n + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_add_const_right _ (-3) (h.const_mul_atTop two_pos)

variable (𝕜) in
/-- The `n × n` section of the Toeplitz matrix `1 / (|i - j| + 1)` has operator norm at least
`2 log (n + 1) - 3` on `EuclideanSpace 𝕜 (Fin n)`. -/
theorem two_mul_log_add_one_sub_three_le_norm_toEuclideanCLM_inv_abs_sub_add_one (n : ℕ) :
    2 * Real.log (n + 1) - 3 ≤ ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (of fun i j : Fin n ↦ ((|((i : ℕ) : ℤ) - (j : ℕ)| + 1 : ℤ) : 𝕜)⁻¹)‖ := by
  refine two_mul_log_add_one_sub_three_le_norm_of_inner_eq
    (EuclideanSpace.basisFun (Fin n) 𝕜).orthonormal _ fun i j ↦ ?_
  simp [EuclideanSpace.inner_single_left, mulVec, dotProduct]

variable (𝕜) in
/-- **The leading sections of the Toeplitz matrix `1 / (|i - j| + 1)` are unbounded**: their
operator norms tend to infinity. -/
theorem tendsto_norm_toEuclideanCLM_inv_abs_sub_add_one_atTop :
    Tendsto (fun n : ℕ ↦ ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜)
      (of fun i j : Fin n ↦ ((|((i : ℕ) : ℤ) - (j : ℕ)| + 1 : ℤ) : 𝕜)⁻¹)‖) atTop atTop :=
  tendsto_atTop_mono (two_mul_log_add_one_sub_three_le_norm_toEuclideanCLM_inv_abs_sub_add_one 𝕜)
    tendsto_two_mul_log_add_one_sub_three

/-- **The Toeplitz matrix `1 / (|i - j| + 1)` has no bounded extension.** No bounded operator
`T` has the matrix entries `⟪vᵢ, T vⱼ⟫ = 1 / (|i - j| + 1)`, `i, j ∈ ℕ`, against an
orthonormal sequence `v`. -/
theorem not_forall_inner_eq_inv_abs_sub_add_one {v : ℕ → E} (hv : Orthonormal 𝕜 v)
    (T : E →L[𝕜] E) :
    ¬ ∀ i j : ℕ, ⟪v i, T (v j)⟫_𝕜 = ((|(i : ℤ) - j| + 1 : ℤ) : 𝕜)⁻¹ := by
  intro hT
  have hle (n : ℕ) : 2 * Real.log (n + 1) - 3 ≤ ‖T‖ :=
    two_mul_log_add_one_sub_three_le_norm_of_inner_eq (hv.comp _ Fin.val_injective) T
      fun i j ↦ hT i j
  obtain ⟨n, hn⟩ := (tendsto_two_mul_log_add_one_sub_three.eventually_gt_atTop ‖T‖).exists
  exact (hle n).not_gt hn

variable {T : ℝ} [Fact (0 < T)]

/-- **A function with Fourier coefficients `1 / (|n| + 1)` is not essentially bounded**, on a
circle of any period. No integrability of `f` is assumed. -/
theorem not_memLp_top_of_fourierCoeff_eq_inv_abs_add_one {f : AddCircle T → ℂ}
    (hf : ∀ n : ℤ, AddCircle.fourierCoeff f n = ((|n| + 1 : ℤ) : ℂ)⁻¹) :
    ¬ MemLp f ∞ AddCircle.haarAddCircle := by
  intro hm
  -- Multiplication by `f` would be a bounded operator on circle `L²` whose matrix in the Fourier
  -- modes `e₀, e₁, …` is the Toeplitz matrix `1 / (|i - j| + 1)`.
  refine not_forall_inner_eq_inv_abs_sub_add_one
    ((AddCircle.fourierBasis (T := T)).orthonormal.comp _ Nat.cast_injective)
    (Lp.multiplicationOperator (E := ℂ) (p := 2) (hm.toLp f)) fun i j ↦ ?_
  simp only [Function.comp_apply, Lp.multiplicationOperator_apply, inner_fourierBasis_left,
    fourierCoeff_smul_fourierBasis, AddCircle.fourierCoeff_congr_ae hm.coeFn_toLp, hf]

/-- The square-summable coefficients `1 / (|n| + 1)` are the Fourier coefficients of a function
in circle `L²`. By `TauCeti.not_memLp_top_of_fourierCoeff_eq_inv_abs_add_one` this function is
not essentially bounded. -/
theorem exists_fourierCoeff_eq_inv_abs_add_one :
    ∃ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)),
      ∀ n : ℤ, AddCircle.fourierCoeff f n = ((|n| + 1 : ℤ) : ℂ)⁻¹ := by
  have hsum : Summable fun n : ℤ ↦ ‖((|n| + 1 : ℤ) : ℂ)⁻¹‖ ^ (2 : ℝ≥0∞).toReal := by
    refine (Real.summable_one_div_int_pow.2 one_lt_two).of_norm_bounded_eventually ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    have hn : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    have e : ‖((|n| + 1 : ℤ) : ℂ)⁻¹‖ = (|(n : ℝ)| + 1)⁻¹ := by
      rw [norm_inv, Complex.norm_intCast]
      push_cast
      rw [abs_of_pos (by positivity)]
    have hle : ((|(n : ℝ)| + 1)⁻¹) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div, ← sq_abs (n : ℝ), ← inv_pow]
      gcongr
      linarith
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, e, norm_pow, norm_inv, norm_div, norm_one,
      Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity : (0 : ℝ) < |(n : ℝ)| + 1)] using hle
  let c : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨fun n ↦ ((|n| + 1 : ℤ) : ℂ)⁻¹, memℓp_gen hsum⟩
  refine ⟨(AddCircle.fourierBasis (T := T)).repr.symm c, fun n ↦ ?_⟩
  rw [← AddCircle.fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  simp [c]

end Even

section Odd

/-- The difference `sgn k / (|k| + 1) - 1 / k` at `k = n + 1` and at `k = -(n + 1)` has absolute
value `1 / (n + 1) - 1 / (n + 2)`. -/
private theorem abs_sign_div_abs_add_one_sub_inv_natCast_add_one (n : ℕ) :
    |(Int.sign ((n : ℤ) + 1) : ℝ) / ((|(n : ℤ) + 1| + 1 : ℤ) : ℝ) - (((n : ℤ) + 1 : ℤ) : ℝ)⁻¹| =
        ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ ∧
      |(Int.sign (-((n : ℤ) + 1)) : ℝ) / ((|-((n : ℤ) + 1)| + 1 : ℤ) : ℝ) -
          ((-((n : ℤ) + 1) : ℤ) : ℝ)⁻¹| =
        ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := by
  have hsign : Int.sign ((n : ℤ) + 1) = 1 := Int.sign_eq_one_of_pos (by omega)
  have habs : |(n : ℤ) + 1| = (n : ℤ) + 1 := abs_of_pos (by omega)
  have hle : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by gcongr; linarith
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [← abs_of_nonneg (sub_nonneg.2 hle)]
  constructor
  · rw [abs_sub_comm]
    congr 1
    rw [hsign, habs]
    push_cast
    field_simp
    ring
  · congr 1
    rw [Int.sign_neg, hsign, abs_neg, habs]
    push_cast
    field_simp
    ring

/-- **The odd Toeplitz kernel is an `ℓ¹` perturbation of the Hilbert kernel.** The coefficients
`c₀ = 0` and `c_k = sgn k / (|k| + 1)` differ from `1 / k` (with `1 / 0 = 0`) by a summable
sequence whose absolute values add up to `2 = 2 ∑_{n ≥ 1} 1 / (n (n + 1))`. -/
theorem hasSum_abs_sign_div_abs_add_one_sub_inv :
    HasSum (fun k : ℤ ↦ |(Int.sign k : ℝ) / ((|k| + 1 : ℤ) : ℝ) - (k : ℝ)⁻¹|) 2 := by
  have hpos := hasSum_inv_add_one_sub_inv_add_two.congr_fun fun n ↦
    (abs_sign_div_abs_add_one_sub_inv_natCast_add_one n).1
  have hneg := hasSum_inv_add_one_sub_inv_add_two.congr_fun fun n ↦
    (abs_sign_div_abs_add_one_sub_inv_natCast_add_one n).2
  have hnat : HasSum (fun n : ℕ ↦ |(Int.sign (n : ℤ) : ℝ) / ((|(n : ℤ)| + 1 : ℤ) : ℝ) -
      ((n : ℤ) : ℝ)⁻¹|) 1 := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa only [sum_range_one, Nat.cast_zero, Int.sign_zero, Int.cast_zero, zero_div,
      _root_.inv_zero, sub_zero, abs_zero, Nat.cast_add, Nat.cast_one] using hpos
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun k : ℤ ↦ |(Int.sign k : ℝ) / ((|k| + 1 : ℤ) : ℝ) - (k : ℝ)⁻¹|) hnat hneg
  rwa [one_add_one_eq_two] at h

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **The odd Toeplitz kernel has uniformly bounded sections.** The `n × n` section
`c_{j - i}` of the Toeplitz matrix with `c₀ = 0` and `c_k = sgn k / (|k| + 1)` has operator norm
at most `π + 2` on `EuclideanSpace 𝕜 (Fin n)`, uniformly in `n`. -/
theorem norm_toEuclideanCLM_sign_sub_div_abs_sub_add_one_le (n : ℕ) :
    ‖toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (of fun i j : Fin n ↦
      (Int.sign (((j : ℕ) : ℤ) - (i : ℕ)) : 𝕜) / ((|((j : ℕ) : ℤ) - (i : ℕ)| + 1 : ℤ) : 𝕜))‖ ≤
      π + 2 := by
  -- The matrix is the section `(j - i)⁻¹ = -(i - j)⁻¹` of the discrete Hilbert transform, of
  -- norm at most `π`, plus the section of the `ℓ¹` difference `d` of the kernel from `1 / k`.
  -- By Schur's test the latter has norm at most `∑ₖ |d k| = 2`.
  set d : ℤ → ℝ := fun k ↦ (Int.sign k : ℝ) / ((|k| + 1 : ℤ) : ℝ) - (k : ℝ)⁻¹
  set D : Matrix (Fin n) (Fin n) 𝕜 := of fun i j ↦ ((d (((j : ℕ) : ℤ) - (i : ℕ)) : ℝ) : 𝕜)
  have hd : HasSum (fun k ↦ ‖((d k : ℝ) : 𝕜)‖) 2 := by
    simpa only [RCLike.norm_ofReal] using hasSum_abs_sign_div_abs_add_one_sub_inv
  have hD : ‖D‖ ≤ 2 := l2_opNorm_of_sub_le_of_hasSum hd n
  have hsplit : (of fun i j : Fin n ↦
      (Int.sign (((j : ℕ) : ℤ) - (i : ℕ)) : 𝕜) / ((|((j : ℕ) : ℤ) - (i : ℕ)| + 1 : ℤ) : 𝕜)) =
      D - of fun i j : Fin n ↦ (((i : ℕ) : 𝕜) - (j : ℕ))⁻¹ := by
    ext i j
    simp only [D, d, Matrix.sub_apply, of_apply, RCLike.ofReal_sub, RCLike.ofReal_div,
      RCLike.ofReal_inv, RCLike.ofReal_intCast]
    push_cast
    rw [← neg_sub ((i : ℕ) : 𝕜), inv_neg]
    ring
  rw [hsplit, map_sub, add_comm]
  exact (norm_sub_le _ _).trans (add_le_add hD (norm_toEuclideanCLM_inv_sub_le n))

end Odd

end TauCeti
