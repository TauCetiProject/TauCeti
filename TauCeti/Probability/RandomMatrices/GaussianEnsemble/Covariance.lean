/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProduct

/-!
# Covariance identities for the coordinate directions of the Gaussian ensembles

The Gaussian ensemble `gaussianEnsemble β n g` is real-linear in the array `g`, so it is the
combination `∑ ab, g ab • E ab` of the coordinate directions `E ab = gaussianEnsemble β n
(Pi.single ab 1)` (`gaussianEnsemble_eq_sum_smul_single` in `GaussianEnsemble/Basic.lean`).
With independent standard Gaussian coordinates, or with independent standard Brownian coordinates
as in matrix Brownian motion `H(t) = H₀ + ∑ ab, B ab t • E ab`, every covariance and every
quadratic covariation of linear functionals of the matrix is therefore a sum over `ab` of products
of the values of these functionals on the directions `E ab`. This file evaluates those sums.

The basic identities are the entry covariances. Summed over `ab`, the products
`E ab k l * E ab k' l'` equal `n⁻¹` when `(k, l) = (l', k')` and vanish otherwise for `β ≠ 1`
(`sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one`). For `β = 1` they equal `n⁻¹` times the
number of the two conditions `(k, l) = (l', k')` and `(k, l) = (k', l')` that hold
(`sum_gaussianEnsemble_one_single_apply_mul_apply`). Contracting against arbitrary complex
matrices `X` and `Y` gives the trace identities

* `∑ ab, tr (X E ab) * tr (Y E ab) = n⁻¹ tr (X Y)` for `β ≠ 1`,
* `∑ ab, tr (X E ab) * tr (Y E ab) = n⁻¹ (tr (X Y) + tr (X Yᵀ))` for `β = 1`,

which give the coefficient `n⁻¹ Re tr (X Y)` for Hermitian `X`, `Y` and `β ≠ 1`, and the
coefficient `(2 / n) tr (X Y)` for real symmetric `X`, `Y` and `β = 1`. At `β = 2` and `β = 1`
these are the coefficient `2 / (β n)` of the bracket formula
`[tr (X H), tr (Y H)]_t = (2 / (β n)) Re tr (X Y) t` of matrix Brownian motion
(Anderson–Guionnet–Zeitouni, Definition 4.3.1). Taking rank-one matrices `X = vecMulVec v w`
gives the same identities for the bilinear expressions `w ⬝ᵥ E ab *ᵥ v`.

When both directions stand inside one trace, the same covariances split it:

* `∑ ab, tr (E ab X E ab Y) = n⁻¹ tr X tr Y` for `β ≠ 1`,
* `∑ ab, tr (E ab X E ab Y) = n⁻¹ (tr X tr Y + tr (X Yᵀ))` for `β = 1`.

These sums appear in the loop equations of the ensembles, where Gaussian integration by parts
differentiates one factor `H` of a trace in the direction of another.

Write `⟪u, w⟫ = star u ⬝ᵥ w`. In the Itô computation for the eigenvalues of matrix Brownian motion
(the proof of Anderson–Guionnet–Zeitouni, Theorem 4.3.2), the eigenvalue `λᵢ` has first derivative
`Re ⟪uᵢ, E uᵢ⟫` in the direction `E` and second derivative `2 ∑_{j ≠ i} ‖⟪uⱼ, E uᵢ⟫‖² / (λᵢ - λⱼ)`,
for an orthonormal eigenbasis `u`. The last four theorems evaluate the two sums over the directions
that this computation needs. For `β ≠ 1` and unit vectors `u`, `v`, the sum of `‖⟪u, E ab v⟫‖²` is
`n⁻¹`, which turns the second derivatives into the drift `n⁻¹ ∑_{j ≠ i} (λᵢ - λⱼ)⁻¹`. The sum of
`Re ⟪u, E ab u⟫ * Re ⟪v, E ab v⟫` is `n⁻¹ ‖⟪u, v⟫‖²` for `β ≠ 1`, so the martingale parts of
distinct eigenvalues have zero bracket and each has bracket `n⁻¹` per unit time, which is the value
`2 / (β n)` at `β = 2`. For `β = 1` both sums carry the extra term `n⁻¹ ‖u ⬝ᵥ v‖²`, which vanishes
for real orthogonal vectors.

## Main results

* `TauCeti.Probability.sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one` and
  `TauCeti.Probability.sum_gaussianEnsemble_one_single_apply_mul_apply`: entry covariances.
* `TauCeti.Probability.sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one` and
  `TauCeti.Probability.sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul`: trace identities.
* `TauCeti.Probability.sum_trace_gaussianEnsemble_single_mul_mul_mul_of_ne_one` and
  `TauCeti.Probability.sum_trace_gaussianEnsemble_one_single_mul_mul_mul`: splitting identities.
* `TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one` and
  `TauCeti.Probability.sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul`: the same
  sums for the real parts `Re tr (X E ab)`, the coefficients of the real linear functionals
  `Re tr (X H)`, in closed form for all complex `X` and `Y`; their corollaries
  `..._of_ne_one_of_isHermitian` and `..._one_single_mul_re_trace_mul_of_isHermitian_of_isSymm`
  give `n⁻¹ Re tr (X Y)` for Hermitian `Y` and `(2 / n) Re tr (X Y)` for real symmetric `Y`.
* `TauCeti.Probability.sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one` and
  `TauCeti.Probability.sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul`: bilinear forms.
* `TauCeti.Probability.sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq_of_ne_one`,
  `TauCeti.Probability.sum_norm_star_dotProduct_mulVec_gaussianEnsemble_one_single_sq`,
  `TauCeti.Probability.sum_re_star_dotProduct_mulVec_gaussianEnsemble_single_mul_re_of_ne_one`
  and `TauCeti.Probability.sum_re_star_dotProduct_mulVec_gaussianEnsemble_one_single_mul_re`: the
  sums entering the eigenvalue equation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Definition 4.3.1 and the proof of Theorem 4.3.2.
* T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012),
  §3.1.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

namespace Probability

variable {β n : ℕ}

/-- **Entry covariances of the complex Hermitian ensemble.** For `β ≠ 1`, summing the products
`E ab k l * E ab k' l'` of entries of the directions `E ab = gaussianEnsemble β n (Pi.single ab 1)`
over all `ab` gives `n⁻¹` when `k = l'` and `l = k'`, and `0` otherwise. Equivalently, since
`E ab l' k'` is the conjugate of `E ab k' l'`, the sum of `E ab k l * conj (E ab k' l')` is `n⁻¹`
exactly when `(k, l) = (k', l')`. -/
theorem sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one (hβ : β ≠ 1) (k l k' l' : Fin n) :
    ∑ ab, gaussianEnsemble β n (Pi.single ab 1) k l *
        gaussianEnsemble β n (Pi.single ab 1) k' l' =
      if k = l' ∧ l = k' then (n : ℂ)⁻¹ else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Complex.sq_ofReal_sqrt zero_le_two]
    norm_num
  have hn : ((Real.sqrt n : ℝ) : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ := by
    rw [inv_pow, Complex.sq_ofReal_sqrt n.cast_nonneg, Complex.ofReal_natCast]
  have hI := Complex.I_sq
  simp only [gaussianEnsemble_apply, hβ, ite_false, Pi.single_apply]
  -- Split on the position of `(k, l)` and of `(k', l')` relative to the diagonal, evaluate the sum
  -- over `ab` of products of indicators, and close each case by the order relations of the
  -- indices or by arithmetic in `ℂ`.
  split_ifs <;>
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_add,
      add_mul, mul_sub, sub_mul, div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Prod.mk.injEq, mul_one] <;>
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> first | omega | grind

/-- **Entry covariances of the real symmetric ensemble.** For `β = 1`, summing the products
`E ab k l * E ab k' l'` of entries of the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)`
over all `ab` gives `n⁻¹` times the number of the conditions `(k, l) = (l', k')` and
`(k, l) = (k', l')` that hold. In particular the diagonal entries have variance `2 / n` and the
off-diagonal ones `1 / n`. -/
theorem sum_gaussianEnsemble_one_single_apply_mul_apply (k l k' l' : Fin n) :
    ∑ ab, gaussianEnsemble 1 n (Pi.single ab 1) k l *
        gaussianEnsemble 1 n (Pi.single ab 1) k' l' =
      (n : ℂ)⁻¹ * ((if k = l' ∧ l = k' then 1 else 0) + if k = k' ∧ l = l' then 1 else 0) := by
  have hs := Complex.sq_ofReal_sqrt_two
  have hn : ((Real.sqrt n : ℝ) : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ := by
    rw [inv_pow, Complex.sq_ofReal_sqrt n.cast_nonneg, Complex.ofReal_natCast]
  simp only [gaussianEnsemble_apply, ite_true, Pi.single_apply]
  -- The same case analysis as for `β ≠ 1`, with real entries.
  split_ifs <;>
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_add,
      ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Prod.mk.injEq, mul_one] <;>
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> first | omega | grind

/-- The sum over the directions of products of traces, expanded in the entries of `X` and `Y`. -/
private theorem sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum (β n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace =
      ∑ i, ∑ j, ∑ k, ∑ l, X k l * Y i j * ∑ ab, gaussianEnsemble β n (Pi.single ab 1) l k *
        gaussianEnsemble β n (Pi.single ab 1) j i := by
  simp only [trace, diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  -- Move the sum over the directions `ab` inside the four sums over the entries.
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact Finset.sum_congr rfl fun ab _ ↦ by ring

/-- **Trace identity for the complex Hermitian ensemble.** For `β ≠ 1` and all complex matrices
`X` and `Y`, the sum over the directions `E ab = gaussianEnsemble β n (Pi.single ab 1)` of
`tr (X E ab) * tr (Y E ab)` is `n⁻¹ tr (X Y)`. For Hermitian `X` and `Y` both traces on the left
are real, and this is the covariance `n⁻¹ Re tr (X Y)` of `tr (X H)` and `tr (Y H)` for the GUE
`H`. -/
theorem sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one (hβ : β ≠ 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace =
      (n : ℂ)⁻¹ * (X * Y).trace := by
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum]
  simp only [sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one hβ, mul_ite, mul_zero, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, trace, diag, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Trace identity for the real symmetric ensemble.** For `β = 1` and all complex matrices `X`
and `Y`, the sum over the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of
`tr (X E ab) * tr (Y E ab)` is `n⁻¹ (tr (X Y) + tr (X Yᵀ))`. For real symmetric `X` and `Y` this
is the covariance `(2 / n) tr (X Y)` of `tr (X H)` and `tr (Y H)` for the GOE `H`. -/
theorem sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace =
      (n : ℂ)⁻¹ * ((X * Y).trace + (X * Yᵀ).trace) := by
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_eq_sum]
  simp only [sum_gaussianEnsemble_one_single_apply_mul_apply, mul_add, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, trace,
    diag, Matrix.mul_apply, transpose_apply, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The sum over the directions of the traces `tr (E ab X E ab Y)`, expanded in the entries of `X`
and `Y`. -/
private theorem sum_trace_gaussianEnsemble_single_mul_mul_mul_eq_sum (β n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (gaussianEnsemble β n (Pi.single ab 1) * (X * gaussianEnsemble β n (Pi.single ab 1) *
      Y)).trace = ∑ i, ∑ j, ∑ k, ∑ l, X j k * Y l i * ∑ ab,
        gaussianEnsemble β n (Pi.single ab 1) i j * gaussianEnsemble β n (Pi.single ab 1) k l := by
  simp only [trace, diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_congr rfl fun ab _ ↦ by ring

/-- **Splitting identity for the complex Hermitian ensemble.** For `β ≠ 1` and all complex matrices
`X` and `Y`, the sum over the directions `E ab = gaussianEnsemble β n (Pi.single ab 1)` of
`tr (E ab X E ab Y)` is `n⁻¹ tr X tr Y`: the trace of a word splits at two paired letters. -/
theorem sum_trace_gaussianEnsemble_single_mul_mul_mul_of_ne_one (hβ : β ≠ 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (gaussianEnsemble β n (Pi.single ab 1) * (X * gaussianEnsemble β n (Pi.single ab 1) *
      Y)).trace = (n : ℂ)⁻¹ * (X.trace * Y.trace) := by
  rw [sum_trace_gaussianEnsemble_single_mul_mul_mul_eq_sum]
  simp only [sum_gaussianEnsemble_single_apply_mul_apply_of_ne_one hβ, mul_ite, mul_zero, ite_and,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, trace, diag, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Splitting identity for the real symmetric ensemble.** For `β = 1` and all complex matrices
`X` and `Y`, the sum over the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of
`tr (E ab X E ab Y)` is `n⁻¹ (tr X tr Y + tr (X Yᵀ))`. -/
theorem sum_trace_gaussianEnsemble_one_single_mul_mul_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (gaussianEnsemble 1 n (Pi.single ab 1) * (X * gaussianEnsemble 1 n (Pi.single ab 1) *
      Y)).trace = (n : ℂ)⁻¹ * (X.trace * Y.trace + (X * Yᵀ).trace) := by
  rw [sum_trace_gaussianEnsemble_single_mul_mul_mul_eq_sum]
  -- Order the two conditions of each pairing so that the inner sum over `l` is resolved first.
  have hE (i j k l : Fin n) : ∑ ab, gaussianEnsemble 1 n (Pi.single ab 1) i j *
      gaussianEnsemble 1 n (Pi.single ab 1) k l = (n : ℂ)⁻¹ *
        ((if i = l then if j = k then 1 else 0 else 0) +
          if j = l then if i = k then 1 else 0 else 0) := by
    simp only [sum_gaussianEnsemble_one_single_apply_mul_apply, ← ite_and,
      and_comm (a := j = l)]
  simp only [hE, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, trace, diag, Matrix.mul_apply, transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For Hermitian directions, the sum of the products of the real parts of `tr (X E ab)` and
`tr (Y E ab)` is half the real part of the two complex sums with `Y` and with `Yᴴ`. -/
private theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul (β n : ℕ)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re =
      (2 : ℝ)⁻¹ * (∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
          (Y * gaussianEnsemble β n (Pi.single ab 1)).trace +
        ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace *
          (Yᴴ * gaussianEnsemble β n (Pi.single ab 1)).trace).re := by
  rw [← Finset.sum_add_distrib, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  -- Since the direction is Hermitian, `tr (Yᴴ E) = tr ((E Y)ᴴ)` is the conjugate of `tr (Y E)`.
  have hconj : (Yᴴ * gaussianEnsemble β n (Pi.single ab 1)).trace =
      star (Y * gaussianEnsemble β n (Pi.single ab 1)).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul,
      (isHermitian_gaussianEnsemble β n (Pi.single ab 1)).eq, trace_mul_comm]
  rw [hconj, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- **Real trace covariances of the complex Hermitian ensemble.** For `β ≠ 1` and all complex
matrices `X` and `Y`, the sum over the directions `E ab = gaussianEnsemble β n (Pi.single ab 1)`
of `Re tr (X E ab) * Re tr (Y E ab)` is `(2 n)⁻¹ Re (tr (X Y) + tr (X Yᴴ))`. This is the
covariance of the real linear functionals `Re tr (X H)` and `Re tr (Y H)` of the GUE `H`; it is
`n⁻¹ Re tr (X Y)` for Hermitian `Y`. -/
theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one (hβ : β ≠ 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re =
      (2 * n : ℝ)⁻¹ * ((X * Y).trace + (X * Yᴴ).trace).re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul,
    sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ,
    sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ]
  simp only [Complex.add_re, inv_mul_eq_div, Complex.div_natCast_re]
  ring

/-- **Real trace covariances of the complex Hermitian ensemble**, with one matrix Hermitian. For
`β ≠ 1`, a complex matrix `X` and a Hermitian matrix `Y`, the sum over the directions
`E ab = gaussianEnsemble β n (Pi.single ab 1)` of `Re tr (X E ab) * Re tr (Y E ab)` is
`n⁻¹ Re tr (X Y)`, which is `(2 / (β n)) Re tr (X Y)` at `β = 2`. -/
theorem sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one_of_isHermitian
    (hβ : β ≠ 1) (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ}
    (hY : Y.IsHermitian) :
    ∑ ab, (X * gaussianEnsemble β n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble β n (Pi.single ab 1)).trace.re = (n : ℝ)⁻¹ * (X * Y).trace.re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul_of_ne_one hβ, hY.eq,
    Complex.add_re]
  ring

/-- **Real trace covariances of the real symmetric ensemble.** For `β = 1` and all complex
matrices `X` and `Y`, the sum over the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)`
of `Re tr (X E ab) * Re tr (Y E ab)` is
`(2 n)⁻¹ Re (tr (X Y) + tr (X Yᵀ) + tr (X Yᴴ) + tr (X Yᴴᵀ))`. This is the covariance of the real
linear functionals `Re tr (X H)` and `Re tr (Y H)` of the GOE `H`; it is `(2 / n) Re tr (X Y)` for
real symmetric `Y`. -/
theorem sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re =
      (2 * n : ℝ)⁻¹ *
        ((X * Y).trace + (X * Yᵀ).trace + (X * Yᴴ).trace + (X * Yᴴᵀ).trace).re := by
  rw [sum_re_trace_mul_gaussianEnsemble_single_mul_re_trace_mul,
    sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul,
    sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul]
  simp only [Complex.add_re, inv_mul_eq_div, Complex.div_natCast_re]
  ring

/-- **Real trace covariances of the real symmetric ensemble**, with one matrix real symmetric.
For `β = 1`, a complex matrix `X` and a matrix `Y` that is Hermitian and symmetric, that is real
symmetric, the sum over the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of
`Re tr (X E ab) * Re tr (Y E ab)` is `(2 / n) Re tr (X Y)`. -/
theorem sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul_of_isHermitian_of_isSymm
    (X : Matrix (Fin n) (Fin n) ℂ) {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.IsHermitian)
    (hYt : Y.IsSymm) :
    ∑ ab, (X * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re *
        (Y * gaussianEnsemble 1 n (Pi.single ab 1)).trace.re =
      (2 / n : ℝ) * (X * Y).trace.re := by
  rw [sum_re_trace_mul_gaussianEnsemble_one_single_mul_re_trace_mul, hY.eq, hYt.eq]
  simp only [Complex.add_re]
  ring

/-- **Bilinear forms of the complex Hermitian directions.** For `β ≠ 1` and all vectors, the sum
over the directions `E ab = gaussianEnsemble β n (Pi.single ab 1)` of
`(w ⬝ᵥ E ab *ᵥ v) * (w' ⬝ᵥ E ab *ᵥ v')` is `n⁻¹ (w ⬝ᵥ v') (w' ⬝ᵥ v)`. -/
theorem sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one (hβ : β ≠ 1)
    (w v w' v' : Fin n → ℂ) :
    ∑ ab, (w ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v) *
        (w' ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v') =
      (n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v)) := by
  -- Each bilinear form is the trace of a rank-one matrix times the direction.
  simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
  rw [sum_trace_mul_gaussianEnsemble_single_mul_trace_mul_of_ne_one hβ]
  simp only [vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm v]

/-- **Bilinear forms of the real symmetric directions.** For `β = 1` and all vectors, the sum
over the directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of
`(w ⬝ᵥ E ab *ᵥ v) * (w' ⬝ᵥ E ab *ᵥ v')` is `n⁻¹ ((w ⬝ᵥ v') (w' ⬝ᵥ v) + (w ⬝ᵥ w') (v ⬝ᵥ v'))`. -/
theorem sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul (w v w' v' : Fin n → ℂ) :
    ∑ ab, (w ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v) *
        (w' ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v') =
      (n : ℂ)⁻¹ * ((w ⬝ᵥ v') * (w' ⬝ᵥ v) + (w ⬝ᵥ w') * (v ⬝ᵥ v')) := by
  -- Each bilinear form is the trace of a rank-one matrix times the direction.
  simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul]
  rw [sum_trace_mul_gaussianEnsemble_one_single_mul_trace_mul]
  simp only [transpose_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v]

/-- A sum of squared norms of the bilinear forms `star u ⬝ᵥ E ab *ᵥ v` of Hermitian directions,
written as the sum of the products `(star u ⬝ᵥ E ab *ᵥ v) * (star v ⬝ᵥ E ab *ᵥ u)` in `ℂ`. -/
private theorem ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq (β n : ℕ)
    (u v : Fin n → ℂ) :
    ((∑ ab, ‖star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v‖ ^ 2 : ℝ) : ℂ) =
      ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v) *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u) := by
  push_cast
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [← Complex.mul_conj', ← Complex.star_def,
    (isHermitian_gaussianEnsemble β n _).star_dotProduct_mulVec_comm]

/-- **The drift sum for the complex Hermitian ensemble.** For `β ≠ 1`, the sum over the directions
`E ab = gaussianEnsemble β n (Pi.single ab 1)` of `‖star u ⬝ᵥ E ab *ᵥ v‖²` is
`n⁻¹ (star u ⬝ᵥ u) (star v ⬝ᵥ v)`, so it is `n⁻¹` for unit vectors. -/
theorem sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq_of_ne_one (hβ : β ≠ 1)
    (u v : Fin n → ℂ) :
    ∑ ab, ‖star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v‖ ^ 2 =
      (n : ℝ)⁻¹ * (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq β n u v
  rw [sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one hβ,
    star_dotProduct_self_eq_ofReal_re u, star_dotProduct_self_eq_ofReal_re v,
    RCLike.re_to_complex, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; ring)

/-- **The drift sum for the real symmetric ensemble.** For `β = 1`, the sum over the directions
`E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of `‖star u ⬝ᵥ E ab *ᵥ v‖²` is
`n⁻¹ ((star u ⬝ᵥ u) (star v ⬝ᵥ v) + ‖u ⬝ᵥ v‖²)`, so it is `n⁻¹` for unit vectors with
`u ⬝ᵥ v = 0`, for instance real orthogonal unit vectors. -/
theorem sum_norm_star_dotProduct_mulVec_gaussianEnsemble_one_single_sq (u v : Fin n → ℂ) :
    ∑ ab, ‖star u ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v‖ ^ 2 =
      (n : ℝ)⁻¹ * ((star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re + ‖u ⬝ᵥ v‖ ^ 2) := by
  have h := ofReal_sum_norm_star_dotProduct_mulVec_gaussianEnsemble_single_sq 1 n u v
  rw [sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul, star_dotProduct_star,
    dotProduct_comm v u, Complex.star_def, Complex.conj_mul'] at h
  rw [star_dotProduct_self_eq_ofReal_re u, star_dotProduct_self_eq_ofReal_re v,
    RCLike.re_to_complex, RCLike.re_to_complex, RCLike.ofReal_eq_complex_ofReal] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; ring)

/-- For Hermitian directions, the sum of products of the real parts of the quadratic forms
`star u ⬝ᵥ E ab *ᵥ u` and `star v ⬝ᵥ E ab *ᵥ v` is the real part of the sum of their products. -/
private theorem sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single (β n : ℕ)
    (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v).re =
      (∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u) *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v)).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  have hu := (isHermitian_gaussianEnsemble β n (Pi.single ab 1)).im_star_dotProduct_mulVec_self u
  rw [RCLike.im_to_complex] at hu
  rw [Complex.mul_re, hu, zero_mul, sub_zero]

/-- **The bracket sum for the complex Hermitian ensemble.** For `β ≠ 1`, the sum over the
directions `E ab = gaussianEnsemble β n (Pi.single ab 1)` of the products of the real parts of
`star u ⬝ᵥ E ab *ᵥ u` and `star v ⬝ᵥ E ab *ᵥ v` is `n⁻¹ ‖star u ⬝ᵥ v‖²`: it is `n⁻¹` for a unit
vector `u = v` and vanishes for orthogonal `u` and `v`. -/
theorem sum_re_star_dotProduct_mulVec_gaussianEnsemble_single_mul_re_of_ne_one (hβ : β ≠ 1)
    (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble β n (Pi.single ab 1) *ᵥ v).re =
      (n : ℝ)⁻¹ * ‖star u ⬝ᵥ v‖ ^ 2 := by
  rw [sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single,
    sum_dotProduct_mulVec_gaussianEnsemble_single_mul_of_ne_one hβ, star_dotProduct v u,
    Complex.star_def, Complex.mul_conj']
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  norm_cast

/-- **The bracket sum for the real symmetric ensemble.** For `β = 1`, the sum over the
directions `E ab = gaussianEnsemble 1 n (Pi.single ab 1)` of the products of the real parts of
`star u ⬝ᵥ E ab *ᵥ u` and `star v ⬝ᵥ E ab *ᵥ v` is `n⁻¹ (‖star u ⬝ᵥ v‖² + ‖u ⬝ᵥ v‖²)`: it is
`2 / n` for a real unit vector `u = v` and vanishes for real orthogonal `u` and `v`. -/
theorem sum_re_star_dotProduct_mulVec_gaussianEnsemble_one_single_mul_re (u v : Fin n → ℂ) :
    ∑ ab, (star u ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ u).re *
        (star v ⬝ᵥ gaussianEnsemble 1 n (Pi.single ab 1) *ᵥ v).re =
      (n : ℝ)⁻¹ * (‖star u ⬝ᵥ v‖ ^ 2 + ‖u ⬝ᵥ v‖ ^ 2) := by
  rw [sum_re_mul_re_star_dotProduct_mulVec_gaussianEnsemble_single,
    sum_dotProduct_mulVec_gaussianEnsemble_one_single_mul, star_dotProduct v u,
    star_dotProduct_star, dotProduct_comm v u, Complex.star_def, Complex.mul_conj',
    Complex.conj_mul']
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  norm_cast

end Probability

end TauCeti
