/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import TauCeti.LinearAlgebra.Matrix.Charpoly.RankOne
import TauCeti.Probability.Distributions.Dirichlet.LinearForm
import TauCeti.Probability.RandomMatrices.CircularUnitary.Entries

/-!
# The rank-one Harish-Chandra–Itzykson–Zuber integral

The Harish-Chandra–Itzykson–Zuber formula for `∫ exp (t tr (A U B U⋆)) dU`, over the unitary group
`U(n)` with its Haar probability measure, divides by the Vandermonde determinant of the eigenvalues
of `A`. When `A` has rank at most one and `n ≥ 3`, this determinant is zero. This file evaluates the
integral in that case, for arbitrary complex matrices `A` of rank at most one and `B`. Write `a` for
the trace of `A` and `b₁, …, bₙ` for the eigenvalues of `B`, listed with algebraic multiplicity. If
`n ≥ 1`, the eigenvalues of `A` are `a`, once, and zero.

Let `n ≥ 1`. The integral depends only on the eigenvalues, so `A` and `B` may be taken diagonal, and
then `tr (A U B U⋆) = a ∑ j, b_j |U i j|²` for one row `i`. The squared absolute values in a row of
a Haar-random unitary matrix are a uniform point of the simplex. The exponential moments of linear
forms on the simplex then give the integral as the everywhere convergent series
`∑ k, (n - 1)! / (n - 1 + k)! h_k(b) (t a) ^ k` in the complete homogeneous symmetric polynomials
`h_k`, with no assumption on the eigenvalues of `B`; for `n = 0` the series has the value `1` of
the integral as its only nonzero term. When the eigenvalues are distinct and `t a ≠ 0`, the
integral is `(n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`.

## Main results

* `Matrix.IsEigenvalueEnumeration.unitaryOrbitalIntegral_single_left`: the orbital integral as an
  exponential moment on the simplex, when `A` has at most one nonzero eigenvalue.
* `Matrix.hasSum_integral_exp_mul_trace_of_rank_le_one`: the series, for every `B` and `t`.
* `Matrix.integral_exp_mul_trace_eq_sum_div_of_rank_le_one`: the closed form when the eigenvalues
  of `B` are distinct.
* `Matrix.hasSum_unitaryOrbitalIntegral_of_rank_le_one`,
  `Matrix.unitaryOrbitalIntegral_eq_sum_div_of_rank_le_one`: the same two results at `t = 1`, for
  `Matrix.unitaryOrbitalIntegral`.
* `Matrix.IsHermitian.hasSum_integral_exp_mul_trace_of_rank_le_one`,
  `Matrix.IsHermitian.integral_exp_mul_trace_eq_sum_div_of_rank_eq_one`: the real series and closed
  form for Hermitian matrices.

## References

* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421,
  §3 (the integral for general `A`).
-/

public section

open Complex MeasureTheory TauCeti TauCeti.Probability
open scoped Nat

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {b : ι → ℂ}

/-- **The unitary orbital integral on the simplex.** If `A` has the eigenvalue `a` and otherwise
only the eigenvalue zero, and `B` has the eigenvalues `b`, then `∫ exp (tr (A U B U⋆)) dU` is the
mean of `exp (a ∑ j, b_j x_j)` for a uniform point `x` of the simplex. The size `n` is at least one,
as `A` has the eigenvalue `a`. -/
theorem IsEigenvalueEnumeration.unitaryOrbitalIntegral_single_left {i : ι} {a : ℂ}
    (hA : A.IsEigenvalueEnumeration (Pi.single i a)) (hB : B.IsEigenvalueEnumeration b) :
    unitaryOrbitalIntegral A B =
      ∫ x, exp (a * ∑ j, b j * x j) ∂dirichletMeasure fun _ : ι ↦ 1 := by
  have hcont := continuous_norm_sq_unitaryGroup (𝕜 := ℂ) (fun _ : ι ↦ i) (fun j ↦ j)
  rw [isEigenvalueEnumeration_iff_charpoly_eq_prod, ← charpoly_diagonal] at hA hB
  rw [unitaryOrbitalIntegral_congr_charpoly hA hB, unitaryOrbitalIntegral_def,
    ← map_norm_sq_row_haarProb_unitaryGroup i,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun U ↦ congrArg exp ?_)
  -- For diagonal matrices only the row `i` of `U` enters the trace.
  rw [diagonal_single, Matrix.mul_assoc, Matrix.mul_assoc, trace_single_mul, smul_eq_mul,
    Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [diagonal_mul, star_eq_conjTranspose, mul_left_comm (U.val i j) (b j), mul_conj,
    normSq_eq_norm_sq]

/-- The integral with a parameter `t` and `A` of rank at most one, on the simplex. -/
private theorem integral_exp_mul_trace_eq_integral_dirichletMeasure [Nonempty ι] (hA : A.rank ≤ 1)
    (hB : B.IsEigenvalueEnumeration b) (t : ℂ) :
    ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) =
      ∫ x, exp (t * A.trace * ∑ j, b j * x j) ∂dirichletMeasure fun _ : ι ↦ 1 := by
  have h := (isEigenvalueEnumeration_single_trace_of_rank_le_one hA (Classical.arbitrary ι)).smul t
  rw [← Pi.single_smul, smul_eq_mul] at h
  rw [← unitaryOrbitalIntegral_smul_left_eq_integral, h.unitaryOrbitalIntegral_single_left hB]

/-- **The rank-one Harish-Chandra–Itzykson–Zuber integral as a power series.** Let `A` and `B` be
complex `n × n` matrices, `A` of rank at most one with trace `a`, and let `b` list the eigenvalues
of `B`. Then `∫ exp (t tr (A U B U⋆)) dU = ∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * (t a) ^ k` for
every complex `t`. The eigenvalues of `B` may be repeated, and the term `k = 0` is the value `1`
at `t = 0`. -/
theorem hasSum_integral_exp_mul_trace_of_rank_le_one (hA : A.rank ≤ 1)
    (hB : B.IsEigenvalueEnumeration b) (t : ℂ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℂ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℂ k) * (t * A.trace) ^ k)
      (∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    convert hasSum_single (0 : ℕ) fun k hk ↦ ?_
    · simp [trace]
    · simp [trace, hk]
  | inr h =>
    rw [integral_exp_mul_trace_eq_integral_dirichletMeasure hA hB]
    simp only [Complex.exp_eq_exp_ℂ]
    exact hasSum_integral_exp_sum_mul_dirichletMeasure_one b _

/-- **The rank-one Harish-Chandra–Itzykson–Zuber formula.** Let `A` and `B` be complex `n × n`
matrices, `A` of rank at most one with trace `a ≠ 0`, and let the eigenvalues `b` of `B` be
distinct. Then, for `t ≠ 0`,
`∫ exp (t tr (A U B U⋆)) dU = (n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`. -/
theorem integral_exp_mul_trace_eq_sum_div_of_rank_le_one (hA : A.rank ≤ 1) (hA' : A.trace ≠ 0)
    (hB : B.IsEigenvalueEnumeration b) (hb : Function.Injective b) {t : ℂ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! * ∑ j, exp (t * A.trace * b j) /
        ∏ i ∈ Finset.univ.erase j, (t * A.trace * (b j - b i)) := by
  have : Nonempty ι := by
    by_contra h
    have := not_nonempty_iff.1 h
    exact hA' (by simp [trace])
  rw [integral_exp_mul_trace_eq_integral_dirichletMeasure hA hB]
  simp only [Complex.exp_eq_exp_ℂ]
  exact integral_exp_sum_mul_dirichletMeasure_one hb (mul_ne_zero ht hA')

/-- **The rank-one unitary orbital integral as a power series.** If `A` has rank at most one and
trace `a`, and `b` lists the eigenvalues of `B`, which may be repeated, then
`∫ exp (tr (A U B U⋆)) dU = ∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * a ^ k`. -/
theorem hasSum_unitaryOrbitalIntegral_of_rank_le_one (hA : A.rank ≤ 1)
    (hB : B.IsEigenvalueEnumeration b) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℂ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℂ k) * A.trace ^ k)
      (unitaryOrbitalIntegral A B) := by
  simpa only [unitaryOrbitalIntegral_def, one_mul] using
    hasSum_integral_exp_mul_trace_of_rank_le_one hA hB 1

/-- **The rank-one unitary orbital integral** for distinct eigenvalues `b` of `B`: if `A` has rank
at most one and trace `a ≠ 0`, then
`∫ exp (tr (A U B U⋆)) dU = (n - 1)! ∑ j, exp (a b_j) / ∏_{i ≠ j} (a (b_j - b_i))`. -/
theorem unitaryOrbitalIntegral_eq_sum_div_of_rank_le_one (hA : A.rank ≤ 1) (hA' : A.trace ≠ 0)
    (hB : B.IsEigenvalueEnumeration b) (hb : Function.Injective b) :
    unitaryOrbitalIntegral A B = (Fintype.card ι - 1)! * ∑ j, exp (A.trace * b j) /
      ∏ i ∈ Finset.univ.erase j, (A.trace * (b j - b i)) := by
  simpa only [unitaryOrbitalIntegral_def, one_mul] using
    integral_exp_mul_trace_eq_sum_div_of_rank_le_one hA hA' hB hb one_ne_zero

/-- **The rank-one Harish-Chandra–Itzykson–Zuber integral of Hermitian matrices as a power
series.** Let `A` and `B` be Hermitian `n × n` matrices, `A` of rank at most one with trace `a`, and
let `b` list the eigenvalues of `B`, which may be repeated. Then, for every real `t`,
`∫ exp (t tr (A U B U⋆)) dU = ∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * (t a) ^ k`, where every
quantity is real. -/
theorem IsHermitian.hasSum_integral_exp_mul_trace_of_rank_le_one (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hr : A.rank ≤ 1) {b : ι → ℝ}
    (hb : B.IsEigenvalueEnumeration fun i ↦ (b i : ℂ)) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℝ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℝ k) * (t * A.trace.re) ^ k)
      (∫ U : unitaryGroup ι ℂ, Real.exp (t * (A * U.val * B * star U.val).trace.re)
        ∂haarProb (unitaryGroup ι ℂ)) := by
  have hAtr : (A.trace.re : ℂ) = A.trace := by
    rw [← conj_eq_iff_re, starRingEnd_apply, ← trace_conjTranspose, hA.eq]
  rw [← hasSum_ofReal, hA.ofReal_integral_exp_mul_trace hB]
  refine (Matrix.hasSum_integral_exp_mul_trace_of_rank_le_one hr hb t).congr_fun fun k ↦ ?_
  have hh : ((MvPolynomial.eval b (MvPolynomial.hsymm ι ℝ k) : ℝ) : ℂ) =
      MvPolynomial.eval (fun i ↦ (b i : ℂ)) (MvPolynomial.hsymm ι ℂ k) := by
    rw [← ofRealHom_eq_coe, MvPolynomial.eval₂_comp, ← MvPolynomial.eval_map,
      MvPolynomial.map_hsymm]
    simp only [Function.comp_def, ofRealHom_eq_coe]
  push_cast
  rw [hh, hAtr]

/-- **The rank-one Harish-Chandra–Itzykson–Zuber formula for Hermitian matrices.** Let `A` and `B`
be Hermitian `n × n` matrices, `A` of rank one with trace `a`, and let the eigenvalues `b` of `B` be
distinct. Then, for real `t ≠ 0`,
`∫ exp (t tr (A U B U⋆)) dU = (n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`, where
every quantity is real. -/
theorem IsHermitian.integral_exp_mul_trace_eq_sum_div_of_rank_eq_one (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hr : A.rank = 1) {b : ι → ℝ}
    (hb : B.IsEigenvalueEnumeration fun i ↦ (b i : ℂ)) (hb' : Function.Injective b) {t : ℝ}
    (ht : t ≠ 0) :
    ∫ U : unitaryGroup ι ℂ, Real.exp (t * (A * U.val * B * star U.val).trace.re)
        ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! * ∑ j, Real.exp (t * A.trace.re * b j) /
        ∏ i ∈ Finset.univ.erase j, (t * A.trace.re * (b j - b i)) := by
  have hAtr : (A.trace.re : ℂ) = A.trace := by
    rw [← conj_eq_iff_re, starRingEnd_apply, ← trace_conjTranspose, hA.eq]
  -- A Hermitian matrix with only the eigenvalue zero is zero, so the trace of `A` is not zero.
  have ha : A.trace ≠ 0 := fun h0 ↦ by
    have hA0 : A ≠ 0 := fun h ↦ by simp [h] at hr
    refine hA0 (hA.eigenvalues_eq_zero_iff.1 (funext fun i ↦ ?_))
    have h := isEigenvalueEnumeration_single_trace_of_rank_le_one hr.le i
    rw [h0, Pi.single_zero] at h
    have hi := hA.isEigenvalueEnumeration_eigenvalues.range_eq_spectrum.trans
      h.range_eq_spectrum.symm |>.subset (Set.mem_range_self i)
    obtain ⟨_, hi⟩ := hi
    simpa using hi.symm
  apply ofReal_injective
  rw [hA.ofReal_integral_exp_mul_trace hB]
  push_cast
  simp only [hAtr]
  exact integral_exp_mul_trace_eq_sum_div_of_rank_le_one hr.le ha hb (ofReal_injective.comp hb')
    (ofReal_ne_zero.2 ht)

end Matrix
