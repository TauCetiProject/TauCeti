/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Probability.Distributions.Dirichlet.LinearForm
import TauCeti.Probability.RandomMatrices.CircularUnitary.Entries

/-!
# The rank-one Harish-Chandra-Itzykson-Zuber integral

For Hermitian `n × n` matrices `A` and `B`, the Harish-Chandra-Itzykson-Zuber integral is
`∫ exp (t tr (A U B U⋆)) dU` over normalized Haar measure on the unitary group `U(n)`. This file
evaluates it when `A` has rank at most one. Write `a` for the trace of `A`, its only possibly
nonzero eigenvalue, and `b₁, …, bₙ` for the eigenvalues of `B`.

The random variable `tr (A U B U⋆)` is `a ∑ j, b_j |W_{ij}|²` for a Haar-random unitary matrix `W`
and a fixed row `i`, and the squared absolute values in a row of `W` are a uniform point of the
simplex. The moments of linear forms on the simplex then give the integral as the everywhere
convergent series `∑ k, (n - 1)! / (n - 1 + k)! h_k(b) (t a) ^ k` in the complete homogeneous
symmetric polynomials `h_k`, with no assumption on the eigenvalues of `B`. When these are distinct
and `t a ≠ 0`, the integral is `(n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`.

## Main results

* `Matrix.IsHermitian.map_re_trace_mul_haarProb_unitaryGroup`: the law of `tr (A U B U⋆)`.
* `Matrix.IsHermitian.hasSum_integral_exp_trace_mul_unitaryGroup`: the series for the rank-one
  integral, for every Hermitian `B`.
* `Matrix.IsHermitian.integral_exp_trace_mul_unitaryGroup`: the closed form when `B` has simple
  spectrum.

## References

* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411-421,
  §3 (the integral for general `A`).
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability
open scoped Nat

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- In eigenbases of `A` and `B`, with `W` the matrix of `U` in these bases,
`tr (A U B U⋆) = ∑ i j, a_i b_j |W i j|²`. -/
private theorem re_trace_mul_eq_sum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (U : unitaryGroup ι ℂ) :
    (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re =
      ∑ i, hA.eigenvalues i * ∑ j, hB.eigenvalues j *
        ‖((hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary : unitaryGroup ι ℂ) :
          Matrix ι ι ℂ) i j‖ ^ 2 := by
  set W : unitaryGroup ι ℂ := hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary with hW
  have hWm : (W : Matrix ι ι ℂ) =
      star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * U * hB.eigenvectorUnitary := by
    simp [hW]
  have htrace : (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace =
      (diagonal (RCLike.ofReal ∘ hA.eigenvalues) * ((W : Matrix ι ι ℂ) *
        diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star (W : Matrix ι ι ℂ))).trace := by
    conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Unitary.conjStarAlgAut_apply, mul_assoc, mul_assoc, trace_mul_comm]
    simp only [hWm, star_mul, star_star, mul_assoc]
  rw [htrace, trace, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hentry (j : ι) :
      ((W : Matrix ι ι ℂ) * (diagonal (RCLike.ofReal ∘ hB.eigenvalues) : Matrix ι ι ℂ)) i j *
        star (W : Matrix ι ι ℂ) j i =
          ((hB.eigenvalues j * ‖(W : Matrix ι ι ℂ) i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_diagonal, star_apply, mul_right_comm, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    simp [mul_comm]
  rw [diag_apply, diagonal_mul, Matrix.mul_apply, sum_congr rfl fun j _ ↦ hentry j,
    ← Complex.ofReal_sum]
  rw [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul,
    Complex.ofReal_re]

/-- A Hermitian matrix of rank at most one has its trace as an eigenvalue, and all its other
eigenvalues vanish. -/
private theorem exists_eigenvalues_eq_trace [Nonempty ι] (hA : A.IsHermitian) (hr : A.rank ≤ 1) :
    ∃ i, hA.eigenvalues i = A.trace.re ∧ ∀ j, j ≠ i → hA.eigenvalues j = 0 := by
  have hsub : Subsingleton {i // hA.eigenvalues i ≠ 0} := by
    rwa [← Fintype.card_le_one_iff_subsingleton, ← hA.rank_eq_card_non_zero_eigs]
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → hA.eigenvalues j = 0 := by
    by_cases h : ∃ i, hA.eigenvalues i ≠ 0
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hj ↦ by_contra fun hj' ↦ hj ?_⟩
      exact congrArg Subtype.val (Subsingleton.elim (⟨j, hj'⟩ : {i // _ ≠ _}) ⟨i, hi⟩)
    · push Not at h
      exact ⟨Classical.arbitrary ι, fun j _ ↦ h j⟩
  refine ⟨i, ?_, hi⟩
  rw [hA.trace_eq_sum_eigenvalues, sum_eq_single i (fun j _ hj ↦ by simp [hi j hj]) (by simp)]
  simp

/-- **The law of `tr (A U B U⋆)` for a Haar-random unitary matrix `U`**, where `A` and `B` are
Hermitian and `A` has rank at most one: it is the law of `tr A * ∑ i, b_i x_i`, where `b` are the
eigenvalues of `B` and `x` is uniform on the simplex. -/
theorem map_re_trace_mul_haarProb_unitaryGroup [Nonempty ι] (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hr : A.rank ≤ 1) :
    (haarProb (unitaryGroup ι ℂ)).map
        (fun U : unitaryGroup ι ℂ ↦
          (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re) =
      (dirichletMeasure fun _ : ι ↦ 1).map
        fun x ↦ A.trace.re * ∑ i, hB.eigenvalues i * x i := by
  obtain ⟨i, hi, hi0⟩ := hA.exists_eigenvalues_eq_trace hr
  have hcont : Continuous fun U : unitaryGroup ι ℂ ↦
      WithLp.toLp 2 fun j ↦ ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 :=
    (PiLp.continuous_toLp 2 _).comp <|
      continuous_pi fun j ↦ (continuous_subtypeVal.matrix_elem i j).norm.pow 2
  -- Haar measure is invariant under `U ↦ P⁻¹ * U * Q`, with `P` and `Q` the eigenvector matrices.
  have hmp : MeasurePreserving
      (fun U : unitaryGroup ι ℂ ↦ hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary)
      (haarProb (unitaryGroup ι ℂ)) (haarProb (unitaryGroup ι ℂ)) :=
    (measurePreserving_mul_right _ hB.eigenvectorUnitary).comp
      (measurePreserving_mul_left _ hA.eigenvectorUnitary⁻¹)
  have hfun : (fun U : unitaryGroup ι ℂ ↦
      (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re) =
      (fun x : EuclideanSpace ℝ ι ↦ A.trace.re * ∑ i, hB.eigenvalues i * x i) ∘
        (fun U : unitaryGroup ι ℂ ↦ WithLp.toLp 2 fun j ↦ ‖(U : Matrix ι ι ℂ) i j‖ ^ 2) ∘
          fun U ↦ hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary := by
    funext U
    rw [re_trace_mul_eq_sum hA hB, sum_eq_single i (fun j _ hj ↦ by rw [hi0 j hj, zero_mul])
      (by simp), hi]
    simp only [Function.comp_apply]
  rw [hfun, ← Measure.map_map (by fun_prop) (hcont.measurable.comp hmp.measurable),
    ← Measure.map_map hcont.measurable hmp.measurable, hmp.map_eq,
    map_norm_sq_row_haarProb_unitaryGroup]

/-- The rank-one integral as a moment-generating function on the simplex. -/
private theorem integral_exp_trace_mul_eq_mgf [Nonempty ι] (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hr : A.rank ≤ 1) (t : ℝ) :
    ∫ U : unitaryGroup ι ℂ,
        Real.exp (t * (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re)
          ∂haarProb (unitaryGroup ι ℂ) =
      mgf (fun x ↦ ∑ i, hB.eigenvalues i * x i) (dirichletMeasure fun _ : ι ↦ 1)
        (t * A.trace.re) := by
  have hcont : Continuous fun U : unitaryGroup ι ℂ ↦
      (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re := by
    fun_prop
  have h := congrArg (fun ν ↦ ∫ y, Real.exp (t * y) ∂ν)
    (hA.map_re_trace_mul_haarProb_unitaryGroup hB hr)
  rw [integral_map hcont.measurable.aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at h
  simpa only [mgf, mul_assoc] using h

/-- **The rank-one Harish-Chandra-Itzykson-Zuber integral as a power series.** Let `A` and `B` be
Hermitian `n × n` matrices, `A` of rank at most one with trace `a`, and let `b` be the eigenvalues
of `B`. Then, over normalized Haar measure on `U(n)`,
`∫ exp (t tr (A U B U⋆)) dU = ∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * (t a) ^ k`. The eigenvalues
of `B` may be repeated, and the term `k = 0` is the value `1` at `t = 0`. -/
theorem hasSum_integral_exp_trace_mul_unitaryGroup (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hr : A.rank ≤ 1) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℝ) *
        MvPolynomial.eval hB.eigenvalues (MvPolynomial.hsymm ι ℝ k) * (t * A.trace.re) ^ k)
      (∫ U : unitaryGroup ι ℂ,
        Real.exp (t * (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re)
          ∂haarProb (unitaryGroup ι ℂ)) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    convert hasSum_single (0 : ℕ) fun k hk ↦ ?_
    · simp [Matrix.trace]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [Matrix.trace]
  | inr h =>
    rw [hA.integral_exp_trace_mul_eq_mgf hB hr]
    exact hasSum_mgf_sum_mul_dirichletMeasure_one _ _

/-- **The rank-one Harish-Chandra-Itzykson-Zuber formula for simple spectrum.** Let `A` and `B` be
Hermitian `n × n` matrices, `A` of rank one with trace `a`, and let the eigenvalues `b` of `B` be
distinct. Then, over normalized Haar measure on `U(n)` and for `t ≠ 0`,
`∫ exp (t tr (A U B U⋆)) dU = (n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`. -/
theorem integral_exp_trace_mul_unitaryGroup (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hr : A.rank = 1) (hb : Function.Injective hB.eigenvalues) {t : ℝ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup ι ℂ,
        Real.exp (t * (A * ((U : Matrix ι ι ℂ) * B * star (U : Matrix ι ι ℂ))).trace.re)
          ∂haarProb (unitaryGroup ι ℂ) =
      (Fintype.card ι - 1)! * ∑ j, Real.exp (t * A.trace.re * hB.eigenvalues j) /
        ∏ i ∈ univ.erase j, (t * A.trace.re * (hB.eigenvalues j - hB.eigenvalues i)) := by
  have : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.1 h
    simp [Subsingleton.elim A 0] at hr
  have ha : A.trace.re ≠ 0 := by
    obtain ⟨i, hi, hi0⟩ := hA.exists_eigenvalues_eq_trace hr.le
    intro h0
    have hall (j : ι) : hA.eigenvalues j = 0 := by
      by_cases hj : j = i
      · rw [hj, hi, h0]
      · exact hi0 j hj
    simp [hA.rank_eq_card_non_zero_eigs, hall] at hr
  rw [hA.integral_exp_trace_mul_eq_mgf hB hr.le,
    mgf_sum_mul_dirichletMeasure_one hb (mul_ne_zero ht ha)]

end Matrix.IsHermitian
