/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.RandomMatrices.CircularUnitary.OrbitalIntegral.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Enumeration
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.Probability.Distributions.Dirichlet.LinearForm
import TauCeti.Probability.RandomMatrices.CircularUnitary.Entries

/-!
# The rank-one Harish-Chandra-Itzykson-Zuber integral

For Hermitian `n × n` matrices `A` and `B`, the Harish-Chandra-Itzykson-Zuber integral is
`∫ exp (t tr (A U B U⋆)) dU` over normalized Haar measure on the unitary group `U(n)`. This file
evaluates it when `A` has rank at most one. Write `a` for the trace of `A` and `b₁, …, bₙ` for the
eigenvalues of `B`.

For `n ≥ 1`, the only possibly nonzero eigenvalue of `A` is `a`. The random variable
`tr (A U B U⋆)` has the law of `a ∑ j, b_j |W_{ij}|²` for a Haar-random unitary matrix `W`
and a fixed row `i`, and the squared absolute values in a row of `W` are a uniform point of the
simplex. The moments of linear forms on the simplex then give the integral as the everywhere
convergent series `∑ k, (n - 1)! / (n - 1 + k)! h_k(b) (t a) ^ k` in the complete homogeneous
symmetric polynomials `h_k`, with no assumption on the eigenvalues of `B`. When these are distinct
and `t a ≠ 0`, the integral is `(n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`.

For arbitrary complex matrices, the orbital integral depends only on the two characteristic
polynomials. Replacing the matrices by diagonal representatives gives the same formulas for
the complex exponential integral, without asserting equality in distribution.

## Main results

* `Matrix.hasSum_unitaryOrbitalIntegral_of_rank_le_one` and
  `Matrix.unitaryOrbitalIntegral_of_rank_le_one`: the complex series and closed form.

* `Matrix.IsHermitian.map_re_trace_mul_haarProb_unitaryGroup_of_rank_le_one`:
  the law of `tr (A U B U⋆)` for `n ≥ 1`.
* `Matrix.IsHermitian.hasSum_integral_exp_mul_trace_of_rank_le_one`: the series for the
  rank-one integral for every Hermitian `B`, including `n = 0`.
* `Matrix.IsHermitian.integral_exp_mul_trace_of_rank_eq_one`: the closed form when `B` has simple
  spectrum.

## References

* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411-421,
  §3 (the integral for general `A`).
-/

public section

open MeasureTheory ProbabilityTheory Finset TauCeti TauCeti.Probability
open scoped Nat

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- For arbitrary complex matrices with the first of rank at most one, the orbital integral
is the exponential transform of a uniform simplex linear form. The reduction preserves the
integral even when the matrices are not normal. -/
theorem unitaryOrbitalIntegral_eq_integral_dirichletMeasure_of_rank_le_one [Nonempty ι]
    (hr : A.rank ≤ 1) {b : ι → ℂ} (hb : B.IsEigenvalueEnumeration b) :
    unitaryOrbitalIntegral A B =
      ∫ x, Complex.exp (A.trace * ∑ j, b j * (x j : ℂ)) ∂dirichletMeasure fun _ : ι ↦ 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- A rank-one matrix has the same characteristic polynomial as a single diagonal entry.
  have hcp (M : Matrix ι ι ℂ) (h : M.rank ≤ 1) :
      M.charpoly = Polynomial.X ^ Fintype.card ι -
        M.trace • Polynomial.X ^ (Fintype.card ι - 1) := by
    obtain ⟨L, R, rfl⟩ := M.exists_eq_mul_of_rank_le h
    have heq : L * R = vecMulVec (fun j ↦ L j 0) (R 0) := by
      ext j k
      simp [Matrix.mul_apply, vecMulVec_apply]
    rw [heq, charpoly_vecMulVec, trace_vecMulVec]
  have hc : A.charpoly = (single i i A.trace).charpoly := by
    rw [hcp A hr, hcp _ (rank_single_le_one _ _ _), trace_single_eq_same]
  rw [unitaryOrbitalIntegral_congr_charpoly hc (rfl : B.charpoly = B.charpoly),
    unitaryOrbitalIntegral_eq_diagonal_right _ hb, unitaryOrbitalIntegral_def,
    ← map_norm_sq_row_haarProb_unitaryGroup i, integral_map
      (continuous_norm_sq_unitaryGroup (𝕜 := ℂ) (fun _ ↦ i) (fun j ↦ j)).measurable.aemeasurable
      (by fun_prop)]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  dsimp only
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_single_mul, smul_eq_mul, Matrix.mul_apply]
  congr 2
  refine sum_congr rfl fun j _ ↦ ?_
  simp [diagonal_mul, star_eq_conjTranspose, mul_left_comm (U.val i j) (b j),
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The rank-one orbital integral has an everywhere convergent series, even with repeated
eigenvalues or zero trace. -/
theorem hasSum_unitaryOrbitalIntegral_of_rank_le_one (hr : A.rank ≤ 1)
    {b : ι → ℂ} (hb : B.IsEigenvalueEnumeration b) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℂ) *
        MvPolynomial.eval b (MvPolynomial.hsymm ι ℂ k) * A.trace ^ k)
      (unitaryOrbitalIntegral A B) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    convert hasSum_single (0 : ℕ) fun k hk ↦ ?_
    · simp [unitaryOrbitalIntegral_def, Matrix.trace]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [Matrix.trace]
  | inr h =>
    rw [unitaryOrbitalIntegral_eq_integral_dirichletMeasure_of_rank_le_one hr hb,
      Complex.exp_eq_exp_ℂ]
    exact hasSum_integral_exp_sum_mul_dirichletMeasure_one _ _

/-- The rank-one orbital integral for nonzero trace and distinct complex eigenvalues. -/
theorem unitaryOrbitalIntegral_of_rank_le_one (hr : A.rank ≤ 1) (ha : A.trace ≠ 0)
    {b : ι → ℂ} (hb : B.IsEigenvalueEnumeration b) (hinj : Function.Injective b) :
    unitaryOrbitalIntegral A B = (Fintype.card ι - 1)! *
      ∑ j, Complex.exp (A.trace * b j) / ∏ i ∈ univ.erase j, (A.trace * (b j - b i)) := by
  have : Nonempty ι := by
    by_contra! h
    simp [Matrix.trace] at ha
  rw [unitaryOrbitalIntegral_eq_integral_dirichletMeasure_of_rank_le_one hr hb,
    Complex.exp_eq_exp_ℂ]
  exact integral_exp_sum_mul_dirichletMeasure_one hinj ha

namespace IsHermitian

/-- **The law of `tr (A U B U⋆)` for a Haar-random unitary matrix `U`**, where `A` and `B` are
Hermitian of size `n ≥ 1` and `A` has rank at most one. This is the law of `tr A * ∑ i, b_i x_i`,
where `b` are the eigenvalues of `B` and `x` is uniform on the simplex. -/
theorem map_re_trace_mul_haarProb_unitaryGroup_of_rank_le_one [Nonempty ι] (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hr : A.rank ≤ 1) :
    (haarProb (unitaryGroup ι ℂ)).map
        (fun U : unitaryGroup ι ℂ ↦
          (A * U.val * B * star U.val).trace.re) =
      (dirichletMeasure fun _ : ι ↦ 1).map
        fun x ↦ A.trace.re * ∑ i, hB.eigenvalues i * x i := by
  obtain ⟨i, hi, hi0⟩ := hA.exists_eigenvalues_eq_trace hr
  have hcont := continuous_norm_sq_unitaryGroup (𝕜 := ℂ) (fun _ ↦ i) (fun j ↦ j)
  -- Haar measure is invariant under `U ↦ P⁻¹ * U * Q`, with `P` and `Q` the eigenvector matrices.
  have hmp : MeasurePreserving
      (fun U : unitaryGroup ι ℂ ↦ hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary)
      (haarProb (unitaryGroup ι ℂ)) (haarProb (unitaryGroup ι ℂ)) :=
    (measurePreserving_mul_right _ hB.eigenvectorUnitary).comp
      (measurePreserving_mul_left _ hA.eigenvectorUnitary⁻¹)
  have hfun : (fun U : unitaryGroup ι ℂ ↦
      (A * U.val * B * star U.val).trace.re) =
      (fun x : EuclideanSpace ℝ ι ↦ A.trace.re * ∑ i, hB.eigenvalues i * x i) ∘
        (fun U : unitaryGroup ι ℂ ↦ WithLp.toLp 2 fun j ↦ ‖(U : Matrix ι ι ℂ) i j‖ ^ 2) ∘
          fun U ↦ hA.eigenvectorUnitary⁻¹ * U * hB.eigenvectorUnitary := by
    funext U
    have h := hA.re_trace_cfc_mul_mul_cfc_mul_conjTranspose hB (U : Matrix ι ι ℂ) id id
    rw [cfc_id ℝ A hA.isSelfAdjoint, cfc_id ℝ B hB.isSelfAdjoint,
      sum_eq_single i (fun j _ hj ↦ by simp [hi0 j hj]) (by simp)] at h
    simpa [Matrix.mul_assoc, mul_assoc, star_eq_conjTranspose, hi, mul_sum] using h
  rw [hfun, ← Measure.map_map (by fun_prop) (hcont.measurable.comp hmp.measurable),
    ← Measure.map_map hcont.measurable hmp.measurable, hmp.map_eq,
    map_norm_sq_row_haarProb_unitaryGroup]

/-- Casting the real HCIZ integral gives the orbital integral at the scaled matrix. -/
theorem ofReal_integral_exp_mul_trace (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    Complex.ofReal (∫ U : unitaryGroup ι ℂ, Real.exp (t * (A * U.val * B * star U.val).trace.re)
      ∂haarProb (unitaryGroup ι ℂ)) = unitaryOrbitalIntegral ((t : ℂ) • A) B := by
  rw [← integral_complex_ofReal, unitaryOrbitalIntegral_smul_left_eq_integral]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  simp only [Complex.ofReal_exp, Complex.ofReal_mul]
  congr 2
  rw [← Complex.conj_eq_iff_re, starRingEnd_apply]
  have h := (isHermitian_mul_mul_conjTranspose U.val hB).star_trace_mul A
  rw [hA.eq] at h
  simpa only [star_eq_conjTranspose, Matrix.mul_assoc] using h

omit [Fintype ι] [DecidableEq ι] in
private theorem rank_smul_le_one [Finite ι] (hr : A.rank ≤ 1) (t : ℂ) : (t • A).rank ≤ 1 := by
  classical
  let _ := Fintype.ofFinite ι
  simpa using (rank_mul_le_right (t • (1 : Matrix ι ι ℂ)) A).trans hr

omit [DecidableEq ι] in
private theorem trace_smul_ofReal (hA : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • A).trace = ↑(t * A.trace.re) := by
  classical
  rw [trace_smul, smul_eq_mul, Complex.ofReal_mul, hA.trace_eq_sum_eigenvalues,
    ← RCLike.ofReal_sum]
  simp

/-- **The rank-one Harish-Chandra-Itzykson-Zuber integral as a power series.** Let `A` and `B` be
Hermitian `n × n` matrices, `A` of rank at most one with trace `a`, and let `b` be the eigenvalues
of `B`. Then, over normalized Haar measure on `U(n)`,
`∫ exp (t tr (A U B U⋆)) dU = ∑ k, (n - 1)! / (n - 1 + k)! * h_k(b) * (t a) ^ k`. The eigenvalues
of `B` may be repeated, and the term `k = 0` is the value `1` at `t = 0`. -/
theorem hasSum_integral_exp_mul_trace_of_rank_le_one (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hr : A.rank ≤ 1) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((Fintype.card ι - 1)! / (Fintype.card ι - 1 + k)! : ℝ) *
        MvPolynomial.eval hB.eigenvalues (MvPolynomial.hsymm ι ℝ k) * (t * A.trace.re) ^ k)
      (∫ U : unitaryGroup ι ℂ,
        Real.exp (t * (A * U.val * B * star U.val).trace.re)
          ∂haarProb (unitaryGroup ι ℂ)) := by
  rw [← Complex.hasSum_ofReal, hA.ofReal_integral_exp_mul_trace hB]
  refine (hasSum_unitaryOrbitalIntegral_of_rank_le_one (rank_smul_le_one hr _)
    hB.isEigenvalueEnumeration_eigenvalues).congr_fun fun k ↦ ?_
  rw [hA.trace_smul_ofReal]
  simp [hsymm_eq_sum_piAntidiag, map_sum, map_prod]

/-- **The rank-one Harish-Chandra-Itzykson-Zuber formula for simple spectrum.** Let `A` and `B` be
Hermitian `n × n` matrices, `A` of rank one with trace `a`, and let the eigenvalues `b` of `B` be
distinct. Then, over normalized Haar measure on `U(n)` and for `t ≠ 0`,
`∫ exp (t tr (A U B U⋆)) dU = (n - 1)! ∑ j, exp (t a b_j) / ∏_{i ≠ j} (t a (b_j - b_i))`. -/
theorem integral_exp_mul_trace_of_rank_eq_one (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hr : A.rank = 1) (hb : Function.Injective hB.eigenvalues) {t : ℝ} (ht : t ≠ 0) :
    ∫ U : unitaryGroup ι ℂ,
        Real.exp (t * (A * U.val * B * star U.val).trace.re)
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
      · exact hj ▸ hi.trans h0
      · exact hi0 j hj
    simp [hA.rank_eq_card_non_zero_eigs, hall] at hr
  apply Complex.ofReal_injective
  rw [hA.ofReal_integral_exp_mul_trace hB,
    unitaryOrbitalIntegral_of_rank_le_one (rank_smul_le_one hr.le _)
      (by rw [hA.trace_smul_ofReal]; exact Complex.ofReal_ne_zero.mpr (mul_ne_zero ht ha))
      hB.isEigenvalueEnumeration_eigenvalues (Complex.ofReal_injective.comp hb),
    hA.trace_smul_ofReal]
  push_cast
  rfl

end IsHermitian

end Matrix
