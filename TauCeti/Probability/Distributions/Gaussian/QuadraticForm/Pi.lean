/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm.Basic
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quadratic forms of a vector of independent standard Gaussian coordinates

Let `z` be a vector of `ℝ^ι` whose coordinates are independent standard Gaussian variables, and
let `A` be a real matrix. This file computes the moment-generating function of the quadratic form
`z ⬝ᵥ A *ᵥ z` and bounds it by the trace of `A` when `A` is positive semidefinite.

## Main statements

* `TauCeti.Probability.mgf_dotProduct_mulVec_pi_gaussianReal`: for a real symmetric `A` with
  eigenvalues `λ j`, the moment-generating function is `∏ j, (1 - 2 t λ j) ^ (-1 / 2)`; off the
  domain `∀ j, 2 t λ j < 1` both sides are `0`.
* `TauCeti.Probability.mgf_dotProduct_mulVec_pi_gaussianReal_le`: for a positive semidefinite `A`
  and `2 t tr A < 1`, the moment-generating function is at most `(1 - 2 t tr A) ^ (-1 / 2)`, the
  moment-generating function of `tr A` times a chi-squared variable with one degree of freedom.
* `TauCeti.Probability.mgf_sum_dotProduct_mulVec_pi_gaussianReal_le`: for `k` independent such
  vectors `W i`, the moment-generating function of `∑ i, W i ⬝ᵥ A *ᵥ W i` is at most
  `(1 - 2 t tr A) ^ (-(k / 2))`.

The exponential moments are finite on the same domains
(`TauCeti.Probability.mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal_iff`,
`TauCeti.Probability.mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal` and
`TauCeti.Probability.mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {t : ℝ}

/-- The exponential moment of order `t` of the quadratic form of a real symmetric matrix `A`
under independent standard Gaussian coordinates is finite exactly when `2 * t * λ < 1` for every
eigenvalue `λ` of `A`. -/
theorem mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal_iff (hA : A.IsHermitian)
    (t : ℝ) :
    t ∈ integrableExpSet (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) ↔
      ∀ j, 2 * t * hA.eigenvalues j < 1 := by
  rw [← mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hA t,
    ← map_pi_eq_stdGaussian]
  simp only [integrableExpSet, Set.mem_ofPred_eq]
  rw [integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
  simp only [real_inner_comm (A.toEuclideanLin _),
    Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec]

/-- The moment-generating function of the quadratic form of a real symmetric matrix `A` under
independent standard Gaussian coordinates is `∏ j, (1 - 2 * t * λ j) ^ (-1 / 2)` over the
eigenvalues `λ j` of `A`. Off the domain `∀ j, 2 * t * λ j < 1` both sides are `0`: the
moment-generating function of a non-integrable exponential is `0`, and a factor with
`1 - 2 * t * λ j ≤ 0` is `0` by the conventions of `Real.rpow`. -/
theorem mgf_dotProduct_mulVec_pi_gaussianReal (hA : A.IsHermitian) (t : ℝ) :
    mgf (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) t =
      ∏ j, (1 - 2 * t * hA.eigenvalues j) ^ (-1 / 2 : ℝ) := by
  by_cases ht : ∀ j, 2 * t * hA.eigenvalues j < 1
  · rw [← mgf_inner_toEuclideanLin_stdGaussian hA ht, ← map_pi_eq_stdGaussian,
      mgf_map (by fun_prop) (by fun_prop), Function.comp_def]
    simp only [real_inner_comm (A.toEuclideanLin _),
      Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec]
  push Not at ht
  obtain ⟨j, hj⟩ := ht
  rw [mgf_undef fun hint ↦ by
    linarith [(mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal_iff hA t).1 hint j]]
  refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
  rcases (sub_nonpos.2 hj).lt_or_eq with h | h
  · rw [Real.rpow_def_of_neg h, show (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  · rw [h, Real.zero_rpow (by norm_num)]

/-- For a positive semidefinite matrix `A` with eigenvalues `λ j` and `2 * t * tr A < 1`, every
`2 * t * λ j` is less than `1`, and the product of the `1 - 2 * t * λ j` is at least
`1 - 2 * t * tr A`. -/
private theorem forall_lt_and_le_prod_of_posSemidef (hA : A.PosSemidef)
    (ht : 2 * t * A.trace < 1) :
    (∀ j, 2 * t * hA.1.eigenvalues j < 1) ∧
      1 - 2 * t * A.trace ≤ ∏ j, (1 - 2 * t * hA.1.eigenvalues j) := by
  have htr : A.trace = ∑ j, hA.1.eigenvalues j := by
    simpa using hA.1.trace_eq_sum_eigenvalues
  have hev := hA.eigenvalues_nonneg
  rcases le_or_gt 0 t with ht0 | ht0
  · have hle (j : ι) : 2 * t * hA.1.eigenvalues j ≤ 2 * t * A.trace := by
      rw [htr]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ hev i) (Finset.mem_univ j)) (by positivity)
    refine ⟨fun j ↦ (hle j).trans_lt ht, ?_⟩
    have := Finset.one_sub_sum_le_prod Finset.univ (fun j ↦ 2 * t * hA.1.eigenvalues j)
      (fun j _ ↦ by have := hev j; positivity) fun j _ ↦ ((hle j).trans ht.le)
    rwa [← Finset.mul_sum, ← htr] at this
  · have hle (j : ι) : 2 * t * hA.1.eigenvalues j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (hev j)
    refine ⟨fun j ↦ (hle j).trans_lt one_pos, ?_⟩
    have := Finset.one_add_sum_le_prod Finset.univ (fun j ↦ -(2 * t * hA.1.eigenvalues j))
      fun j _ ↦ neg_nonneg.2 (hle j)
    simpa only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← htr, ← sub_eq_add_neg] using this

omit [DecidableEq ι] in
/-- For a positive semidefinite matrix `A` and `2 * t * tr A < 1`, the exponential moment of
order `t` of the quadratic form of `A` under independent standard Gaussian coordinates is
finite. -/
theorem mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal (hA : A.PosSemidef)
    (ht : 2 * t * A.trace < 1) :
    t ∈ integrableExpSet (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x))
        (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  exact (mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal_iff hA.1 t).2
    (forall_lt_and_le_prod_of_posSemidef hA ht).1

omit [DecidableEq ι] in
/-- For a positive semidefinite matrix `A` and `2 * t * tr A < 1`, the moment-generating function
of the quadratic form of `A` under independent standard Gaussian coordinates is at most
`(1 - 2 * t * tr A) ^ (-1 / 2)`. -/
theorem mgf_dotProduct_mulVec_pi_gaussianReal_le (hA : A.PosSemidef)
    (ht : 2 * t * A.trace < 1) :
    mgf (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) t ≤
      (1 - 2 * t * A.trace) ^ (-1 / 2 : ℝ) := by
  classical
  obtain ⟨hlt, hprod⟩ := forall_lt_and_le_prod_of_posSemidef hA ht
  rw [mgf_dotProduct_mulVec_pi_gaussianReal hA.1 t,
    Real.finsetProd_rpow _ _ (fun j _ ↦ (sub_pos.2 (hlt j)).le)]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 ht) hprod (by norm_num)

omit [DecidableEq ι] in
/-- For a positive semidefinite matrix `A` and `2 * t * tr A < 1`, the exponential moment of
order `t` of the sum `∑ i, W i ⬝ᵥ A *ᵥ W i` of the quadratic forms of independent vectors `W i`
of independent standard Gaussian coordinates is finite. -/
theorem mem_integrableExpSet_sum_dotProduct_mulVec_pi_gaussianReal {κ : Type*} [Fintype κ]
    (hA : A.PosSemidef) (ht : 2 * t * A.trace < 1) :
    t ∈ integrableExpSet (fun W : κ → ι → ℝ ↦ ∑ i, W i ⬝ᵥ (A *ᵥ W i))
        (Measure.pi fun _ : κ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  rw [TauCeti.integrableExpSet_sum_pi fun _ (x : ι → ℝ) ↦ x ⬝ᵥ (A *ᵥ x)]
  exact Set.mem_iInter.2 fun _ ↦ mem_integrableExpSet_dotProduct_mulVec_pi_gaussianReal hA ht

omit [DecidableEq ι] in
/-- For a positive semidefinite matrix `A` and `2 * t * tr A < 1`, the moment-generating function
of the sum `∑ i, W i ⬝ᵥ A *ᵥ W i` of the quadratic forms of `k` independent vectors `W i` of
independent standard Gaussian coordinates is at most `(1 - 2 * t * tr A) ^ (-(k / 2))`, the
moment-generating function of `tr A` times a chi-squared variable with `k` degrees of freedom. -/
theorem mgf_sum_dotProduct_mulVec_pi_gaussianReal_le {κ : Type*} [Fintype κ]
    (hA : A.PosSemidef) (ht : 2 * t * A.trace < 1) :
    mgf (fun W : κ → ι → ℝ ↦ ∑ i, W i ⬝ᵥ (A *ᵥ W i))
        (Measure.pi fun _ : κ ↦ Measure.pi fun _ : ι ↦ gaussianReal 0 1) t ≤
      (1 - 2 * t * A.trace) ^ (-(Fintype.card κ / 2 : ℝ)) := by
  rw [TauCeti.mgf_sum_pi fun _ (x : ι → ℝ) ↦ x ⬝ᵥ (A *ᵥ x)]
  calc ∏ _ : κ, mgf (fun x : ι → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) t
      ≤ ∏ _ : κ, (1 - 2 * t * A.trace) ^ (-1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun _ _ ↦
          mgf_dotProduct_mulVec_pi_gaussianReal_le hA ht
    _ = (1 - 2 * t * A.trace) ^ (-(Fintype.card κ / 2 : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
          ← Real.rpow_mul (sub_pos.2 ht).le]
        ring_nf

end TauCeti.Probability
